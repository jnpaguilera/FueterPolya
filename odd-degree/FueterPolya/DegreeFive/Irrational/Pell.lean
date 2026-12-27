import Mathlib

/-!
# Integer orbits on a level set of a shifted binary quadratic form

Let `α` be an irrational root of an integer quadratic `qa t² + qb t + qc`, and let
`Fq (y, x) = qa x² + qb x y + qc y² + m₁ x + m₀ y` with rational `m₁`, `m₀`.  Every lattice point
`z = (y, x)` that is high enough and close enough to the line `x = α y` is the first term of an
infinite sequence of lattice points with the same value of `Fq`, with strictly increasing heights
and with `x - α y` bounded (`exists_orbit`, `exists_orbit_start`).

The sequence is the orbit of `z` under one explicit affine map `step`.  Its linear part is the
square of the automorph of the form attached to a solution of a Pell equation whose second
unknown is divisible by a common denominator of the centre of `Fq`; this divisibility makes the
affine map integral.  The two linear forms vanishing on the eigenlines are multiplied by
reciprocal factors, which gives the growth of the heights and the bound on `x - α y`.

`orbit_tendsto` and `orbit_eventually_cone` turn strict monotonicity of the heights and the bound
into the statements "heights tend to infinity" and "the sequence is eventually in every cone".
-/


namespace FueterPolya.DegreeFive

open Filter

/-- The shifted quadratic form `qa x² + qb x y + qc y² + m₁ x + m₀ y` at the lattice point
`z = (y, x)`: the first component is the height, the second the transverse coordinate. -/
def Fq (qa qb qc : ℤ) (m₁ m₀ : ℚ) (z : ℤ × ℤ) : ℚ :=
  qa * z.2 ^ 2 + qb * z.2 * z.1 + qc * z.1 ^ 2 + m₁ * z.2 + m₀ * z.1

namespace PellOrbit

/-- The square of `2 qa α + qb` is the discriminant. -/
theorem lam_sq (qa qb qc α : ℝ) (hroot : qa * α ^ 2 + qb * α + qc = 0) :
    (2 * qa * α + qb) ^ 2 = qb ^ 2 - 4 * qa * qc := by
  linear_combination 4 * qa * hroot

/-- For irrational `α` the number `2 qa α + qb` is nonzero. -/
theorem lam_ne_zero (qa qb : ℤ) (hqa : 0 < qa) (α : ℝ) (hirr : Irrational α) :
    2 * (qa : ℝ) * α + qb ≠ 0 := by
  intro h
  have hq : (qa : ℝ) ≠ 0 := by exact_mod_cast hqa.ne'
  apply hirr.ne_rat (-qb / (2 * qa))
  push_cast
  field_simp
  linarith

/-- A Pell solution for the discriminant whose second unknown is a multiple of a prescribed
positive integer, with the sign arranged so that the associated automorph expands along the
eigenline of slope `α`. -/
theorem exists_pell (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (D₀ : ℤ) (hD : 0 < D₀) :
    ∃ p q' : ℤ, p ^ 2 - (qb ^ 2 - 4 * qa * qc) * (D₀ * q') ^ 2 = 1 ∧
      0 < (p : ℝ) * q' * (2 * qa * α + qb) := by
  have hqaR : (0 : ℝ) < qa := by exact_mod_cast hqa
  have hDR : (0 : ℝ) < D₀ := by exact_mod_cast hD
  have hlam2 := lam_sq (qa : ℝ) qb qc α hroot
  have hlam := lam_ne_zero qa qb hqa α hirr
  have hΔR : (0 : ℝ) < (qb : ℝ) ^ 2 - 4 * qa * qc := by rw [← hlam2]; positivity
  have hΔ : 0 < qb ^ 2 - 4 * qa * qc := by exact_mod_cast hΔR
  have hd : 0 < (qb ^ 2 - 4 * qa * qc) * D₀ ^ 2 := by positivity
  have hns : ¬ IsSquare ((qb ^ 2 - 4 * qa * qc) * D₀ ^ 2) := by
    rintro ⟨s, hs⟩
    have hsR : ((qb : ℝ) ^ 2 - 4 * qa * qc) * (D₀ : ℝ) ^ 2 = s * s := by exact_mod_cast hs
    have hsq : ((2 * (qa : ℝ) * α + qb) * D₀) ^ 2 = (s : ℝ) ^ 2 := by
      rw [mul_pow, hlam2, hsR]; ring
    rcases sq_eq_sq_iff_abs_eq_abs _ _ |>.mp hsq |> abs_eq_abs.mp with h | h
    · apply hirr.ne_rat ((s / D₀ - qb) / (2 * qa))
      push_cast
      field_simp
      linarith
    · apply hirr.ne_rat ((-s / D₀ - qb) / (2 * qa))
      push_cast
      field_simp
      linarith
  obtain ⟨p, q₀, hpell, hq₀⟩ := Pell.exists_of_not_isSquare hd hns
  have hp : p ≠ 0 := by
    rintro rfl
    have : 0 ≤ (qb ^ 2 - 4 * qa * qc) * D₀ ^ 2 * q₀ ^ 2 := by positivity
    linarith
  have hne : (p : ℝ) * q₀ * (2 * qa * α + qb) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hp) (by exact_mod_cast hq₀)) hlam
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨p, -q₀, by linear_combination hpell, ?_⟩
    push_cast
    linarith
  · exact ⟨p, q₀, by linear_combination hpell, hpos⟩

/-- One step of the orbit: an affine self-map of the lattice, written with integer data only.
Here `xs`, `ys` are the numerators of the centre over the common denominator `D₀`. -/
def step (qa qb qc p q' D₀ xs ys : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 + 2 * q' * (2 * qa * p * (D₀ * z.2 - xs)
      + ((qb ^ 2 - 4 * qa * qc) * (D₀ * q') + qb * p) * (D₀ * z.1 - ys)),
   z.2 + 2 * q' * (((qb ^ 2 - 4 * qa * qc) * (D₀ * q') - qb * p) * (D₀ * z.2 - xs)
      - 2 * qc * p * (D₀ * z.1 - ys)))

/-- A linear form in the coordinates relative to the centre `(xst, yst)`, vanishing on the line
of slope `γ` through the centre. -/
def lin (xst yst γ : ℝ) (z : ℤ × ℤ) : ℝ := ((z.2 : ℝ) - xst) - γ * ((z.1 : ℝ) - yst)

theorem lin_sub (xst yst γ γ' : ℝ) (z : ℤ × ℤ) :
    lin xst yst γ' z - lin xst yst γ z = (γ - γ') * ((z.1 : ℝ) - yst) := by
  unfold lin; ring

/-- In coordinates relative to the centre, `step` is linear, with matrix the squared automorph. -/
theorem step_coords (qa qb qc p q' D₀ xs ys : ℤ) (xst yst : ℝ)
    (hpell : (p : ℝ) ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 = 1)
    (hxs : (xs : ℝ) = D₀ * xst) (hys : (ys : ℝ) = D₀ * yst) (P Q : ℝ)
    (hP : P = (p : ℝ) ^ 2 + ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2)
    (hQ : Q = 2 * (p : ℝ) * ((D₀ : ℝ) * q')) (z : ℤ × ℤ) :
    ((step qa qb qc p q' D₀ xs ys z).1 : ℝ) - yst
        = 2 * qa * Q * ((z.2 : ℝ) - xst) + (P + qb * Q) * ((z.1 : ℝ) - yst) ∧
      ((step qa qb qc p q' D₀ xs ys z).2 : ℝ) - xst
        = (P - qb * Q) * ((z.2 : ℝ) - xst) - 2 * qc * Q * ((z.1 : ℝ) - yst) := by
  simp only [step]
  push_cast
  rw [hxs, hys, hP, hQ]
  constructor
  · linear_combination (-((z.1 : ℝ) - yst)) * hpell
  · linear_combination (-((z.2 : ℝ) - xst)) * hpell

/-- The form `Fq` is the homogeneous quadratic form in coordinates relative to the centre, up to
a constant. -/
theorem Fq_center (qa qb qc : ℤ) (m₁ m₀ : ℚ) (xst yst : ℝ)
    (hc1 : 2 * (qa : ℝ) * xst + qb * yst = -m₁) (hc2 : (qb : ℝ) * xst + 2 * qc * yst = -m₀)
    (z : ℤ × ℤ) :
    (Fq qa qb qc m₁ m₀ z : ℝ)
      = qa * ((z.2 : ℝ) - xst) ^ 2 + qb * ((z.2 : ℝ) - xst) * ((z.1 : ℝ) - yst)
        + qc * ((z.1 : ℝ) - yst) ^ 2 - (qa * xst ^ 2 + qb * xst * yst + qc * yst ^ 2) := by
  simp only [Fq]
  push_cast
  linear_combination (z.2 : ℝ) * hc1 + (z.1 : ℝ) * hc2

/-- The two eigen-forms are multiplied by reciprocal factors and `Fq` is preserved. -/
theorem step_spec (qa qb qc p q' D₀ xs ys : ℤ) (α xst yst : ℝ) (m₁ m₀ : ℚ)
    (hqa : (qa : ℝ) ≠ 0) (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0)
    (hpell : (p : ℝ) ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 = 1)
    (hxs : (xs : ℝ) = D₀ * xst) (hys : (ys : ℝ) = D₀ * yst)
    (hc1 : 2 * (qa : ℝ) * xst + qb * yst = -m₁) (hc2 : (qb : ℝ) * xst + 2 * qc * yst = -m₀)
    (P Q : ℝ) (hP : P = (p : ℝ) ^ 2 + ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2)
    (hQ : Q = 2 * (p : ℝ) * ((D₀ : ℝ) * q')) (z : ℤ × ℤ) :
    lin xst yst (-qb / qa - α) (step qa qb qc p q' D₀ xs ys z)
        = (P + Q * (2 * qa * α + qb)) * lin xst yst (-qb / qa - α) z ∧
      lin xst yst α (step qa qb qc p q' D₀ xs ys z)
        = (P - Q * (2 * qa * α + qb)) * lin xst yst α z ∧
      Fq qa qb qc m₁ m₀ (step qa qb qc p q' D₀ xs ys z) = Fq qa qb qc m₁ m₀ z := by
  obtain ⟨h1, h2⟩ := step_coords qa qb qc p q' D₀ xs ys xst yst hpell hxs hys P Q hP hQ z
  have hPQ : P ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * Q ^ 2 = 1 := by
    rw [hP, hQ]
    linear_combination
      ((p : ℝ) ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 + 1) * hpell
  refine ⟨?_, ?_, ?_⟩
  · unfold lin
    rw [h1, h2]
    field_simp
    linear_combination (-2 * Q * ((z.1 : ℝ) - yst) * qa) * hroot
  · unfold lin
    rw [h1, h2]
    linear_combination (-2 * Q * ((z.1 : ℝ) - yst)) * hroot
  · apply Rat.cast_injective (α := ℝ)
    rw [Fq_center qa qb qc m₁ m₀ xst yst hc1 hc2, Fq_center qa qb qc m₁ m₀ xst yst hc1 hc2,
      h1, h2]
    linear_combination
      (qa * ((z.2 : ℝ) - xst) ^ 2 + qb * ((z.2 : ℝ) - xst) * ((z.1 : ℝ) - yst)
        + qc * ((z.1 : ℝ) - yst) ^ 2) * hPQ

/-- One step in eigen-coordinates: the expanding coordinate stays positive and dominant, the
contracting one shrinks, and the height `μ - ν` strictly increases. -/
theorem contract_step {Λ Λ' μ ν ν₀ : ℝ} (hΛ : 1 < Λ) (h0 : 0 < Λ') (h1 : Λ' < 1)
    (hΛΛ : Λ * Λ' = 1) (hμ : 0 < μ) (hν : |ν| ≤ μ) (hν₀ : |ν| ≤ ν₀) :
    0 < Λ * μ ∧ |Λ' * ν| ≤ Λ * μ ∧ |Λ' * ν| ≤ ν₀ ∧ μ - ν < Λ * μ - Λ' * ν := by
  have hc : |Λ' * ν| ≤ |ν| := by
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_left (abs_nonneg ν) h1.le
  have hg : μ < Λ * μ := lt_mul_of_one_lt_left hμ hΛ
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have ha : (1 - Λ') * (-μ) ≤ (1 - Λ') * ν :=
    mul_le_mul_of_nonneg_left (abs_le.mp hν).1 (by linarith)
  have hb : 0 < (Λ - 1) * (1 - Λ') := mul_pos (by linarith) (by linarith)
  have hc' : 0 < (Λ + Λ' - 2) * μ := mul_pos (by nlinarith) hμ
  nlinarith

end PellOrbit

open PellOrbit in
/-- Orbit lemma, with the starting point recorded.  Every lattice point `z = (y, x)` that is
high enough and close enough to the line `x = α y` starts a sequence of lattice points on the
same level of `Fq` whose heights strictly increase and whose offsets `x - α y` stay bounded. -/
theorem exists_orbit_start (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (m₁ m₀ : ℚ) :
    ∃ Y₀ : ℝ, ∃ δ > 0, ∀ z : ℤ × ℤ, Y₀ ≤ z.1 → |(z.2 : ℝ) - α * z.1| ≤ δ * z.1 →
      ∃ (w : ℕ → ℤ × ℤ) (B : ℝ), w 0 = z ∧ StrictMono (fun j => (w j).1) ∧
        (∀ j, |((w j).2 : ℝ) - α * (w j).1| ≤ B) ∧
        ∀ j, Fq qa qb qc m₁ m₀ (w j) = Fq qa qb qc m₁ m₀ z := by
  have hqaR : (0 : ℝ) < qa := by exact_mod_cast hqa
  have hlam2 := lam_sq (qa : ℝ) qb qc α hroot
  have hlam := lam_ne_zero qa qb hqa α hirr
  have hΔR : (0 : ℝ) < (qb : ℝ) ^ 2 - 4 * qa * qc := by rw [← hlam2]; positivity
  have hΔQ : (qb : ℚ) ^ 2 - 4 * qa * qc ≠ 0 := by
    have : (0 : ℚ) < (qb : ℚ) ^ 2 - 4 * qa * qc := by exact_mod_cast hΔR
    exact this.ne'
  -- the centre
  obtain ⟨xq, hxq⟩ : ∃ x : ℚ, x = (2 * qc * m₁ - qb * m₀) / ((qb : ℚ) ^ 2 - 4 * qa * qc) :=
    ⟨_, rfl⟩
  obtain ⟨yq, hyq⟩ : ∃ y : ℚ, y = (2 * qa * m₀ - qb * m₁) / ((qb : ℚ) ^ 2 - 4 * qa * qc) :=
    ⟨_, rfl⟩
  have hx' : xq * ((qb : ℚ) ^ 2 - 4 * qa * qc) = 2 * qc * m₁ - qb * m₀ := by
    rw [hxq, div_mul_cancel₀ _ hΔQ]
  have hy' : yq * ((qb : ℚ) ^ 2 - 4 * qa * qc) = 2 * qa * m₀ - qb * m₁ := by
    rw [hyq, div_mul_cancel₀ _ hΔQ]
  have hc1q : 2 * (qa : ℚ) * xq + qb * yq = -m₁ := by
    apply mul_right_cancel₀ hΔQ
    linear_combination 2 * (qa : ℚ) * hx' + (qb : ℚ) * hy'
  have hc2q : (qb : ℚ) * xq + 2 * qc * yq = -m₀ := by
    apply mul_right_cancel₀ hΔQ
    linear_combination (qb : ℚ) * hx' + 2 * (qc : ℚ) * hy'
  have hc1 : 2 * (qa : ℝ) * xq + qb * yq = -m₁ := by exact_mod_cast hc1q
  have hc2 : (qb : ℝ) * xq + 2 * qc * yq = -m₀ := by exact_mod_cast hc2q
  -- a common denominator of the centre
  obtain ⟨D₀, xs, ys, hD, hxs, hys⟩ :
      ∃ D₀ xs ys : ℤ, 0 < D₀ ∧ (xs : ℝ) = D₀ * xq ∧ (ys : ℝ) = D₀ * yq := by
    have hx : (xq : ℝ) * xq.den = xq.num := by exact_mod_cast Rat.mul_den_eq_num xq
    have hy : (yq : ℝ) * yq.den = yq.num := by exact_mod_cast Rat.mul_den_eq_num yq
    refine ⟨xq.den * yq.den, xq.num * yq.den, yq.num * xq.den,
      mul_pos (by exact_mod_cast xq.den_pos) (by exact_mod_cast yq.den_pos), ?_, ?_⟩
    · push_cast; linear_combination (-(yq.den : ℝ)) * hx
    · push_cast; linear_combination (-(xq.den : ℝ)) * hy
  have hDR : (0 : ℝ) < D₀ := by exact_mod_cast hD
  obtain ⟨p, q', hpell, hpos⟩ := exists_pell qa qb qc hqa α hroot hirr D₀ hD
  have hpellR : (p : ℝ) ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 = 1 := by
    exact_mod_cast hpell
  obtain ⟨P, hP⟩ :
      ∃ P : ℝ, P = (p : ℝ) ^ 2 + ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (p : ℝ) * ((D₀ : ℝ) * q') := ⟨_, rfl⟩
  have hPQ : P ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * Q ^ 2 = 1 := by
    rw [hP, hQ]
    linear_combination
      ((p : ℝ) ^ 2 - ((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2 + 1) * hpellR
  have hP1 : 1 ≤ P := by
    have hP' : P = 1 + 2 * (((qb : ℝ) ^ 2 - 4 * qa * qc) * ((D₀ : ℝ) * q') ^ 2) := by
      rw [hP]; linear_combination hpellR
    have := mul_nonneg hΔR.le (sq_nonneg ((D₀ : ℝ) * q'))
    linarith
  have hQl : 0 < Q * (2 * qa * α + qb) := by
    have e : Q * (2 * qa * α + qb) = 2 * (D₀ * ((p : ℝ) * q' * (2 * qa * α + qb))) := by
      rw [hQ]; ring
    rw [e]
    exact mul_pos two_pos (mul_pos hDR hpos)
  -- the two multipliers
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = P + Q * (2 * qa * α + qb) := ⟨_, rfl⟩
  obtain ⟨Λ', hΛ'def⟩ : ∃ Λ' : ℝ, Λ' = P - Q * (2 * qa * α + qb) := ⟨_, rfl⟩
  have hΛ : 1 < Λ := by rw [hΛdef]; linarith
  have hΛΛ : Λ * Λ' = 1 := by
    rw [hΛdef, hΛ'def]; linear_combination hPQ - Q ^ 2 * hlam2
  have hΛ'inv : Λ' = Λ⁻¹ := eq_inv_of_mul_eq_one_right hΛΛ
  have hΛ'0 : 0 < Λ' := by rw [hΛ'inv]; exact inv_pos.mpr (by linarith)
  have hΛ'1 : Λ' < 1 := by rw [hΛ'inv]; exact inv_lt_one_of_one_lt₀ hΛ
  -- the conjugate slope and the normalising factor
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -qb / qa - α := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = qa / (2 * qa * α + qb) := ⟨_, rfl⟩
  have hsne : s ≠ 0 := by rw [hs]; exact div_ne_zero hqaR.ne' hlam
  have hsabs : 0 < |s| := abs_pos.mpr hsne
  have hsg : s * (α - β) = 1 := by
    have hq := hqaR.ne'
    have e : α - β = (2 * qa * α + qb) / qa := by rw [hβ]; field_simp; ring
    rw [hs, e, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hlam hq)]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |(xq : ℝ) - α * yq| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact abs_nonneg _
  have hsc : 0 ≤ |s| * c := mul_nonneg hsabs.le hc0
  refine ⟨2 * |(yq : ℝ)| + 4 * |s| * c + 1, 1 / (4 * |s|), one_div_pos.mpr (by linarith), ?_⟩
  intro z hzY hzc
  have hstep := fun v : ℤ × ℤ =>
    step_spec qa qb qc p q' D₀ xs ys α xq yq m₁ m₀ hqaR.ne' hroot hpellR hxs hys hc1 hc2 P Q
      hP hQ v
  rw [← hβ, ← hΛdef, ← hΛ'def] at hstep
  -- the starting point
  have hL : |lin xq yq α z| ≤ 1 / (4 * |s|) * z.1 + c := by
    have e : lin (xq : ℝ) yq α z = ((z.2 : ℝ) - α * z.1) - (xq - α * yq) := by
      unfold lin; ring
    rw [e]
    calc |((z.2 : ℝ) - α * z.1) - (xq - α * yq)|
        ≤ |(z.2 : ℝ) - α * z.1| + |(xq : ℝ) - α * yq| := abs_sub _ _
      _ ≤ 1 / (4 * |s|) * z.1 + c := by rw [← hc]; linarith
  have hν0 : |s * lin xq yq α z| ≤ (z.1 : ℝ) / 4 + |s| * c := by
    rw [abs_mul]
    calc |s| * |lin xq yq α z| ≤ |s| * (1 / (4 * |s|) * z.1 + c) :=
          mul_le_mul_of_nonneg_left hL (abs_nonneg s)
      _ = (z.1 : ℝ) / 4 + |s| * c := by field_simp
  have hheight : ∀ v : ℤ × ℤ,
      s * lin xq yq β v - s * lin xq yq α v = (v.1 : ℝ) - yq := by
    intro v
    have := lin_sub (xq : ℝ) yq α β v
    linear_combination s * this + ((v.1 : ℝ) - yq) * hsg
  have h0 : 0 < s * lin xq yq β z ∧ |s * lin xq yq α z| ≤ s * lin xq yq β z := by
    have h1 := hheight z
    have h2 := neg_abs_le (s * lin xq yq α z)
    have h3 := le_abs_self (yq : ℝ)
    have h4 := abs_nonneg (s * lin xq yq α z)
    constructor <;> linarith
  -- the orbit and its invariant
  have hinv : ∀ j : ℕ,
      0 < s * lin xq yq β ((step qa qb qc p q' D₀ xs ys)^[j] z) ∧
      |s * lin xq yq α ((step qa qb qc p q' D₀ xs ys)^[j] z)|
        ≤ s * lin xq yq β ((step qa qb qc p q' D₀ xs ys)^[j] z) ∧
      |s * lin xq yq α ((step qa qb qc p q' D₀ xs ys)^[j] z)| ≤ |s * lin xq yq α z| ∧
      Fq qa qb qc m₁ m₀ ((step qa qb qc p q' D₀ xs ys)^[j] z) = Fq qa qb qc m₁ m₀ z := by
    intro j
    induction j with
    | zero => exact ⟨h0.1, h0.2, le_rfl, rfl⟩
    | succ j ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      obtain ⟨e1, e2, e3⟩ := hstep ((step qa qb qc p q' D₀ xs ys)^[j] z)
      obtain ⟨k1, k2, k3, -⟩ := contract_step hΛ hΛ'0 hΛ'1 hΛΛ i1 i2 i3
      rw [Function.iterate_succ_apply', e1, e2, e3, mul_left_comm s Λ, mul_left_comm s Λ']
      exact ⟨k1, k2, k3, i4⟩
  refine ⟨fun j => (step qa qb qc p q' D₀ xs ys)^[j] z, |lin xq yq α z| + c, rfl, ?_, ?_,
    fun j => (hinv j).2.2.2⟩
  · apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨i1, i2, i3, -⟩ := hinv j
    obtain ⟨e1, e2, -⟩ := hstep ((step qa qb qc p q' D₀ xs ys)^[j] z)
    obtain ⟨-, -, -, k4⟩ := contract_step hΛ hΛ'0 hΛ'1 hΛΛ i1 i2 i3
    have a1 := hheight ((step qa qb qc p q' D₀ xs ys)^[j] z)
    have a2 := hheight ((step qa qb qc p q' D₀ xs ys)^[j + 1] z)
    rw [Function.iterate_succ_apply', e1, e2, mul_left_comm s Λ, mul_left_comm s Λ'] at a2
    have : (((step qa qb qc p q' D₀ xs ys)^[j] z).1 : ℝ)
        < ((step qa qb qc p q' D₀ xs ys (((step qa qb qc p q' D₀ xs ys)^[j] z))).1 : ℝ) := by
      linarith
    simp only [Function.iterate_succ_apply']
    exact_mod_cast this
  · intro j
    obtain ⟨-, -, i3, -⟩ := hinv j
    rw [abs_mul, abs_mul] at i3
    have i3' := le_of_mul_le_mul_left i3 hsabs
    have e : ((((step qa qb qc p q' D₀ xs ys)^[j] z).2 : ℝ)
          - α * ((step qa qb qc p q' D₀ xs ys)^[j] z).1)
        = lin xq yq α ((step qa qb qc p q' D₀ xs ys)^[j] z) + ((xq : ℝ) - α * yq) := by
      unfold lin; ring
    show |((((step qa qb qc p q' D₀ xs ys)^[j] z).2 : ℝ)
          - α * ((step qa qb qc p q' D₀ xs ys)^[j] z).1)| ≤ _
    rw [e]
    calc _ ≤ |lin xq yq α ((step qa qb qc p q' D₀ xs ys)^[j] z)| + |(xq : ℝ) - α * yq| :=
          abs_add_le _ _
      _ ≤ _ := by rw [← hc]; linarith

/-- Orbit lemma.  Every lattice point `z = (y, x)` that is high enough and close enough to the
line `x = α y` lies on a level of `Fq` containing a sequence of lattice points with strictly
increasing heights and bounded offsets `x - α y`. -/
theorem exists_orbit (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (m₁ m₀ : ℚ) :
    ∃ Y₀ : ℝ, ∃ δ > 0, ∀ z : ℤ × ℤ, Y₀ ≤ z.1 → |(z.2 : ℝ) - α * z.1| ≤ δ * z.1 →
      ∃ (w : ℕ → ℤ × ℤ) (B : ℝ), StrictMono (fun j => (w j).1) ∧
        (∀ j, |((w j).2 : ℝ) - α * (w j).1| ≤ B) ∧
        ∀ j, Fq qa qb qc m₁ m₀ (w j) = Fq qa qb qc m₁ m₀ z := by
  obtain ⟨Y₀, δ, hδ, h⟩ := exists_orbit_start qa qb qc hqa α hroot hirr m₁ m₀
  refine ⟨Y₀, δ, hδ, fun z hz hzc => ?_⟩
  obtain ⟨w, B, -, h1, h2, h3⟩ := h z hz hzc
  exact ⟨w, B, h1, h2, h3⟩

/-- Strictly increasing integer heights grow at least linearly. -/
theorem orbit_height_ge (w : ℕ → ℤ × ℤ) (hmono : StrictMono (fun j => (w j).1)) (j : ℕ) :
    (w 0).1 + j ≤ (w j).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (w j).1 < (w (j + 1)).1 := hmono (Nat.lt_succ_self j)
    push_cast
    omega

/-- Strictly increasing integer heights tend to infinity. -/
theorem orbit_tendsto (w : ℕ → ℤ × ℤ) (hmono : StrictMono (fun j => (w j).1)) :
    Tendsto (fun j => ((w j).1 : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun j => by exact_mod_cast orbit_height_ge w hmono j)
    (tendsto_atTop_add_const_left _ ((w 0).1 : ℝ) tendsto_natCast_atTop_atTop)

/-- A sequence of lattice points with strictly increasing heights and bounded offsets from the
line of slope `α` is eventually above any height and inside any cone around that line. -/
theorem orbit_eventually_cone (w : ℕ → ℤ × ℤ) (hmono : StrictMono (fun j => (w j).1))
    {α B : ℝ} (hB : ∀ j, |((w j).2 : ℝ) - α * (w j).1| ≤ B) {δ : ℝ} (hδ : 0 < δ) (Y : ℝ) :
    ∀ᶠ j in atTop, Y ≤ (w j).1 ∧ 0 < (w j).1 ∧
      |((w j).2 : ℝ) - α * (w j).1| ≤ δ * (w j).1 := by
  filter_upwards [tendsto_atTop.mp (orbit_tendsto w hmono) (max Y (max 1 (B / δ)))] with j hj
  have h1 : Y ≤ ((w j).1 : ℝ) := le_trans (le_max_left _ _) hj
  have h2 : (1 : ℝ) ≤ ((w j).1 : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have h3 : B / δ ≤ ((w j).1 : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  refine ⟨h1, ?_, (hB j).trans ?_⟩
  · have : (0 : ℝ) < ((w j).1 : ℝ) := by linarith
    exact_mod_cast this
  · rw [div_le_iff₀ hδ] at h3
    linarith

end FueterPolya.DegreeFive

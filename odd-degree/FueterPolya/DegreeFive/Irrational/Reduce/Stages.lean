import FueterPolya.DegreeFive.Irrational.Reduce.Basic

/-!
# The successive reductions at an irrational zero direction

At a lattice point `(y, x)` of slope `s = x / y`, and with `F` the value of a shifted quadratic
form vanishing in the direction `α`, the table is written as

`(y l(s) + τ) F² + (y b(s) + d) F + y³ g₃(s) + y² g₂(s) + y g₁(s) + g₀(s)`

(`Rep`).  The sign lemma shows that the leading remaining coefficient is nonnegative at `α`.  If it
is positive, a lower bound follows; if it vanishes, it is divisible by the quadratic and one power
of `y²` times the quadratic is traded for `F`, which lowers the degree of the remainder.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

namespace Reduce

/-! ## The part depending on the quadratic form -/

/-- The terms of the representation that carry a power of the form value `F`. -/
def fpart (l b : ℚ[X]) (τ d : ℚ) (y s F : ℝ) : ℝ :=
  (y * aeval s l + τ) * F ^ 2 + (y * aeval s b + d) * F

theorem fpart_le (l b : ℚ[X]) (τ d : ℚ) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y s F : ℝ, 1 ≤ y → |s - α| ≤ 1 →
      |fpart l b τ d y s F| ≤ C * y * (1 + F ^ 2) := by
  obtain ⟨Gl, hGl0, hGl⟩ := exists_bound l α
  obtain ⟨Gb, hGb0, hGb⟩ := exists_bound b α
  refine ⟨Gl + |(τ : ℝ)| + (Gb + |(d : ℝ)|), by positivity, fun y s F hy hs => ?_⟩
  have hy0 : 0 ≤ y := by linarith
  have lin : ∀ (v t G : ℝ), |v| ≤ G → |y * v + t| ≤ (G + |t|) * y := by
    intro v t G hv
    have h1 : |y * v| ≤ y * G := by
      rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul_of_nonneg_left hv hy0
    have h2 := abs_add_le (y * v) t
    nlinarith [abs_nonneg t]
  have h1 := lin _ (τ : ℝ) Gl (hGl s hs)
  have h2 := lin _ (d : ℝ) Gb (hGb s hs)
  have hF : |F| ≤ 1 + F ^ 2 := by nlinarith [sq_nonneg (|F| - 1), sq_abs F]
  have h3 : 0 ≤ (Gl + |(τ : ℝ)|) * y := by positivity
  have h4 : 0 ≤ (Gb + |(d : ℝ)|) * y := by positivity
  unfold fpart
  calc |(y * aeval s l + τ) * F ^ 2 + (y * aeval s b + d) * F|
      ≤ |y * aeval s l + τ| * F ^ 2 + |y * aeval s b + d| * |F| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_pow, sq_abs]
    _ ≤ (Gl + |(τ : ℝ)|) * y * F ^ 2 + (Gb + |(d : ℝ)|) * y * (1 + F ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg F))
          (mul_le_mul h2 hF (abs_nonneg F) h4)
    _ ≤ (Gl + |(τ : ℝ)| + (Gb + |(d : ℝ)|)) * y * (1 + F ^ 2) := by linarith

theorem fpart_ge (l b : ℚ[X]) (τ d : ℚ) (α : ℝ) (hl : 0 < aeval α l) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, δ ≤ 1 ∧ ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y s F : ℝ, Y ≤ y →
      |s - α| ≤ δ → c * y * F ^ 2 - C * y ≤ fpart l b τ d y s F := by
  obtain ⟨δ, hδ, hδ1, hpos⟩ := exists_pos_near l α hl
  obtain ⟨Gb, hGb0, hGb⟩ := exists_bound b α
  set lam : ℝ := aeval α l with hlam
  set Cb : ℝ := Gb + |(d : ℝ)| with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨lam / 8, by positivity, 2 * Cb ^ 2 / lam, by positivity, δ, hδ, hδ1,
    max 1 (4 * |(τ : ℝ)| / lam), le_max_left _ _, fun y s F hy hs => ?_⟩
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hy0 : 0 ≤ y := by linarith
  have hτ : 4 * |(τ : ℝ)| ≤ lam * y := by
    have := (le_max_right _ _).trans hy
    rw [div_le_iff₀ hl] at this
    linarith
  unfold fpart
  set A : ℝ := y * aeval s l + τ with hA
  set B : ℝ := y * aeval s b + d with hB
  have hA1 : lam / 4 * y ≤ A := by
    have h1 : y * (lam / 2) ≤ y * aeval s l := mul_le_mul_of_nonneg_left (hpos s hs) hy0
    rw [hA]; linarith [neg_abs_le (τ : ℝ)]
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hBb : |B| ≤ Cb * y := by
    have h1 : |y * aeval s b| ≤ y * Gb := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_mul_of_nonneg_left (hGb s (hs.trans hδ1)) hy0
    have h2 := abs_add_le (y * aeval s b) (d : ℝ)
    have h3 : |(d : ℝ)| ≤ |(d : ℝ)| * y := le_mul_of_one_le_right (abs_nonneg _) hy1
    rw [hB, hCb]; linarith
  have hB2 : B ^ 2 ≤ (Cb * y) ^ 2 := by
    rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hBb 2
  have key : A * F ^ 2 + B * F
      = A / 2 * F ^ 2 + (A * F + B) ^ 2 / (2 * A) - B ^ 2 / (2 * A) := by
    field_simp; ring
  have h3 : B ^ 2 / (2 * A) ≤ 2 * Cb ^ 2 / lam * y := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 2 * Cb ^ 2 / lam * y * (2 * (lam / 4 * y)) = (Cb * y) ^ 2 := by
      field_simp; ring
    have e2 : 2 * Cb ^ 2 / lam * y * (2 * (lam / 4 * y)) ≤ 2 * Cb ^ 2 / lam * y * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h4 : 0 ≤ (A * F + B) ^ 2 / (2 * A) := by positivity
  have h5 : lam / 8 * y * F ^ 2 ≤ A / 2 * F ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg F)
  rw [key]; linarith

/-! ## Lower order tails -/

theorem tail1 {y g1 g0 G₁ G₀ : ℝ} (hy : 1 ≤ y) (h1 : |g1| ≤ G₁) (h0 : |g0| ≤ G₀) :
    |y * g1 + g0| ≤ (G₁ + G₀) * y := by
  have hy0 : 0 ≤ y := by linarith
  have e1 : |y * g1| ≤ y * G₁ := by
    rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul_of_nonneg_left h1 hy0
  have e2 := abs_add_le (y * g1) g0
  have e3 : G₀ ≤ G₀ * y := le_mul_of_one_le_right ((abs_nonneg _).trans h0) hy
  linarith

theorem tail2 {y g2 g1 g0 G₂ G₁ G₀ : ℝ} (hy : 1 ≤ y) (h2 : |g2| ≤ G₂) (h1 : |g1| ≤ G₁)
    (h0 : |g0| ≤ G₀) : |y ^ 2 * g2 + y * g1 + g0| ≤ (G₂ + G₁ + G₀) * y ^ 2 := by
  have hy0 : 0 ≤ y := by linarith
  have e1 : |y ^ 2 * g2| ≤ y ^ 2 * G₂ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
  have e2 := tail1 hy h1 h0
  have e3 : |y ^ 2 * g2 + y * g1 + g0| ≤ |y ^ 2 * g2| + |y * g1 + g0| := by
    rw [add_assoc]; exact abs_add_le _ _
  have e4 : (G₁ + G₀) * y ≤ (G₁ + G₀) * y ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith)
      (add_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h0))
  linarith

/-! ## Representations -/

/-- The table is represented through the shifted quadratic form with shift `m`, with coefficient
data `l`, `b`, `τ`, `d` for the terms carrying the form value and remainders `g₃`, …, `g₀`. -/
def Rep (a : Coeffs) (qa qb qc : ℤ) (l m b : ℚ[X]) (τ d : ℚ) (g₃ g₂ g₁ g₀ : ℚ[X]) : Prop :=
  ∀ z : ℤ × ℤ, 0 < z.1 →
    pv a z = fpart l b τ d z.1 ((z.2 : ℝ) / z.1) (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ)
      + (z.1 : ℝ) ^ 3 * aeval ((z.2 : ℝ) / z.1) g₃ + (z.1 : ℝ) ^ 2 * aeval ((z.2 : ℝ) / z.1) g₂
      + (z.1 : ℝ) * aeval ((z.2 : ℝ) / z.1) g₁ + aeval ((z.2 : ℝ) / z.1) g₀

theorem height_ne {z : ℤ × ℤ} (hz : 0 < z.1) : (z.1 : ℝ) ≠ 0 := by
  have : (0 : ℝ) < z.1 := by exact_mod_cast hz
  exact this.ne'

/-- The first representation, obtained from the factorisations of the two top forms. -/
theorem rep_init (qa qb qc : ℤ) (l m : ℚ[X]) (τ : ℚ) (hm : m.natDegree ≤ 1)
    (h5 : form a 5 = quad qa qb qc ^ 2 * l)
    (h4 : form a 4 = quad qa qb qc * (2 * l * m + C τ * quad qa qb qc)) :
    Rep a qa qb qc l m (C (-2 * τ) * m) τ 0 (form a 3 - l * m ^ 2) (form a 2 + C τ * m ^ 2)
      (form a 1) (form a 0) := by
  intro z hz
  have hy := height_ne hz
  rw [pv, pval_eq_forms a _ _ hy, Fq_eq qa qb qc m hm z hy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h5, h4, fpart, map_mul, map_add,
    map_sub, map_pow, aeval_C, eq_ratCast, map_ofNat]
  push_cast
  ring

/-- A cubic remainder divisible by the quadratic is traded for a term linear in the form. -/
theorem rep_step3 {qa qb qc : ℤ} {l m b κ : ℚ[X]} {τ d : ℚ} {g₂ g₁ g₀ : ℚ[X]}
    (hm : m.natDegree ≤ 1)
    (hR : Rep a qa qb qc l m b τ d (quad qa qb qc * κ) g₂ g₁ g₀) :
    Rep a qa qb qc l m (b + κ) τ d 0 (g₂ - m * κ) g₁ g₀ := by
  intro z hz
  have hy := height_ne hz
  rw [hR z hz, Fq_eq qa qb qc m hm z hy]
  simp only [fpart, map_mul, map_add, map_sub, map_zero]
  ring

/-- A quadratic remainder that is a constant multiple of the quadratic is traded likewise. -/
theorem rep_step2 {qa qb qc : ℤ} {l m b : ℚ[X]} {τ d e : ℚ} {g₁ g₀ : ℚ[X]}
    (hm : m.natDegree ≤ 1)
    (hR : Rep a qa qb qc l m b τ d 0 (quad qa qb qc * C e) g₁ g₀) :
    Rep a qa qb qc l m b τ (d + e) 0 0 (g₁ - C e * m) g₀ := by
  intro z hz
  have hy := height_ne hz
  rw [hR z hz, Fq_eq qa qb qc m hm z hy]
  simp only [fpart, map_mul, map_sub, map_zero, aeval_C, eq_ratCast]
  push_cast
  ring

/-! ## Signs -/

theorem rep_sign3 {α : ℝ} (h : Adm a α δ₀ false) (qa qb qc : ℤ) (hqa : 0 < qa)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (hα : 0 < α)
    {l m b : ℚ[X]} {τ d : ℚ} {g₃ g₂ g₁ g₀ : ℚ[X]}
    (hR : Rep a qa qb qc l m b τ d g₃ g₂ g₁ g₀) : 0 ≤ aeval α g₃ := by
  obtain ⟨CF, hCF0, hCF⟩ := fpart_le l b τ d α
  obtain ⟨G₂, hG₂0, hG₂⟩ := exists_bound g₂ α
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_bound g₁ α
  obtain ⟨G₀, hG₀0, hG₀⟩ := exists_bound g₀ α
  refine orbit_sign h qa qb qc hqa hroot hirr hα (m.coeff 1) (m.coeff 0) g₃ 3 (by norm_num)
    (CF + (G₂ + G₁ + G₀)) 1 0 one_pos fun z hz _ => ?_
  have hy1 := one_le_height hz
  have hs := slope_le hz
  rw [hR z hz.1]
  have e0 := (abs_le.mp (hCF _ _ ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) hy1 hs)).2
  have e1 := (abs_le.mp (tail2 hy1 (hG₂ _ hs) (hG₁ _ hs) (hG₀ _ hs))).2
  have e : (3 - 1 : ℕ) = 2 := rfl
  rw [e]
  have t1 : 0 ≤ (G₂ + G₁ + G₀) * (z.1 : ℝ)
      * (1 + ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) ^ 2) := by
    have : (0 : ℝ) ≤ z.1 := by linarith
    positivity
  have t2 : 0 ≤ CF * (z.1 : ℝ) ^ 2 := by positivity
  linarith

theorem rep_sign2 {α : ℝ} (h : Adm a α δ₀ false) (qa qb qc : ℤ) (hqa : 0 < qa)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (hα : 0 < α)
    {l m b : ℚ[X]} {τ d : ℚ} {g₂ g₁ g₀ : ℚ[X]}
    (hR : Rep a qa qb qc l m b τ d 0 g₂ g₁ g₀) : 0 ≤ aeval α g₂ := by
  obtain ⟨CF, hCF0, hCF⟩ := fpart_le l b τ d α
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_bound g₁ α
  obtain ⟨G₀, hG₀0, hG₀⟩ := exists_bound g₀ α
  refine orbit_sign h qa qb qc hqa hroot hirr hα (m.coeff 1) (m.coeff 0) g₂ 2 le_rfl
    (CF + (G₁ + G₀)) 1 0 one_pos fun z hz _ => ?_
  have hy1 := one_le_height hz
  have hs := slope_le hz
  rw [hR z hz.1, show aeval ((z.2 : ℝ) / z.1) (0 : ℚ[X]) = 0 from map_zero _, mul_zero,
      add_zero]
  have e0 := (abs_le.mp (hCF _ _ ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) hy1 hs)).2
  have e1 := (abs_le.mp (tail1 hy1 (hG₁ _ hs) (hG₀ _ hs))).2
  have e : (2 - 1 : ℕ) = 1 := rfl
  rw [e, pow_one]
  have t1 : 0 ≤ (G₁ + G₀) * (z.1 : ℝ)
      * (1 + ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) ^ 2) := by
    have : (0 : ℝ) ≤ z.1 := by linarith
    positivity
  have t2 : 0 ≤ CF * (z.1 : ℝ) := by
    have : (0 : ℝ) ≤ z.1 := by linarith
    positivity
  linarith

/-- The quartic form is nonnegative at the slope. -/
theorem form4_nonneg {α : ℝ} (h : Adm a α δ₀ false) (hirr : Irrational α) (hα : 0 < α)
    (D : QuadData a α) : 0 ≤ aeval α (form a 4) := by
  obtain ⟨Gl, hGl0, hGl⟩ := exists_bound D.l α
  obtain ⟨G, hG0, hG⟩ := exists_forms_bound a α
  refine orbit_sign h D.qa D.qb D.qc D.qa_pos D.root hirr hα 0 0 (form a 4) 4 (by norm_num)
    (Gl + 4 * G) 1 0 one_pos fun z hz _ => ?_
  have hy1 := one_le_height hz
  have hs := slope_le hz
  have hy := height_ne hz.1
  rw [Fq_zero_eq _ _ _ z hy, pv, pval_eq_forms a _ _ hy]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, D.form5, map_mul, map_pow]
  have e : (4 - 1 : ℕ) = 3 := rfl
  rw [e]
  have f0 := (abs_le.mp (hG 0 (by norm_num) _ hs)).2
  have f1 := (abs_le.mp (hG 1 (by norm_num) _ hs)).2
  have f2 := (abs_le.mp (hG 2 (by norm_num) _ hs)).2
  have f3 := (abs_le.mp (hG 3 (by norm_num) _ hs)).2
  have fl := (abs_le.mp (hGl _ hs)).2
  set y : ℝ := (z.1 : ℝ) with hydef
  set s : ℝ := (z.2 : ℝ) / z.1 with hsdef
  have hy0 : 0 ≤ y := by linarith
  have p1 : y ≤ y ^ 3 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have p2 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have t0 : y ^ 0 * aeval s (form a 0) ≤ G * y ^ 3 := by
    rw [pow_zero, one_mul]; nlinarith
  have t1 : y ^ 1 * aeval s (form a 1) ≤ G * y ^ 3 := by
    rw [pow_one]
    nlinarith [mul_le_mul_of_nonneg_left f1 hy0]
  have t2 : y ^ 2 * aeval s (form a 2) ≤ G * y ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left f2 (sq_nonneg y)]
  have t3 : y ^ 3 * aeval s (form a 3) ≤ G * y ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left f3 (pow_nonneg hy0 3)]
  have t5 : y ^ 5 * (aeval s (quad D.qa D.qb D.qc) ^ 2 * aeval s D.l)
      ≤ Gl * y * (y ^ 2 * aeval s (quad D.qa D.qb D.qc)) ^ 2 := by
    have : y * (y ^ 2 * aeval s (quad D.qa D.qb D.qc)) ^ 2 * aeval s D.l
        ≤ y * (y ^ 2 * aeval s (quad D.qa D.qb D.qc)) ^ 2 * Gl :=
      mul_le_mul_of_nonneg_left fl (by positivity)
    linarith [show y ^ 5 * (aeval s (quad D.qa D.qb D.qc) ^ 2 * aeval s D.l)
      = y * (y ^ 2 * aeval s (quad D.qa D.qb D.qc)) ^ 2 * aeval s D.l by ring]
  have t6 : 0 ≤ (Gl + 4 * G) * y := by positivity
  have t7 : 0 ≤ 4 * G * y * (y ^ 2 * aeval s (quad D.qa D.qb D.qc)) ^ 2 := by positivity
  have t8 : 0 ≤ Gl * y ^ 3 := by positivity
  linarith

/-! ## The two positive cases -/

/-- If the cubic remainder is positive at the slope, the table dominates the cube of the height
and a box count applies. -/
theorem stage1_pos {α : ℝ} (qa qb qc : ℤ) {l m b : ℚ[X]} {τ d : ℚ} {g₃ g₂ g₁ g₀ : ℚ[X]}
    (hR : Rep a qa qb qc l m b τ d g₃ g₂ g₁ g₀) (hl : 0 < aeval α l) (hg : 0 < aeval α g₃) :
    ∃ δ > 0, PowerSaving (pv a) (cone α δ false) := by
  obtain ⟨c, hc, C, hC0, δ₁, hδ₁, hδ₁1, Y₁, hY₁, hF⟩ := fpart_ge l b τ d α hl
  obtain ⟨δ₂, hδ₂, hδ₂1, hg₃⟩ := exists_pos_near g₃ α hg
  obtain ⟨G₂, hG₂0, hG₂⟩ := exists_bound g₂ α
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_bound g₁ α
  obtain ⟨G₀, hG₀0, hG₀⟩ := exists_bound g₀ α
  set g : ℝ := aeval α g₃ with hgdef
  set G : ℝ := C + (G₂ + G₁ + G₀) with hGdef
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have high : ∀ z ∈ cone α (min δ₁ δ₂) false, max Y₁ (4 * G / g) ≤ z.1 →
      g / 4 * (z.1 : ℝ) ^ 3 ≤ pv a z := by
    intro z hz hY
    have hs := slope_le hz
    have hs1 : |(z.2 : ℝ) / z.1 - α| ≤ δ₁ := hs.trans (min_le_left _ _)
    have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    have hGy : G ≤ g / 4 * (z.1 : ℝ) := by
      have := (le_max_right _ _).trans hY
      rw [div_le_iff₀ hg] at this
      linarith
    rw [hR z hz.1]
    have e0 := hF _ _ ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ)
      ((le_max_left _ _).trans hY) hs1
    have e1 := (abs_le.mp (tail2 hy1 (hG₂ _ (hs1.trans hδ₁1)) (hG₁ _ (hs1.trans hδ₁1))
      (hG₀ _ (hs1.trans hδ₁1)))).1
    have e3 := hg₃ _ (hs.trans (min_le_right _ _))
    set y : ℝ := (z.1 : ℝ) with hydef
    have hy0 : 0 ≤ y := by linarith
    have t3 : y ^ 3 * (g / 2) ≤ y ^ 3 * aeval ((z.2 : ℝ) / z.1) g₃ :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have tF : 0 ≤ c * y * ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) ^ 2 := by positivity
    have tC : C * y ≤ C * y ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hC0
    have tG : G * y ^ 2 ≤ g / 4 * y * y ^ 2 := mul_le_mul_of_nonneg_right hGy (sq_nonneg y)
    nlinarith
  obtain ⟨K, hK⟩ := absorb α (min δ₁ δ₂) (max Y₁ (4 * G / g)) (pv a)
    (fun z => g / 4 * (z.1 : ℝ) ^ 3) high
  refine ⟨_, hδ, powerSaving_of_rows (fun n => α * n) (g / 4) K (by positivity) 3 3
    (by norm_num) (by norm_num) (by norm_num) fun z hz => ⟨?_, ?_⟩⟩
  · have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    rw [abs_of_nonneg (by linarith)]
    exact hK z hz
  · have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    have h1 : |(z.2 : ℝ) - α * z.1| ≤ (z.1 : ℝ) := by
      refine hz.2.1.trans ?_
      have : min δ₁ δ₂ ≤ 1 := (min_le_left _ _).trans hδ₁1
      nlinarith
    have h2 : |(z.2 : ℝ) - α * z.1| ^ 3 ≤ (z.1 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h3 := hK z hz
    nlinarith

/-- If the cubic remainder is absent and the quadratic remainder is positive at the slope, the
table dominates the height times one plus the square of the form. -/
theorem stage2_pos {α : ℝ} (qa qb qc : ℤ) {l m b : ℚ[X]} {τ d : ℚ} {g₂ g₁ g₀ : ℚ[X]}
    (hR : Rep a qa qb qc l m b τ d 0 g₂ g₁ g₀) (hl : 0 < aeval α l) (hg : 0 < aeval α g₂) :
    ∃ (c K δ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ z ∈ cone α δ false,
      c * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2) - K ≤ pv a z := by
  obtain ⟨c, hc, C, hC0, δ₁, hδ₁, hδ₁1, Y₁, hY₁, hF⟩ := fpart_ge l b τ d α hl
  obtain ⟨δ₂, hδ₂, hδ₂1, hg₂⟩ := exists_pos_near g₂ α hg
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_bound g₁ α
  obtain ⟨G₀, hG₀0, hG₀⟩ := exists_bound g₀ α
  set g : ℝ := aeval α g₂ with hgdef
  set G : ℝ := C + (G₁ + G₀) with hGdef
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hc' : 0 < min c (g / 4) := lt_min hc (by positivity)
  have high : ∀ z ∈ cone α (min δ₁ δ₂) false, max Y₁ (4 * G / g) ≤ z.1 →
      min c (g / 4) * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2) ≤ pv a z := by
    intro z hz hY
    have hs := slope_le hz
    have hs1 : |(z.2 : ℝ) / z.1 - α| ≤ δ₁ := hs.trans (min_le_left _ _)
    have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    have hGy : G ≤ g / 4 * (z.1 : ℝ) := by
      have := (le_max_right _ _).trans hY
      rw [div_le_iff₀ hg] at this
      linarith
    rw [hR z hz.1, show aeval ((z.2 : ℝ) / z.1) (0 : ℚ[X]) = 0 from map_zero _, mul_zero,
      add_zero]
    have e0 := hF _ _ ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ)
      ((le_max_left _ _).trans hY) hs1
    have e1 := (abs_le.mp (tail1 hy1 (hG₁ _ (hs1.trans hδ₁1)) (hG₀ _ (hs1.trans hδ₁1)))).1
    have e2 := hg₂ _ (hs.trans (min_le_right _ _))
    set y : ℝ := (z.1 : ℝ) with hydef
    set F : ℝ := ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) with hFdef
    have hy0 : 0 ≤ y := by linarith
    have t2 : y ^ 2 * (g / 2) ≤ y ^ 2 * aeval ((z.2 : ℝ) / z.1) g₂ :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    have tG : G * y ≤ g / 4 * y * y := mul_le_mul_of_nonneg_right hGy hy0
    have ta : min c (g / 4) * y * F ^ 2 ≤ c * y * F ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0) (sq_nonneg F)
    have tb : min c (g / 4) * y ≤ g / 4 * y * y := by
      have h1 : min c (g / 4) * y ≤ g / 4 * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0
      have h2 : g / 4 * y ≤ g / 4 * y * y := le_mul_of_one_le_right (by positivity) hy1
      linarith
    nlinarith
  obtain ⟨K, hK⟩ := absorb α (min δ₁ δ₂) (max Y₁ (4 * G / g)) (pv a)
    (fun z => min c (g / 4) * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2)) high
  exact ⟨_, K, _, hc', hδ, hK⟩

end Reduce

end FueterPolya.DegreeFive

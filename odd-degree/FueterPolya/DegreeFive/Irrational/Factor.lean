import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# The quadratic factor at an irrational zero direction

Let the top form of an admissible coefficient table vanish at an irrational slope `α`.  Since the
top form is nonnegative near `α`, its derivative vanishes there as well, so the minimal polynomial
of `α` over `ℚ` divides the form twice.  Degree counting leaves only degree two, and clearing
denominators gives an integer quadratic `quad qa qb qc` with `qa > 0`, root `α`, whose square
divides the top form with a cofactor of degree at most one that is positive at `α`
(`exists_quadData`).

Two algebraic tools for the later reduction steps are also provided: every rational polynomial
vanishing at `α` is a multiple of the quadratic (`quad_dvd_of_root`), and every polynomial of
degree at most two is a combination `2 * l * m + C τ * quad` for a prescribed nonzero `l` of degree
at most one (`quad_decomp`).
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

/-- The quadratic polynomial with the given integer coefficients, in the slope variable. -/
def quad (qa qb qc : ℤ) : ℚ[X] := C (qa : ℚ) * X ^ 2 + C (qb : ℚ) * X + C (qc : ℚ)

/-- A factorisation of the top form at the slope `α`: an integer quadratic with positive leading
coefficient vanishing at `α`, and a cofactor of degree at most one, positive at `α`, such that the
top form is the square of the quadratic times the cofactor. -/
structure QuadData (a : Coeffs) (α : ℝ) where
  /-- Leading coefficient of the quadratic. -/
  qa : ℤ
  /-- Middle coefficient of the quadratic. -/
  qb : ℤ
  /-- Constant coefficient of the quadratic. -/
  qc : ℤ
  /-- The cofactor. -/
  l : ℚ[X]
  qa_pos : 0 < qa
  root : (qa : ℝ) * α ^ 2 + qb * α + qc = 0
  l_deg : l.natDegree ≤ 1
  l_pos : 0 < aeval α l
  form5 : form a 5 = quad qa qb qc ^ 2 * l

/-! ## Elementary facts -/

/-- Real evaluation of the quadratic. -/
theorem aeval_quad (qa qb qc : ℤ) (s : ℝ) :
    aeval s (quad qa qb qc) = (qa : ℝ) * s ^ 2 + qb * s + qc := by
  simp [quad]

theorem natDegree_quad (qa qb qc : ℤ) (hqa : 0 < qa) : (quad qa qb qc).natDegree = 2 :=
  natDegree_quadratic (by exact_mod_cast hqa.ne')

/-- A polynomial of degree at most two written out with its three coefficients. -/
theorem eq_quadratic_of_natDegree_le_two (p : ℚ[X]) (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  have h := as_sum_range_C_mul_X_pow' (p := p) (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add] at h
  exact h.trans (by ring)

/-- A rational polynomial of degree at most one with an irrational root is zero. -/
theorem eq_zero_of_irrational_root (p : ℚ[X]) (hp : p.natDegree ≤ 1) {α : ℝ}
    (hirr : Irrational α) (h : aeval α p = 0) : p = 0 := by
  have h1 := aeval_eq_sum p 1 hp α
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one] at h1
  rw [h] at h1
  have hc1 : p.coeff 1 = 0 := by
    by_contra hne
    have hne' : (p.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast hne
    refine hirr.ne_rat (-p.coeff 0 / p.coeff 1) ?_
    push_cast
    field_simp
    linarith
  have hc0 : p.coeff 0 = 0 := by
    rw [hc1] at h1
    have : (p.coeff 0 : ℝ) = 0 := by simpa using h1.symm
    exact_mod_cast this
  rw [eq_X_add_C_of_natDegree_le_one hp, hc1, hc0]
  simp

/-- A real root of the quadratic other than `α` is the conjugate of `α`. -/
theorem quad_root_other (qa qb qc : ℤ) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (s : ℝ)
    (hs : (qa : ℝ) * s ^ 2 + qb * s + qc = 0) (hne : s ≠ α) :
    (qa : ℝ) * (α + s) + qb = 0 := by
  have h : (s - α) * ((qa : ℝ) * (α + s) + qb) = 0 := by linear_combination hs - hroot
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- The quadratic has no rational root. -/
theorem quad_eval_ne_zero (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (x : ℚ) :
    (qa : ℚ) * x ^ 2 + qb * x + qc ≠ 0 := by
  intro hx
  have hxR : (qa : ℝ) * (x : ℝ) ^ 2 + qb * x + qc = 0 := by exact_mod_cast hx
  have hqa' : (qa : ℝ) ≠ 0 := by exact_mod_cast hqa.ne'
  have h := quad_root_other qa qb qc α hroot x hxR (hirr.ne_rat x).symm
  refine hirr.ne_rat (-qb / qa - x) ?_
  push_cast
  field_simp
  linarith

/-- An irreducible rational polynomial dividing a polynomial and its derivative divides it
twice. -/
theorem sq_dvd_of_dvd_derivative {q h : ℚ[X]} (hq : Irreducible q) (h1 : q ∣ h)
    (h2 : q ∣ derivative h) : q ^ 2 ∣ h := by
  obtain ⟨g, rfl⟩ := h1
  rw [derivative_mul] at h2
  have h3 : q ∣ derivative q * g := (dvd_add_left (dvd_mul_right q (derivative g))).mp h2
  rcases hq.prime.dvd_or_dvd h3 with h4 | h4
  · exfalso
    have hpos : 0 < q.natDegree := hq.natDegree_pos
    have hne : derivative q ≠ 0 := fun h0 => by
      have := Polynomial.derivative_eq_zero.mp h0
      omega
    have h5 := natDegree_le_of_dvd h4 hne
    have h6 := natDegree_derivative_lt hpos.ne'
    omega
  · obtain ⟨k, rfl⟩ := h4
    exact ⟨k, by ring⟩

/-! ## Divisibility by the quadratic -/

/-- A rational polynomial vanishing at the irrational root `α` is a multiple of the quadratic. -/
theorem quad_dvd_of_root (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (g : ℚ[X])
    (hg : aeval α g = 0) : quad qa qb qc ∣ g := by
  have hdeg := natDegree_quad qa qb qc hqa
  have hlt : (g % quad qa qb qc).natDegree < (quad qa qb qc).natDegree :=
    natDegree_mod_lt g (by omega)
  have hq0 : aeval α (quad qa qb qc) = 0 := by rw [aeval_quad]; exact hroot
  have hsplit := EuclideanDomain.div_add_mod g (quad qa qb qc)
  have hval : aeval α (g % quad qa qb qc) = 0 := by
    have := congrArg (aeval α) hsplit
    rw [map_add, map_mul, hq0, hg] at this
    simpa using this
  have hzero := eq_zero_of_irrational_root _ (by omega) hirr hval
  exact EuclideanDomain.mod_eq_zero.mp hzero

/-! ## Existence of the factorisation -/

/-- At an irrational zero of the top form, the form is the square of an integer quadratic
vanishing there, times a cofactor of degree at most one that is positive there. -/
theorem exists_quadData {α : ℝ} (h : Adm a α δ₀ false) (hirr : Irrational α)
    (hz : aeval α (form a 5) = 0) (hne : form a 5 ≠ 0) : Nonempty (QuadData a α) := by
  have hδ := h.pos
  -- the derivative vanishes at `α`
  have hmin : IsLocalMin (fun s : ℝ => aeval s (form a 5)) α := by
    have hball : ∀ᶠ s in nhds α, |s - α| ≤ δ₀ := by
      filter_upwards [Metric.closedBall_mem_nhds α hδ] with s hs
      simpa [Real.dist_eq] using hs
    filter_upwards [hball] with s hs
    rw [hz]
    exact h.form5_nonneg s hs (by simp)
  have hder : aeval α (derivative (form a 5)) = 0 :=
    hmin.hasDerivAt_eq_zero (Polynomial.hasDerivAt_aeval (form a 5) α)
  -- the minimal polynomial divides twice and has degree two
  have hint : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨form a 5, hne, hz⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℚ[X], μ = minpoly ℚ α := ⟨_, rfl⟩
  have hμirr : Irreducible μ := hμdef ▸ minpoly.irreducible hint
  have hμmonic : μ.Monic := hμdef ▸ minpoly.monic hint
  have hμ0 : μ ≠ 0 := hμmonic.ne_zero
  have hμα : aeval α μ = 0 := hμdef ▸ minpoly.aeval ℚ α
  have hμpos : 0 < μ.natDegree := hμirr.natDegree_pos
  have hμ1 : μ.natDegree ≠ 1 := by
    intro h1
    rw [hμdef, minpoly.natDegree_eq_one_iff] at h1
    obtain ⟨x, hx⟩ := h1
    exact hirr.ne_rat x (by simpa using hx.symm)
  obtain ⟨g, hg⟩ := sq_dvd_of_dvd_derivative hμirr (hμdef ▸ minpoly.dvd ℚ α hz)
    (hμdef ▸ minpoly.dvd ℚ α hder)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hg)
  have hdeg : (form a 5).natDegree = 2 * μ.natDegree + g.natDegree := by
    rw [hg, natDegree_mul (pow_ne_zero 2 hμ0) hg0, natDegree_pow]
  have hH5 := natDegree_form_le a 5
  have hμ2 : μ.natDegree = 2 := by omega
  have hgdeg : g.natDegree ≤ 1 := by omega
  -- integer coefficients
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = μ.coeff 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = μ.coeff 0 := ⟨_, rfl⟩
  have hμeq : μ = X ^ 2 + C b * X + C c := by
    have h2 : μ.coeff 2 = 1 := by
      have := hμmonic.leadingCoeff
      rwa [leadingCoeff, hμ2] at this
    have := eq_quadratic_of_natDegree_le_two μ hμ2.le
    rw [h2, ← hb, ← hc] at this
    simpa using this
  obtain ⟨qa, hqa⟩ : ∃ qa : ℤ, qa = (b.den : ℤ) * c.den := ⟨_, rfl⟩
  have hqa_pos : 0 < qa := by
    rw [hqa]
    have := b.den_pos
    have := c.den_pos
    positivity
  have hqaQ : (qa : ℚ) ≠ 0 := by exact_mod_cast hqa_pos.ne'
  have hqb : ((b.num * c.den : ℤ) : ℚ) = qa * b := by
    rw [hqa]
    push_cast
    linear_combination (-(c.den : ℚ)) * Rat.mul_den_eq_num b
  have hqc : ((c.num * b.den : ℤ) : ℚ) = qa * c := by
    rw [hqa]
    push_cast
    linear_combination (-(b.den : ℚ)) * Rat.mul_den_eq_num c
  have hquad : quad qa (b.num * c.den) (c.num * b.den) = C (qa : ℚ) * μ := by
    rw [quad, hqb, hqc, hμeq]
    simp only [map_mul]
    ring
  have hroot : (qa : ℝ) * α ^ 2 + ((b.num * c.den : ℤ) : ℝ) * α + ((c.num * b.den : ℤ) : ℝ)
      = 0 := by
    rw [← aeval_quad, hquad, map_mul, hμα, mul_zero]
  obtain ⟨l, hl⟩ : ∃ l : ℚ[X], l = C ((qa : ℚ)⁻¹ ^ 2) * g := ⟨_, rfl⟩
  have hl_deg : l.natDegree ≤ 1 := by
    rw [hl]
    exact (natDegree_C_mul_le _ _).trans hgdeg
  have hl0 : l ≠ 0 := by
    rw [hl]
    exact mul_ne_zero (by simpa using hqaQ) hg0
  have hform : form a 5 = quad qa (b.num * c.den) (c.num * b.den) ^ 2 * l := by
    have hunit : C (qa : ℚ) ^ 2 * C ((qa : ℚ)⁻¹ ^ 2) = 1 := by
      rw [← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hqaQ, one_pow, C_1]
    rw [hquad, hl, hg]
    linear_combination (-(μ ^ 2 * g)) * hunit
  -- positivity of the cofactor at `α`
  have hlα : aeval α l ≠ 0 := fun h0 => hl0 (eq_zero_of_irrational_root l hl_deg hirr h0)
  have hlin : ∀ s : ℝ, aeval s l = (l.coeff 0 : ℝ) + (l.coeff 1 : ℝ) * s := by
    intro s
    rw [aeval_eq_sum l 1 hl_deg s]
    simp [Finset.sum_range_succ]
  have hl_pos : 0 < aeval α l := by
    rcases lt_or_gt_of_ne hlα with hneg | hpos
    · exfalso
      obtain ⟨L, hL⟩ : ∃ L : ℝ, L = aeval α l := ⟨_, rfl⟩
      rw [← hL] at hneg
      obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (l.coeff 1 : ℝ) := ⟨_, rfl⟩
      have hden : 0 < |c₁| + 1 := by positivity
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min δ₀ (-L / (|c₁| + 1)) := ⟨_, rfl⟩
      have ht0 : 0 < t := by
        rw [ht]
        exact lt_min hδ (div_pos (by linarith) hden)
      have htδ : t ≤ δ₀ := ht ▸ min_le_left _ _
      have htL : t * (|c₁| + 1) ≤ -L := by
        have : t ≤ -L / (|c₁| + 1) := ht ▸ min_le_right _ _
        exact (le_div_iff₀ hden).mp this
      have hqaR : (0 : ℝ) < qa := by exact_mod_cast hqa_pos
      have key : ∀ t' : ℝ, 0 < t' → t' ≤ t → (qa : ℝ) * (α + (α + t')) +
          ((b.num * c.den : ℤ) : ℝ) = 0 := by
        intro t' ht'0 ht't
        have hlneg : aeval (α + t') l < 0 := by
          have e : aeval (α + t') l = L + c₁ * t' := by
            rw [hlin, hL, hlin, hc₁]
            ring
          rw [e]
          have h1 : c₁ * t' ≤ |c₁| * t' := mul_le_mul_of_nonneg_right (le_abs_self _) ht'0.le
          have h2 : |c₁| * t' ≤ |c₁| * t := mul_le_mul_of_nonneg_left ht't (abs_nonneg _)
          nlinarith
        have hnn : 0 ≤ aeval (α + t') (form a 5) :=
          h.form5_nonneg (α + t') (by rw [add_sub_cancel_left, abs_of_pos ht'0]; linarith)
            (by simp)
        rw [hform, map_mul, map_pow] at hnn
        have hq0 : aeval (α + t') (quad qa (b.num * c.den) (c.num * b.den)) = 0 := by
          by_contra hq
          exact absurd hnn (not_le.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hq) hlneg))
        rw [aeval_quad] at hq0
        exact quad_root_other qa _ _ α hroot (α + t') hq0 (by linarith)
      have k2 := key (t / 2) (by linarith) (by linarith)
      have k3 := key (t / 3) (by linarith) (by linarith)
      nlinarith
    · exact hpos
  exact ⟨⟨qa, b.num * c.den, c.num * b.den, l, hqa_pos, hroot, hl_deg, hl_pos, hform⟩⟩

/-! ## Decomposition of quadratics -/

/-- Every polynomial of degree at most two is `2 * l * m` plus a rational multiple of the
quadratic, for a given nonzero `l` of degree at most one and a suitable `m` of degree at most
one. -/
theorem quad_decomp (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (l r : ℚ[X])
    (hl : l.natDegree ≤ 1) (hl0 : l ≠ 0) (hr : r.natDegree ≤ 2) :
    ∃ (m : ℚ[X]) (τ : ℚ), m.natDegree ≤ 1 ∧ r = 2 * l * m + C τ * quad qa qb qc := by
  obtain ⟨r₂, r₁, r₀, rfl⟩ : ∃ r₂ r₁ r₀ : ℚ, r = C r₂ * X ^ 2 + C r₁ * X + C r₀ :=
    ⟨_, _, _, eq_quadratic_of_natDegree_le_two r hr⟩
  obtain ⟨l₁, l₀, rfl⟩ : ∃ l₁ l₀ : ℚ, l = C l₁ * X + C l₀ :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one hl⟩
  have hqaQ : (qa : ℚ) ≠ 0 := by exact_mod_cast hqa.ne'
  have hN : (qa : ℚ) * l₀ ^ 2 - qb * l₀ * l₁ + qc * l₁ ^ 2 ≠ 0 := by
    by_cases h1 : l₁ = 0
    · have h0 : l₀ ≠ 0 := by
        rintro rfl
        exact hl0 (by simp [h1])
      rw [h1]
      simpa [hqa.ne'] using h0
    · intro hN
      refine quad_eval_ne_zero qa qb qc hqa α hroot hirr (-l₀ / l₁) ?_
      field_simp
      linear_combination hN
  obtain ⟨N, hNdef⟩ : ∃ N : ℚ, N = (qa : ℚ) * l₀ ^ 2 - qb * l₀ * l₁ + qc * l₁ ^ 2 := ⟨_, rfl⟩
  rw [← hNdef] at hN
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, τ = (r₂ * l₀ ^ 2 - r₁ * l₀ * l₁ + r₀ * l₁ ^ 2) / N := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℚ,
      m₁ = (r₂ * (l₁ * qc - l₀ * qb) + qa * (l₀ * r₁ - l₁ * r₀)) / (2 * N) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℚ,
      m₀ = (l₁ * (r₁ * qc - r₀ * qb) - r₂ * l₀ * qc + qa * l₀ * r₀) / (2 * N) := ⟨_, rfl⟩
  have e2 : r₂ = 2 * l₁ * m₁ + τ * qa := by
    rw [hτ, hm₁]
    field_simp
    rw [hNdef]
    ring
  have e1 : r₁ = 2 * (l₀ * m₁ + l₁ * m₀) + τ * qb := by
    rw [hτ, hm₁, hm₀]
    field_simp
    rw [hNdef]
    ring
  have e0 : r₀ = 2 * l₀ * m₀ + τ * qc := by
    rw [hτ, hm₀]
    field_simp
    rw [hNdef]
    ring
  refine ⟨C m₁ * X + C m₀, τ, ?_, ?_⟩
  · exact natDegree_linear_le
  · have hC2 : (2 : ℚ[X]) = C 2 := rfl
    have : C r₂ * X ^ 2 + C r₁ * X + C r₀ -
        (2 * (C l₁ * X + C l₀) * (C m₁ * X + C m₀) + C τ * quad qa qb qc) =
        C (r₂ - (2 * l₁ * m₁ + τ * qa)) * X ^ 2 +
          C (r₁ - (2 * (l₀ * m₁ + l₁ * m₀) + τ * qb)) * X +
          C (r₀ - (2 * l₀ * m₀ + τ * qc)) := by
      simp only [quad, map_sub, map_add, map_mul, hC2]
      ring
    rw [← e2, ← e1, ← e0] at this
    simpa [sub_eq_zero] using this

end FueterPolya.DegreeFive

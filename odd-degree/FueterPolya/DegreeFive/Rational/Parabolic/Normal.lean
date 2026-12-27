import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# The degenerate multiplicity-four case: normal form and level curves

When the weighted-leading quadratic `e + f * w + A * w ^ 2` has a double positive root `c`, the
three monomials of top weight combine into `A * n * (u ^ 2 - c * n) ^ 2`, which is small near the
parabola `u ^ 2 = c * n`.  This file introduces the shifted coordinate
`t = u ^ 2 - c * n - ρ * u - σ` with rational `ρ` and `σ` chosen so that the table becomes
`(α u ^ 2 + β₂ u + γ₂) t ^ 2 + (β₁ u + γ₁) t - α t ^ 3 + R(u)` with a one-variable residual `R`.
Restricting to the parabolas `t = const` through lattice points gives the sign of the leading
coefficient of `R` when its degree is at least three, and a uniform lower bound for
`α t ^ 2 + r₂` over all levels through lattice points when the degree is at most two.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-! ## Parameters -/

/-- The double root of the weighted-leading quadratic. -/
def parC (a : Coeffs) : ℚ := -a 2 2 / (2 * a 1 4)

/-- The coefficient of the cube of the shifted coordinate, up to sign. -/
def parAl (a : Coeffs) : ℚ := a 1 4 / parC a

/-- Rescaled entries of the coefficient of `n ^ 2`. -/
def parS (a : Coeffs) (i : ℕ) : ℚ := a 2 i / parC a ^ 2

/-- Rescaled entries of the coefficient of `n`. -/
def parM (a : Coeffs) (i : ℕ) : ℚ := a 1 i / parC a

/-- The linear coefficient of the shift. -/
def parRho (a : Coeffs) : ℚ := (2 * parS a 1 + parM a 3) / (2 * parAl a)

/-- The constant coefficient of the shift. -/
def parSigma (a : Coeffs) : ℚ :=
  (3 * parAl a * parRho a ^ 2 - 2 * parS a 1 * parRho a + 2 * parS a 0 + parM a 2)
    / (2 * parAl a)

/-- Linear coefficient of the factor of `t ^ 2` in the normal form. -/
def parB2 (a : Coeffs) : ℚ := parS a 1 - 3 * parAl a * parRho a

/-- Constant coefficient of the factor of `t ^ 2` in the normal form. -/
def parG2 (a : Coeffs) : ℚ := parS a 0 - 3 * parAl a * parSigma a

/-- Linear coefficient of the factor of `t` in the normal form. -/
def parB1 (a : Coeffs) : ℚ :=
  -6 * parAl a * parRho a * parSigma a + 2 * parS a 1 * parSigma a + 2 * parS a 0 * parRho a
    - parM a 1

/-- Constant coefficient of the factor of `t` in the normal form. -/
def parG1 (a : Coeffs) : ℚ :=
  -3 * parAl a * parSigma a ^ 2 + 2 * parS a 0 * parSigma a - parM a 0

/-- The residual one-variable polynomial of the normal form. -/
def parR (a : Coeffs) : ℚ[X] :=
  C (parAl a) * (X ^ 2 - C (parRho a) * X - C (parSigma a)) ^ 3
    + (C (-2 * parAl a) * X ^ 2 + C (parS a 1) * X + C (parS a 0))
        * (X ^ 2 - C (parRho a) * X - C (parSigma a)) ^ 2
    + (C (parAl a) * X ^ 4 + C (parM a 3) * X ^ 3 + C (parM a 2) * X ^ 2 + C (parM a 1) * X
        + C (parM a 0)) * (X ^ 2 - C (parRho a) * X - C (parSigma a))
    + co a 0

/-- The shifted coordinate at rational points. -/
def tcoQ (a : Coeffs) (n u : ℚ) : ℚ := u ^ 2 - parC a * n - parRho a * u - parSigma a

/-- The shifted coordinate at real points. -/
def tcoR (a : Coeffs) (n u : ℝ) : ℝ :=
  u ^ 2 - (parC a : ℝ) * n - (parRho a : ℝ) * u - (parSigma a : ℝ)

/-- The parabola on which the shifted coordinate takes the value `t`, as a graph over the
transverse variable. -/
def parLevel (a : Coeffs) (t : ℚ) : ℚ[X] :=
  C (1 / parC a) * X ^ 2 + C (-parRho a / parC a) * X + C (-(parSigma a + t) / parC a)

theorem tcoR_ratCast (a : Coeffs) (n u : ℚ) : tcoR a n u = ((tcoQ a n u : ℚ) : ℝ) := by
  simp [tcoR, tcoQ]

theorem parC_pos (h14 : 0 < a 1 4) (hf : a 2 2 < 0) : 0 < parC a :=
  div_pos (by linarith) (by linarith)

theorem parAl_pos (h14 : 0 < a 1 4) (hf : a 2 2 < 0) : 0 < parAl a :=
  div_pos h14 (parC_pos h14 hf)

/-- The weighted-leading coefficients in terms of the double root. -/
theorem par_lead (h14 : 0 < a 1 4) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) :
    a 2 2 = -2 * a 1 4 * parC a ∧ a 3 0 = a 1 4 * parC a ^ 2 := by
  have hF : a 2 2 = -2 * a 1 4 * parC a := by
    unfold parC
    field_simp
  refine ⟨hF, ?_⟩
  have h4 : 4 * a 1 4 * (a 3 0 - a 1 4 * parC a ^ 2) = 0 := by
    linear_combination (-1 : ℚ) * hbal + (a 2 2 - 2 * a 1 4 * parC a) * hF
  rcases mul_eq_zero.mp h4 with h | h
  · linarith
  · linarith

/-! ## The normal form -/

/-- The algebraic identity behind the normal form, with all denominators cleared. -/
theorem parab_identity {K : Type*} [CommRing K] (al c ρ σ s1 s0 m3 m2 m1 m0 k n u : K)
    (hρ : 2 * al * ρ = 2 * s1 + m3)
    (hσ : 2 * al * σ = 3 * al * ρ ^ 2 - 2 * s1 * ρ + 2 * s0 + m2) :
    al * c ^ 3 * n ^ 3 + c ^ 2 * (-2 * al * u ^ 2 + s1 * u + s0) * n ^ 2
        + c * (al * u ^ 4 + m3 * u ^ 3 + m2 * u ^ 2 + m1 * u + m0) * n + k
      = (al * u ^ 2 + (s1 - 3 * al * ρ) * u + (s0 - 3 * al * σ)) * (u ^ 2 - c * n - ρ * u - σ) ^ 2
        + ((-6 * al * ρ * σ + 2 * s1 * σ + 2 * s0 * ρ - m1) * u
            + (-3 * al * σ ^ 2 + 2 * s0 * σ - m0)) * (u ^ 2 - c * n - ρ * u - σ)
        - al * (u ^ 2 - c * n - ρ * u - σ) ^ 3
        + (al * (u ^ 2 - ρ * u - σ) ^ 3
            + (-2 * al * u ^ 2 + s1 * u + s0) * (u ^ 2 - ρ * u - σ) ^ 2
            + (al * u ^ 4 + m3 * u ^ 3 + m2 * u ^ 2 + m1 * u + m0) * (u ^ 2 - ρ * u - σ) + k) := by
  linear_combination ((u ^ 2 - c * n - ρ * u - σ) * u ^ 3) * hρ
    + ((u ^ 2 - c * n - ρ * u - σ) * u ^ 2) * hσ

/-- The normal form of the table in the shifted coordinate, at rational points. -/
theorem pvalQ_parab (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0) (hf : a 2 2 < 0)
    (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (n u : ℚ) :
    pvalQ a n u = (parAl a * u ^ 2 + parB2 a * u + parG2 a) * tcoQ a n u ^ 2
      + (parB1 a * u + parG1 a) * tcoQ a n u - parAl a * tcoQ a n u ^ 3 + (parR a).eval u := by
  have hc := parC_pos h14 hf
  have hal := parAl_pos h14 hf
  obtain ⟨hF, hE⟩ := par_lead h14 hbal
  have eA : a 1 4 = parC a * parAl a := by unfold parAl; field_simp
  have eE : a 3 0 = parAl a * parC a ^ 3 := by rw [hE]; unfold parAl; field_simp
  have eF : a 2 2 = parC a ^ 2 * (-2 * parAl a) := by rw [hF]; unfold parAl; field_simp
  have eS : ∀ i, a 2 i = parC a ^ 2 * parS a i := fun i => by unfold parS; field_simp
  have eM : ∀ i, a 1 i = parC a * parM a i := fun i => by unfold parM; field_simp
  have hρ : 2 * parAl a * parRho a = 2 * parS a 1 + parM a 3 := by unfold parRho; field_simp
  have hσ : 2 * parAl a * parSigma a
      = 3 * parAl a * parRho a ^ 2 - 2 * parS a 1 * parRho a + 2 * parS a 0 + parM a 2 := by
    unfold parSigma; field_simp
  have key := parab_identity (parAl a) (parC a) (parRho a) (parSigma a) (parS a 1) (parS a 0)
    (parM a 3) (parM a 2) (parM a 1) (parM a 0)
    (a 0 0 + a 0 1 * u + a 0 2 * u ^ 2 + a 0 3 * u ^ 3 + a 0 4 * u ^ 4 + a 0 5 * u ^ 5) n u hρ hσ
  have eR : (parR a).eval u = parAl a * (u ^ 2 - parRho a * u - parSigma a) ^ 3
      + (-2 * parAl a * u ^ 2 + parS a 1 * u + parS a 0)
          * (u ^ 2 - parRho a * u - parSigma a) ^ 2
      + (parAl a * u ^ 4 + parM a 3 * u ^ 3 + parM a 2 * u ^ 2 + parM a 1 * u + parM a 0)
          * (u ^ 2 - parRho a * u - parSigma a)
      + (a 0 0 + a 0 1 * u + a 0 2 * u ^ 2 + a 0 3 * u ^ 3 + a 0 4 * u ^ 4 + a 0 5 * u ^ 5) := by
    simp [parR, eval_co, Finset.sum_range_succ]
  rw [pvalQ_explicit, eR]
  unfold tcoQ parB2 parG2 parB1 parG1
  linear_combination key + n ^ 3 * eE + n ^ 2 * u ^ 2 * eF + n ^ 2 * u * eS 1 + n ^ 2 * eS 0
    + n * u ^ 4 * eA + n * u ^ 3 * eM 3 + n * u ^ 2 * eM 2 + n * u * eM 1 + n * eM 0
    + n ^ 5 * hm.h50 + n ^ 4 * u * hm.h41 + n ^ 3 * u ^ 2 * hm.h32 + n ^ 2 * u ^ 3 * hm.h23
    + n ^ 4 * hm.h40 + n ^ 3 * u * hd

/-- The normal form at lattice points, in real terms. -/
theorem pv_parab (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0) (hf : a 2 2 < 0)
    (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (n u : ℤ) :
    pv a (n, u) = ((parAl a : ℝ) * (u : ℝ) ^ 2 + parB2 a * u + parG2 a) * tcoR a n u ^ 2
      + ((parB1 a : ℝ) * u + parG1 a) * tcoR a n u - parAl a * tcoR a n u ^ 3
      + aeval (u : ℝ) (parR a) := by
  have h1 := pval_ratCast a (n : ℚ) (u : ℚ)
  rw [pvalQ_parab hm h14 hd hf hbal] at h1
  have h2 := aeval_ratCast_eq (parR a) (u : ℚ)
  have h3 := tcoR_ratCast a (n : ℚ) (u : ℚ)
  push_cast at h1 h2 h3
  rw [h2, h3]
  exact h1

/-! ## Level curves -/

theorem natDegree_parLevel (h14 : 0 < a 1 4) (hf : a 2 2 < 0) (t : ℚ) :
    (parLevel a t).natDegree = 2 :=
  natDegree_quadratic (one_div_pos.mpr (parC_pos h14 hf)).ne'

theorem leadingCoeff_parLevel (h14 : 0 < a 1 4) (hf : a 2 2 < 0) (t : ℚ) :
    0 < (parLevel a t).leadingCoeff := by
  have hc := one_div_pos.mpr (parC_pos h14 hf)
  rw [parLevel, leadingCoeff_quadratic hc.ne']
  exact hc

/-- A point lies on the level curve of its own shifted coordinate. -/
theorem eval_parLevel (h14 : 0 < a 1 4) (hf : a 2 2 < 0) (n u : ℚ) :
    (parLevel a (tcoQ a n u)).eval u = n := by
  have hc := parC_pos h14 hf
  simp only [parLevel, tcoQ, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-- The shifted coordinate is constant along a level curve. -/
theorem tcoQ_parLevel (h14 : 0 < a 1 4) (hf : a 2 2 < 0) (t x : ℚ) :
    tcoQ a ((parLevel a t).eval x) x = t := by
  have hc := parC_pos h14 hf
  simp only [parLevel, tcoQ, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-- The restriction of the table to a level curve: a quadratic depending on the level plus the
residual polynomial. -/
theorem pcomp_parLevel (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0) (hf : a 2 2 < 0)
    (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (t : ℚ) :
    pcomp a (parLevel a t) X
      = C (parAl a * t ^ 2) * X ^ 2 + C (parB2 a * t ^ 2 + parB1 a * t) * X
        + C (parG2 a * t ^ 2 + parG1 a * t - parAl a * t ^ 3) + parR a := by
  refine Polynomial.funext fun x => ?_
  rw [eval_pcomp, eval_X, pvalQ_parab hm h14 hd hf hbal, tcoQ_parLevel h14 hf]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- When the residual has degree at least three its leading coefficient is positive, and its
degree is even if both sides of the axis belong to the cone. -/
theorem parR_high (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (hf : a 2 2 < 0) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (h3 : 3 ≤ (parR a).natDegree) :
    0 < (parR a).leadingCoeff ∧ (os = false → Even (parR a).natDegree) := by
  have hpt := eval_parLevel h14 hf ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ)
  obtain ⟨-, h0, hneg⟩ := h.level _ (natDegree_parLevel h14 hf _) (leadingCoeff_parLevel h14 hf _)
    0 0 hpt
  rw [pcomp_parLevel hm h14 hd hf hbal] at h0 hneg
  set t : ℚ := tcoQ a ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ)
  set q : ℚ[X] := C (parAl a * t ^ 2) * X ^ 2 + C (parB2 a * t ^ 2 + parB1 a * t) * X
    + C (parG2 a * t ^ 2 + parG1 a * t - parAl a * t ^ 3) with hq
  have hlt : q.natDegree < (parR a).natDegree :=
    lt_of_le_of_lt natDegree_quadratic_le (by omega)
  have hlc : (q + parR a).leadingCoeff = (parR a).leadingCoeff :=
    leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)
  have hnd : (q + parR a).natDegree = (parR a).natDegree :=
    natDegree_add_eq_right_of_natDegree_lt hlt
  have hne : parR a ≠ 0 := by
    intro h0'
    rw [h0', natDegree_zero] at h3
    omega
  rw [hlc] at h0
  have hpos : 0 < (parR a).leadingCoeff :=
    lt_of_le_of_ne h0 (Ne.symm (leadingCoeff_ne_zero.mpr hne))
  refine ⟨hpos, fun ho => ?_⟩
  have h1 := hneg ho
  rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero), hlc, hnd,
    leadingCoeff_neg, leadingCoeff_X] at h1
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h1
  linarith

/-- When the residual has degree at most two, the coefficient of `u ^ 2` along the level curve
through any lattice point is positive. -/
theorem parA_pos (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (hf : a 2 2 < 0) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (h2 : (parR a).natDegree ≤ 2)
    (n u : ℤ) : 0 < parAl a * tcoQ a n u ^ 2 + (parR a).coeff 2 := by
  have hpt := eval_parLevel h14 hf (n : ℚ) (u : ℚ)
  obtain ⟨hd2, h0, -⟩ := h.level _ (natDegree_parLevel h14 hf _) (leadingCoeff_parLevel h14 hf _)
    n u hpt
  rw [pcomp_parLevel hm h14 hd hf hbal] at hd2 h0
  set t : ℚ := tcoQ a (n : ℚ) (u : ℚ)
  set P : ℚ[X] := C (parAl a * t ^ 2) * X ^ 2 + C (parB2 a * t ^ 2 + parB1 a * t) * X
    + C (parG2 a * t ^ 2 + parG1 a * t - parAl a * t ^ 3) + parR a with hP
  have hle : P.natDegree ≤ 2 := natDegree_add_le_of_degree_le natDegree_quadratic_le h2
  have heq : P.natDegree = 2 := le_antisymm hle hd2
  have hPne : P ≠ 0 := by
    intro h0'
    rw [h0', natDegree_zero] at heq
    omega
  have hc2 : P.coeff 2 = parAl a * t ^ 2 + (parR a).coeff 2 := by
    rw [hP]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hl : 0 < P.leadingCoeff := lt_of_le_of_ne h0 (Ne.symm (leadingCoeff_ne_zero.mpr hPne))
  rwa [leadingCoeff, heq, hc2] at hl

/-- Values of a quadratic-minus-linear expression with rational coefficients at lattice points
have a common denominator. -/
theorem exists_common_den (x y z : ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ n u : ℤ, ∃ m : ℤ, (u : ℚ) ^ 2 - x * n - y * u - z = (m : ℚ) / D := by
  have hD : 0 < x.den * y.den * z.den := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  refine ⟨x.den * y.den * z.den, hD, fun n u => ⟨u ^ 2 * (x.den * y.den * z.den)
      - x.num * n * (y.den * z.den) - y.num * u * (x.den * z.den) - z.num * (x.den * y.den), ?_⟩⟩
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  have hz : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_pos.ne'
  rw [eq_div_iff (by push_cast; positivity)]
  push_cast
  linear_combination (-(n : ℚ) * (y.den * z.den)) * Rat.mul_den_eq_num x
    + (-(u : ℚ) * (x.den * z.den)) * Rat.mul_den_eq_num y
    + (-((x.den : ℚ) * y.den)) * Rat.mul_den_eq_num z

/-- A uniform lower bound for the coefficient of `u ^ 2` over all levels through lattice points,
when the residual has degree at most two. -/
theorem parA_lower (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (hf : a 2 2 < 0) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (h2 : (parR a).natDegree ≤ 2) :
    ∃ η > 0, ∀ n u : ℤ, η * (1 + tcoR a n u ^ 2)
      ≤ (parAl a : ℝ) * tcoR a n u ^ 2 + ((parR a).coeff 2 : ℝ) := by
  obtain ⟨D, hD, hden⟩ := exists_common_den (parC a) (parRho a) (parSigma a)
  have hal : (0 : ℝ) < parAl a := by exact_mod_cast parAl_pos h14 hf
  obtain ⟨η, hη, hb⟩ := quad_pos_on_lattice (parAl a : ℝ) 0 ((parR a).coeff 2 : ℝ) hal D hD
    {t : ℝ | ∃ n u : ℤ, t = tcoR a n u} (by
      rintro t ⟨n, u, rfl⟩
      obtain ⟨m, hm'⟩ := hden n u
      refine ⟨m, ?_⟩
      have := tcoR_ratCast a (n : ℚ) (u : ℚ)
      push_cast at this
      rw [this, tcoQ, hm']
      push_cast
      rfl) (by
      rintro t ⟨n, u, rfl⟩
      have h1 := parA_pos h hm h14 hd hf hbal h2 n u
      have h3 := tcoR_ratCast a (n : ℚ) (u : ℚ)
      push_cast at h3
      rw [h3]
      have h4 : ((0 : ℚ) : ℝ) < ((parAl a * tcoQ a n u ^ 2 + (parR a).coeff 2 : ℚ) : ℝ) :=
        Rat.cast_lt.2 h1
      push_cast at h4
      linarith)
  refine ⟨η, hη, fun n u => ?_⟩
  have := hb (tcoR a n u) ⟨n, u, rfl⟩
  linarith

end FueterPolya.DegreeFive

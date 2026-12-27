import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# Multiplicity five, vanishing cubic coefficient: the cancelling case

Here the coefficient of `n ^ 2` is a linear polynomial `G u + H` with `G > 0` and the coefficient
of `n` is a cubic with negative leading coefficient.  Dividing the cubic by the linear polynomial
produces a quadratic centre `w(u)`; in the shifted variable `t = n - w(u)` the table becomes
`(G u + H) t ^ 2 + r t + R(u)` with a constant `r` and a one-variable residual `R`.  A single
parabolic level curve shows that `R` has degree at least two and positive leading coefficient.
The resulting lower bounds `c u ^ 2 - K` and `c u t ^ 2 - K` on large rows feed the hyperbolic
counting primitive; the finitely many remaining rows are handled by the row lemma.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

/-! ## The division data -/

/-- Quadratic coefficient of the quotient of the `n`-coefficient by the `n ^ 2`-coefficient. -/
def balQ2 (a : Coeffs) : ℚ := a 1 3 / a 2 1

/-- Linear coefficient of the quotient. -/
def balQ1 (a : Coeffs) : ℚ := (a 1 2 - balQ2 a * a 2 0) / a 2 1

/-- Constant coefficient of the quotient. -/
def balQ0 (a : Coeffs) : ℚ := (a 1 1 - balQ1 a * a 2 0) / a 2 1

/-- Remainder of the division. -/
def balRem (a : Coeffs) : ℚ := a 1 0 - balQ0 a * a 2 0

/-- The centre of a row: minus one half of the quotient. -/
def balCentre (a : Coeffs) : ℚ[X] :=
  C (-(balQ2 a) / 2) * X ^ 2 + C (-(balQ1 a) / 2) * X + C (-(balQ0 a) / 2)

/-- The residual one-variable polynomial left after completing the square around the centre. -/
def balRes (a : Coeffs) : ℚ[X] :=
  co a 0 - co a 2 * balCentre a ^ 2 + C (balRem a) * balCentre a

/-- Shifting the height by `w` in a quadratic whose linear coefficient is `-2 q w + r`. -/
theorem shift_identity {K : Type*} [Field K] (q S r k n w : K) (hw : 2 * w = -S) :
    q * n ^ 2 + (q * S + r) * n + k
      = q * (n - w) ^ 2 + r * (n - w) + (k - q * w ^ 2 + r * w) := by
  linear_combination (q * n) * hw

/-- The normal form of the table in the shifted height variable, at rational points. -/
theorem pvalQ_balanced (hm : HighMult a) (h14 : a 1 4 = 0) (hd : a 3 1 = 0) (he : a 3 0 = 0)
    (h22 : a 2 2 = 0) (hG : a 2 1 ≠ 0) (n u : ℚ) :
    pvalQ a n u = (a 2 1 * u + a 2 0) * (n - (balCentre a).eval u) ^ 2
      + balRem a * (n - (balCentre a).eval u) + (balRes a).eval u := by
  have c13 : a 1 3 = balQ2 a * a 2 1 := by unfold balQ2; field_simp
  have c12 : a 1 2 = balQ1 a * a 2 1 + balQ2 a * a 2 0 := by unfold balQ1; field_simp; ring
  have c11 : a 1 1 = balQ0 a * a 2 1 + balQ1 a * a 2 0 := by unfold balQ0; field_simp; ring
  have c10 : a 1 0 = balRem a + balQ0 a * a 2 0 := by unfold balRem; ring
  have e2 : (co a 2).eval u = a 2 1 * u + a 2 0 := by
    simp [eval_co, Finset.sum_range_succ, h22, hm.h23]; ring
  have e0 : (co a 0).eval u
      = a 0 0 + a 0 1 * u + a 0 2 * u ^ 2 + a 0 3 * u ^ 3 + a 0 4 * u ^ 4 + a 0 5 * u ^ 5 := by
    simp [eval_co, Finset.sum_range_succ]
  have hw : 2 * (balCentre a).eval u = -(balQ2 a * u ^ 2 + balQ1 a * u + balQ0 a) := by
    simp [balCentre]; ring
  have key := shift_identity (a 2 1 * u + a 2 0) (balQ2 a * u ^ 2 + balQ1 a * u + balQ0 a)
    (balRem a) ((co a 0).eval u) n ((balCentre a).eval u) hw
  have eR : (balRes a).eval u = (co a 0).eval u
      - (a 2 1 * u + a 2 0) * (balCentre a).eval u ^ 2 + balRem a * (balCentre a).eval u := by
    simp [balRes, e2]
  rw [pvalQ_explicit, eR, ← key, e0]
  linear_combination n * c10 + n * u * c11 + n * u ^ 2 * c12 + n * u ^ 3 * c13
    + n ^ 5 * hm.h50 + n ^ 4 * u * hm.h41 + n ^ 3 * u ^ 2 * hm.h32 + n ^ 2 * u ^ 3 * hm.h23
    + n ^ 4 * hm.h40 + n * u ^ 4 * h14 + n ^ 3 * u * hd + n ^ 3 * he + n ^ 2 * u ^ 2 * h22

/-- The restriction of the table to a translate of the centre curve. -/
theorem pcomp_balanced (hm : HighMult a) (h14 : a 1 4 = 0) (hd : a 3 1 = 0) (he : a 3 0 = 0)
    (h22 : a 2 2 = 0) (hG : a 2 1 ≠ 0) (t : ℚ) :
    pcomp a (balCentre a + C t) X
      = C (t ^ 2 * a 2 1) * X + C (t ^ 2 * a 2 0 + balRem a * t) + balRes a := by
  refine Polynomial.funext fun x => ?_
  rw [eval_pcomp, pvalQ_balanced hm h14 hd he h22 hG]
  simp only [eval_add, eval_C, eval_X, eval_mul]
  ring

/-- The residual has degree at least two and positive leading coefficient. -/
theorem balRes_lead (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0) (hd : a 3 1 = 0)
    (he : a 3 0 = 0) (h22 : a 2 2 = 0) (hG : 0 < a 2 1) (hI : a 1 3 < 0) :
    2 ≤ (balRes a).natDegree ∧ 0 < (balRes a).leadingCoeff := by
  set t : ℚ := balQ0 a / 2 with ht
  have hlc : -(balQ2 a) / 2 ≠ 0 := by
    have : balQ2 a < 0 := div_neg_of_neg_of_pos hI hG
    linarith
  have hg : balCentre a + C t
      = C (-(balQ2 a) / 2) * X ^ 2 + C (-(balQ1 a) / 2) * X + C (-(balQ0 a) / 2 + t) := by
    rw [balCentre, add_assoc, ← C_add]
  have hdeg : (balCentre a + C t).natDegree = 2 := by rw [hg]; exact natDegree_quadratic hlc
  have hlead : 0 < (balCentre a + C t).leadingCoeff := by
    rw [hg, leadingCoeff_quadratic hlc]
    have : balQ2 a < 0 := div_neg_of_neg_of_pos hI hG
    linarith
  have hpt : (balCentre a + C t).eval ((0 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
    rw [hg]; simp [ht]; ring
  obtain ⟨h2, h0, -⟩ := h.level _ hdeg hlead 0 0 hpt
  have hid := pcomp_balanced hm h14 hd he h22 hG.ne' t
  set P := pcomp a (balCentre a + C t) X with hP
  set d := P.natDegree with hd'
  have hPne : P ≠ 0 := by
    intro h0'
    rw [hd', h0', natDegree_zero] at h2
    omega
  have hcoeff : (balRes a).coeff d = P.leadingCoeff := by
    have := congrArg (fun p : ℚ[X] => p.coeff d) hid
    have hd1 : ¬(d = 1) := by omega
    have hd0 : ¬(d = 0) := by omega
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, hd1, hd0, ↓reduceIte, mul_zero,
      zero_add, add_zero] at this
    exact this.symm
  have hpos : 0 < (balRes a).coeff d := by
    rw [hcoeff]
    exact lt_of_le_of_ne h0 (Ne.symm (leadingCoeff_ne_zero.mpr hPne))
  have hle : (balRes a).natDegree ≤ d := by
    have hR : balRes a = P - (C (t ^ 2 * a 2 1) * X + C (t ^ 2 * a 2 0 + balRem a * t)) := by
      rw [hid]; ring
    rw [hR]
    refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
    exact (natDegree_linear_le).trans (by omega)
  have heq : (balRes a).natDegree = d := le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')
  refine ⟨heq ▸ h2, ?_⟩
  rw [leadingCoeff, heq]
  exact hpos

/-- **Multiplicity five, vanishing cubic coefficient, cancelling discriminant.**  A power saving
on the whole original cone. -/
theorem saving_m5_balanced (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0)
    (h05 : 0 < a 0 5) (hd : a 3 1 = 0) (he : a 3 0 = 0) (h22 : a 2 2 = 0) (hG : 0 < a 2 1)
    (hI : a 1 3 < 0) (hbal : a 1 3 ^ 2 = 4 * a 2 1 * a 0 5) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  have _ := h05
  have _ := hbal
  refine ⟨δ₀, h.pos, ?_⟩
  obtain ⟨hR2, hRl⟩ := balRes_lead h hm h14 hd he h22 hG hI
  obtain ⟨c, hc, K, hRK⟩ := poly_ge_sq (balRes a) hR2 hRl 0
  have hG' : (0 : ℝ) < (a 2 1 : ℝ) := by exact_mod_cast hG
  set G : ℝ := (a 2 1 : ℝ) with hGdef
  set H : ℝ := (a 2 0 : ℝ) with hHdef
  set r : ℝ := (balRem a : ℝ) with hrdef
  set U : ℕ := ⌈2 * |H| / G⌉₊ + 1 with hU
  have hbig : PowerSaving (pv a) {z : ℤ × ℤ | (U : ℤ) < z.2} := by
    refine powerSaving_of_hyperbolic_swap
      (fun u => (((balCentre a).eval (u : ℚ) : ℚ) : ℝ)) (min c (G / 4)) (|K| + r ^ 2 / G)
      (lt_min hc (by positivity)) 1 le_rfl ?_
    rintro ⟨n, u⟩ hz
    have hzu : (U : ℤ) < u := hz
    have huU : (U : ℝ) < (u : ℝ) := by exact_mod_cast hzu
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by
      rw [hU]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * |H| / G⌉₊]
    have hUH : 2 * |H| / G ≤ (U : ℝ) := by
      rw [hU]; push_cast; linarith [Nat.le_ceil (2 * |H| / G)]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by linarith
    have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
    have hGu : 2 * |H| ≤ G * u := by
      have := (div_le_iff₀ hG').mp (hUH.trans huU.le)
      linarith
    set t : ℝ := (n : ℝ) - (((balCentre a).eval (u : ℚ) : ℚ) : ℝ) with htdef
    have hval : pv a (n, u) = (G * u + H) * t ^ 2 + r * t + aeval (u : ℝ) (balRes a) := by
      have h1 := pval_ratCast a (n : ℚ) (u : ℚ)
      rw [pvalQ_balanced hm h14 hd he h22 hG.ne'] at h1
      have h2 := aeval_ratCast_eq (balRes a) (u : ℚ)
      push_cast at h1 h2
      rw [h2]
      exact h1
    have hRu : c * (u : ℝ) ^ 2 - K ≤ aeval (u : ℝ) (balRes a) := hRK _ (by linarith)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hq : G / 2 * u * t ^ 2 ≤ (G * u + H) * t ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le H]) ht2
    have hsq : 0 ≤ G / 4 * t ^ 2 + r * t + r ^ 2 / G := by
      have : G / 4 * t ^ 2 + r * t + r ^ 2 / G = (G * t / 2 + r) ^ 2 / G := by
        field_simp; ring
      rw [this]; positivity
    have hut : G / 4 * t ^ 2 ≤ G / 4 * u * t ^ 2 := by
      have : 0 ≤ G / 4 * t ^ 2 := by positivity
      nlinarith
    have hmain : G / 4 * u * t ^ 2 + c * (u : ℝ) ^ 2 - K - r ^ 2 / G ≤ pv a (n, u) := by
      rw [hval]; linarith
    have hA : 0 ≤ G / 4 * u * t ^ 2 := by positivity
    have hB : 0 ≤ c * (u : ℝ) ^ 2 := by positivity
    have hu2 : 0 ≤ (u : ℝ) ^ 2 := sq_nonneg _
    have hut2 : 0 ≤ (u : ℝ) * t ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · show u ≠ 0
      intro h0; rw [h0] at hu0; simp at hu0
    · show min c (G / 4) * |(u : ℝ)| ^ 2 - (|K| + r ^ 2 / G) ≤ pv a (n, u)
      rw [sq_abs]
      have := mul_le_mul_of_nonneg_right (min_le_left c (G / 4)) hu2
      linarith [le_abs_self K]
    · show min c (G / 4) * |(u : ℝ)| ^ 1 * t ^ 2 - (|K| + r ^ 2 / G) ≤ pv a (n, u)
      rw [pow_one, abs_of_pos hu0, mul_assoc]
      have := mul_le_mul_of_nonneg_right (min_le_right c (G / 4)) hut2
      linarith [le_abs_self K]
  refine ((h.powerSaving_rows U).union hbig).mono ?_
  intro z hz
  by_cases hzu : (U : ℤ) < z.2
  · exact Or.inr hzu
  · refine Or.inl ⟨hz, ?_⟩
    have h0 : 0 ≤ z.2 := hz.2.2 rfl
    rw [abs_of_nonneg h0]
    exact not_lt.mp hzu

end FueterPolya.DegreeFive

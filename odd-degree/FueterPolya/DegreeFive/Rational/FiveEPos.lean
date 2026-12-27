import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# Multiplicity five at a boundary ray with positive cubic coefficient

The top form is a positive multiple of `u ^ 5`, the coefficient of `n ^ 3` is a positive
constant, and the coefficients of `n ^ 5` and `n ^ 4` vanish.  Restricting to the curve
`(n, u) = (t ^ 5, t ^ 3)` shows that the coefficient of `n ^ 2 * u ^ 2` is nonnegative.  Every
remaining monomial has weighted degree below that of `n ^ 3` and `u ^ 5`, so it is absorbed, and
the polynomial is bounded below by a positive multiple of `n ^ 3 + u ^ 5` up to a constant.  A
box count in the two coordinates then gives the power saving.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

/-! ## The sign of the coefficient of `n ^ 2 * u ^ 2` -/

/-- The restriction to the curve `(t ^ 5, t ^ 3)`, sorted by powers of the parameter. -/
theorem pcomp_five_three (a : Coeffs) (hm : HighMult a) (h14 : a 1 4 = 0) (hd : a 3 1 = 0) :
    pcomp a (X ^ 5) (X ^ 3) =
      C (a 2 2) * X ^ 16 +
        (C (a 3 0) * X ^ 15 + C (a 0 5) * X ^ 15 + C (a 1 3) * X ^ 14 + C (a 2 1) * X ^ 13 +
          C (a 0 4) * X ^ 12 + C (a 1 2) * X ^ 11 + C (a 2 0) * X ^ 10 + C (a 0 3) * X ^ 9 +
          C (a 1 1) * X ^ 8 + C (a 0 2) * X ^ 6 + C (a 1 0) * X ^ 5 + C (a 0 1) * X ^ 3 +
          C (a 0 0)) := by
  unfold pcomp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hm.h50, hm.h41, hm.h32, hm.h23,
    hm.h40, h14, hd, map_zero]
  ring

/-- The curve `(t ^ 5, t ^ 3)` eventually lies in every one-sided cone around the axis. -/
theorem curve_five_three_mem (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone 0 δ true,
      (X ^ 5 : ℚ[X]).eval (t : ℚ) = (z.1 : ℚ) ∧ (X ^ 3 : ℚ[X]).eval (t : ℚ) = (z.2 : ℚ) := by
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / δ)
  filter_upwards [Filter.eventually_ge_atTop (max 1 T)] with t ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (le_max_left 1 T).trans ht
  have htT : (T : ℝ) ≤ t := by exact_mod_cast (le_max_right 1 T).trans ht
  have hδt : 1 ≤ δ * t := by
    have h1 : 1 / δ < t := hT.trans_le htT
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have ht0 : (0 : ℝ) < t := by linarith
  refine ⟨((t : ℤ) ^ 5, (t : ℤ) ^ 3), ⟨?_, ?_, fun _ => ?_⟩, by simp, by simp⟩
  · have : (0 : ℤ) < t := by exact_mod_cast ht0
    positivity
  · push_cast
    rw [zero_mul, sub_zero, abs_of_nonneg (by positivity)]
    have h3 : (0 : ℝ) < (t : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hδt h3.le,
      mul_le_mul_of_nonneg_left ht1 (mul_nonneg hδ.le (mul_nonneg h3.le ht0.le))]
  · positivity

/-- In the present case the coefficient of `n ^ 2 * u ^ 2` is nonnegative. -/
theorem Adm.m5_f_nonneg (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0)
    (hd : a 3 1 = 0) : 0 ≤ a 2 2 := by
  have hl := h.leadingCoeff_nonneg (X ^ 5) (X ^ 3) (curve_five_three_mem δ₀ h.pos)
  have hdeg : (pcomp a (X ^ 5) (X ^ 3)).natDegree ≤ 16 := by
    rw [pcomp_five_three a hm h14 hd]
    compute_degree
  have h16 := coeff_nonneg_of_leadingCoeff_nonneg _ 16 hdeg hl
  rw [pcomp_five_three a hm h14 hd] at h16
  simpa [coeff_X_pow] using h16

/-! ## Absorbing the monomials of lower weight -/

/-- A monomial whose weight, with `n` of weight five and `u` of weight three, is below fifteen
is at most a prescribed small multiple of `n ^ 3 + u ^ 5` plus a constant. -/
theorem young_mono (j i : ℕ) (hw : 5 * j + 3 * i < 15) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ n u : ℝ, 0 ≤ n → 0 ≤ u → n ^ j * u ^ i ≤ ε * (n ^ 3 + u ^ 5) + K := by
  obtain ⟨w, hw'⟩ : ∃ w, 5 * j + 3 * i + (w + 1) = 15 := ⟨14 - (5 * j + 3 * i), by omega⟩
  set L : ℝ := max 1 (1 / ε) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hLε : 1 ≤ ε * L := by
    have h1 : 1 / ε ≤ L := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    linarith
  refine ⟨ε * L ^ 15, fun n u hn hu => ?_⟩
  set x : ℝ := n ^ 3 with hx
  set y : ℝ := u ^ 5 with hy
  set M : ℝ := L ^ 15 with hM
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hM0 : 0 ≤ M := by positivity
  set S : ℝ := x + y + M with hS
  have hS0 : 0 ≤ S := by positivity
  have hpow : (n ^ j * u ^ i * L ^ (w + 1)) ^ 15 ≤ S ^ 15 := by
    calc (n ^ j * u ^ i * L ^ (w + 1)) ^ 15
        = x ^ (5 * j) * y ^ (3 * i) * M ^ (w + 1) := by
          rw [hx, hy, hM]; ring
      _ ≤ S ^ (5 * j) * S ^ (3 * i) * S ^ (w + 1) := by
          have h1 : x ≤ S := by linarith
          have h2 : y ≤ S := by linarith
          have h3 : M ≤ S := by linarith
          gcongr
      _ = S ^ 15 := by rw [← pow_add, ← pow_add, hw']
  have hle : n ^ j * u ^ i * L ^ (w + 1) ≤ S :=
    (pow_le_pow_iff_left₀ (by positivity) hS0 (by norm_num)).1 hpow
  have hLw : L ≤ L ^ (w + 1) := le_self_pow₀ hL1 (by omega)
  have hmon : 0 ≤ n ^ j * u ^ i := by positivity
  have h1 : n ^ j * u ^ i * L ≤ x + y + M :=
    (mul_le_mul_of_nonneg_left hLw hmon).trans hle
  have h2 : n ^ j * u ^ i ≤ ε * (n ^ j * u ^ i * L) := by
    have := mul_le_mul_of_nonneg_left hLε hmon
    linarith
  have h3 : ε * (n ^ j * u ^ i * L) ≤ ε * (x + y + M) := mul_le_mul_of_nonneg_left h1 hε.le
  linarith

/-- A lower-weight monomial with an arbitrary real coefficient is bounded below by a prescribed
small negative multiple of `n ^ 3 + u ^ 5` minus a constant. -/
theorem m5_term_ge (c : ℝ) (j i : ℕ) (hw : 5 * j + 3 * i < 15) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, ∀ n u : ℝ, 0 ≤ n → 0 ≤ u → -(η * (n ^ 3 + u ^ 5)) - K ≤ c * n ^ j * u ^ i := by
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨K, hK⟩ := young_mono j i hw (η / (|c| + 1)) (by positivity)
  refine ⟨(|c| + 1) * |K|, fun n u hn hu => ?_⟩
  have h1 := hK n u hn hu
  have hT : 0 ≤ n ^ 3 + u ^ 5 := by positivity
  have hmon : 0 ≤ n ^ j * u ^ i := by positivity
  have h2 : n ^ j * u ^ i ≤ η / (|c| + 1) * (n ^ 3 + u ^ 5) + |K| := h1.trans (by
    linarith [le_abs_self K])
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have h4 : (|c| + 1) * (η / (|c| + 1) * (n ^ 3 + u ^ 5) + |K|)
      = η * (n ^ 3 + u ^ 5) + (|c| + 1) * |K| := by
    field_simp
  have h5 : -((|c| + 1) * (n ^ j * u ^ i)) ≤ c * n ^ j * u ^ i := by
    have : -(|c| * (n ^ j * u ^ i)) ≤ c * (n ^ j * u ^ i) := by
      have := neg_abs_le (c * (n ^ j * u ^ i))
      rwa [abs_mul, abs_of_nonneg hmon] at this
    linarith
  linarith

/-! ## The lower bound and the count -/

/-- The lower bound by a positive multiple of `n ^ 3 + u ^ 5`, up to an additive constant, on
the closed quadrant of real points. -/
theorem m5_epos_bound (a : Coeffs) (hm : HighMult a) (h14 : a 1 4 = 0) (h05 : 0 < a 0 5)
    (hd : a 3 1 = 0) (he : 0 < a 3 0) (hf : 0 ≤ a 2 2) :
    ∃ c > 0, ∃ K : ℝ, ∀ n u : ℝ, 0 ≤ n → 0 ≤ u → c * (n ^ 3 + u ^ 5) - K ≤ pval a n u := by
  have he' : (0 : ℝ) < a 3 0 := by exact_mod_cast he
  have hb' : (0 : ℝ) < a 0 5 := by exact_mod_cast h05
  have hf' : (0 : ℝ) ≤ a 2 2 := by exact_mod_cast hf
  set m : ℝ := min (a 3 0 : ℝ) (a 0 5 : ℝ) with hmdef
  have hm0 : 0 < m := lt_min he' hb'
  have hη : 0 < m / 22 := by positivity
  obtain ⟨K00, k00⟩ := m5_term_ge (a 0 0) 0 0 (by norm_num) _ hη
  obtain ⟨K01, k01⟩ := m5_term_ge (a 0 1) 0 1 (by norm_num) _ hη
  obtain ⟨K02, k02⟩ := m5_term_ge (a 0 2) 0 2 (by norm_num) _ hη
  obtain ⟨K03, k03⟩ := m5_term_ge (a 0 3) 0 3 (by norm_num) _ hη
  obtain ⟨K04, k04⟩ := m5_term_ge (a 0 4) 0 4 (by norm_num) _ hη
  obtain ⟨K10, k10⟩ := m5_term_ge (a 1 0) 1 0 (by norm_num) _ hη
  obtain ⟨K11, k11⟩ := m5_term_ge (a 1 1) 1 1 (by norm_num) _ hη
  obtain ⟨K12, k12⟩ := m5_term_ge (a 1 2) 1 2 (by norm_num) _ hη
  obtain ⟨K13, k13⟩ := m5_term_ge (a 1 3) 1 3 (by norm_num) _ hη
  obtain ⟨K20, k20⟩ := m5_term_ge (a 2 0) 2 0 (by norm_num) _ hη
  obtain ⟨K21, k21⟩ := m5_term_ge (a 2 1) 2 1 (by norm_num) _ hη
  refine ⟨m / 2, by positivity,
    K00 + K01 + K02 + K03 + K04 + K10 + K11 + K12 + K13 + K20 + K21, fun n u hn hu => ?_⟩
  have e3 : m * n ^ 3 ≤ (a 3 0 : ℝ) * n ^ 3 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have e5 : m * u ^ 5 ≤ (a 0 5 : ℝ) * u ^ 5 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have e22 : 0 ≤ (a 2 2 : ℝ) * n ^ 2 * u ^ 2 := by positivity
  rw [pval_explicit]
  simp only [hm.h50, hm.h41, hm.h32, hm.h23, hm.h40, h14, hd, Rat.cast_zero, zero_mul, add_zero,
    pow_zero, mul_one]
  have := k00 n u hn hu; have := k01 n u hn hu; have := k02 n u hn hu
  have := k03 n u hn hu; have := k04 n u hn hu; have := k10 n u hn hu
  have := k11 n u hn hu; have := k12 n u hn hu; have := k13 n u hn hu
  have := k20 n u hn hu; have := k21 n u hn hu
  simp only [pow_zero, mul_one] at *
  linarith

/-- Multiplicity five at a boundary ray with positive constant coefficient of `n ^ 3`: the
values on the cone admit a power saving. -/
theorem saving_m5_epos (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0) (h05 : 0 < a 0 5)
    (hd : a 3 1 = 0) (he : 0 < a 3 0) : ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  obtain ⟨c, hc, K, hK⟩ := m5_epos_bound a hm h14 h05 hd he (h.m5_f_nonneg hm h14 hd)
  refine ⟨δ₀, h.pos, powerSaving_of_rows (fun _ => 0) c K hc 3 5 (by norm_num) (by norm_num)
    (by norm_num) fun z hz => ?_⟩
  obtain ⟨hz1, -, hz2⟩ := hz
  have hn : (0 : ℝ) ≤ z.1 := by exact_mod_cast hz1.le
  have hu : (0 : ℝ) ≤ z.2 := by exact_mod_cast hz2 rfl
  have hb := hK z.1 z.2 hn hu
  have h3 : (0 : ℝ) ≤ (z.1 : ℝ) ^ 3 := by positivity
  have h5 : (0 : ℝ) ≤ (z.2 : ℝ) ^ 5 := by positivity
  rw [sub_zero, abs_of_nonneg hn, abs_of_nonneg hu]
  change _ ≤ pval a z.1 z.2 ∧ _ ≤ pval a z.1 z.2
  constructor <;> nlinarith

end FueterPolya.DegreeFive

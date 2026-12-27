import FueterPolya.Branches.Basic

/-!
# Polynomial growth of the real zeros along a parameter

The real zeros of `x ↦ B(t, x)` are bounded by a fixed power of `t` for large `t`.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- A bound for the real zeros in terms of bounds for the coefficients. -/
theorem abs_root_le {Q : Polynomial (Polynomial ℝ)} {t m : ℝ} (hm0 : 0 < m)
    (hm : m ≤ |Q.leadingCoeff.eval t|) (b : ℕ → ℝ)
    (hb : ∀ i ∈ Finset.range Q.natDegree, |(Q.coeff i).eval t| ≤ b i) {x : ℝ}
    (hx : Q.evalEval t x = 0) :
    |x| ≤ max 1 ((∑ i ∈ Finset.range Q.natDegree, b i) / m) := by
  set n := Q.natDegree with hn
  set S : ℝ := ∑ i ∈ Finset.range n, b i with hS
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨hy1, hy2⟩ := hcon
  set y := |x| with hy
  have hy0 : 0 < y := lt_trans one_pos hy1
  have hyn : 0 < y ^ n := pow_pos hy0 n
  rw [div_lt_iff₀ hm0] at hy2
  rw [evalEval_eq_sum_range (Nat.lt_succ_self _), Finset.sum_range_succ] at hx
  have hlead : Q.leadingCoeff.eval t * x ^ n
      = -∑ i ∈ Finset.range n, (Q.coeff i).eval t * x ^ i := by
    rw [leadingCoeff]; linarith
  have hsum : |Q.leadingCoeff.eval t| * y ^ n ≤ S * (y ^ n / y) := by
    calc |Q.leadingCoeff.eval t| * y ^ n = |Q.leadingCoeff.eval t * x ^ n| := by
          rw [abs_mul, abs_pow]
      _ = |∑ i ∈ Finset.range n, (Q.coeff i).eval t * x ^ i| := by rw [hlead, abs_neg]
      _ ≤ ∑ i ∈ Finset.range n, |(Q.coeff i).eval t * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, b i * (y ^ n / y) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          refine mul_le_mul (hb i hi) ?_ (pow_nonneg hy0.le i) ((abs_nonneg _).trans (hb i hi))
          rw [le_div_iff₀ hy0, ← pow_succ]
          exact pow_le_pow_right₀ hy1.le (Finset.mem_range.mp hi)
      _ = S * (y ^ n / y) := by rw [hS, Finset.sum_mul]
  have h1 : m * y ^ n ≤ S * (y ^ n / y) :=
    le_trans (mul_le_mul_of_nonneg_right hm hyn.le) hsum
  have h2 : S * (y ^ n / y) = (S / y) * y ^ n := by field_simp
  rw [h2] at h1
  have h3 : m ≤ S / y := le_of_mul_le_mul_right h1 hyn
  rw [le_div_iff₀ hy0] at h3
  linarith

/-- A real polynomial is bounded by a multiple of a power on `[1, ∞)`. -/
theorem abs_eval_le_mul_pow (p : Polynomial ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |p.eval t| ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * t ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)

/-- A nonzero real polynomial is eventually bounded away from zero. -/
theorem exists_abs_eval_ge {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ m > 0, ∃ T : ℝ, ∀ t ≥ T, m ≤ |p.eval t| := by
  by_cases hdeg : 0 < p.degree
  · have h := p.abs_tendsto_atTop hdeg
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop 1)
    exact ⟨1, one_pos, T, hT⟩
  · have hC := eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hC, h, C_0])
    refine ⟨|p.coeff 0|, abs_pos.mpr hc, 0, fun t _ => ?_⟩
    rw [hC, eval_C, coeff_C_zero]

/-- **Growth of zeros.**  The real zeros of `x ↦ B(t, x)` are `O(t ^ L)` for a fixed `L`. -/
theorem exists_root_growth {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    ∃ (K : ℝ) (L : ℕ) (T : ℝ), ∀ t ≥ T, ∀ x : ℝ, B.evalEval t x = 0 → |x| ≤ K * t ^ L := by
  obtain ⟨m, hm0, T, hT⟩ := exists_abs_eval_ge (leadingCoeff_ne_zero.mpr hB)
  set n := B.natDegree with hn
  set k : ℕ → ℝ := fun i => ∑ l ∈ Finset.range ((B.coeff i).natDegree + 1), |(B.coeff i).coeff l|
    with hk
  have hk0 : ∀ i, 0 ≤ k i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set L : ℕ := ∑ i ∈ Finset.range n, (B.coeff i).natDegree with hL
  set S : ℝ := ∑ i ∈ Finset.range n, k i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hk0 i
  refine ⟨1 + S / m, L, max T 1, fun t ht x hx => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have hpow1 : (1 : ℝ) ≤ t ^ L := one_le_pow₀ ht1
  have hb : ∀ i ∈ Finset.range n, |(B.coeff i).eval t| ≤ k i * t ^ L := by
    intro i hi
    refine (abs_eval_le_mul_pow (B.coeff i) ht1).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 ?_) (hk0 i)
    exact Finset.single_le_sum (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hi
  have h := abs_root_le hm0 (hT t htT) (fun i => k i * t ^ L) hb hx
  rw [← Finset.sum_mul] at h
  refine h.trans (max_le ?_ ?_)
  · have : 0 ≤ S / m * t ^ L := by positivity
    linarith
  · have : S * t ^ L / m = S / m * t ^ L := by ring
    rw [this, add_mul]
    linarith

end

end FueterPolya

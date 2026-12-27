import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs

/-!
# A positive form at the direction gives a power saving

Writing a quintic in chart coordinates as a sum of its homogeneous parts, suppose that the part of
degree `k` (with `3 ≤ k ≤ 5`) is positive at the slope `s₀` and that the parts of higher degree
contribute a nonnegative amount on a cone around `s₀`.  Then on a narrower cone the polynomial
dominates a positive multiple of the `k`-th power of the height, up to an additive constant, and
counting by rows with the exponents `(k, k)` gives a power saving there.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Finset Polynomial

/-- All six forms of a coefficient table are bounded by one constant on the slopes within `1`
of `s₀`. -/
theorem exists_forms_bound (a : Coeffs) (s₀ : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ j < 6, ∀ s : ℝ, |s - s₀| ≤ 1 → |aeval s (form a j)| ≤ G := by
  choose C hC using fun j : ℕ => abs_aeval_sub_le (form a j) s₀
  have hterm : ∀ j : ℕ, 0 ≤ |aeval s₀ (form a j)| + |C j| := fun j => by positivity
  refine ⟨∑ j ∈ range 6, (|aeval s₀ (form a j)| + |C j|),
    Finset.sum_nonneg fun j _ => hterm j, fun j hj s hs => ?_⟩
  have h1 := hC j s hs
  have h2 : C j * |s - s₀| ≤ |C j| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_left hs (abs_nonneg (C j)))
  have h3 : |aeval s (form a j)| ≤ |aeval s₀ (form a j)| + |C j| := by
    have := abs_sub_abs_le_abs_sub (aeval s (form a j)) (aeval s₀ (form a j))
    linarith
  exact h3.trans (Finset.single_le_sum (f := fun j => |aeval s₀ (form a j)| + |C j|)
    (fun i _ => hterm i) (Finset.mem_range.2 hj))

/-- A linear gain in the height absorbs a term of one degree less, up to a constant. -/
theorem pow_absorb (c G : ℝ) (hc : 0 < c) (hG : 0 ≤ G) (k : ℕ) (hk : 1 ≤ k) (hk5 : k ≤ 5)
    (n : ℝ) (hn : 1 ≤ n) :
    G * n ^ (k - 1) ≤ c * n ^ k + G * (G / c + 1) ^ 5 := by
  have hn0 : 0 ≤ n := by linarith
  have hM : 0 ≤ G / c := by positivity
  rcases le_or_gt (G / c) n with h | h
  · have h' : G ≤ c * n := by rwa [div_le_iff₀ hc, mul_comm] at h
    have e : n ^ k = n * n ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have : G * n ^ (k - 1) ≤ c * n ^ k := by
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' (by positivity)
    have : 0 ≤ G * (G / c + 1) ^ 5 := by positivity
    linarith
  · have h1 : n ^ (k - 1) ≤ (G / c + 1) ^ (k - 1) := pow_le_pow_left₀ hn0 (by linarith) _
    have h2 : (G / c + 1) ^ (k - 1) ≤ (G / c + 1) ^ 5 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hG
    have : 0 ≤ c * n ^ k := by positivity
    linarith

/-- If the degree-`k` form is positive at `s₀` and the higher forms contribute nonnegatively on a
cone around `s₀`, then the polynomial has a power saving on some narrower cone. -/
theorem powerSaving_of_form_pos (a : Coeffs) (s₀ δ₀ : ℝ) (os : Bool) (hδ₀ : 0 < δ₀) (k : ℕ)
    (hk : 3 ≤ k) (hk5 : k ≤ 5)
    (hhigh : ∀ z ∈ cone s₀ δ₀ os,
      0 ≤ ∑ j ∈ Finset.Ioc k 5, (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) (form a j))
    (hpos : 0 < aeval s₀ (form a k)) :
    ∃ δ > 0, PowerSaving (pv a) (cone s₀ δ os) := by
  set c₀ : ℝ := aeval s₀ (form a k) with hc₀
  obtain ⟨C, hC⟩ := abs_aeval_sub_le (form a k) s₀
  obtain ⟨G, hG, hGb⟩ := exists_forms_bound a s₀
  have hC1 : 0 < |C| + 1 := by positivity
  set δ : ℝ := min δ₀ (min 1 (c₀ / (2 * (|C| + 1)))) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (lt_min one_pos (by positivity))
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : (|C| + 1) * δ ≤ c₀ / 2 := by
    have h : δ ≤ c₀ / (2 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨δ, hδpos, ?_⟩
  have hkr : (k : ℝ)⁻¹ ≤ 3⁻¹ := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    exact inv_anti₀ (by norm_num) this
  refine powerSaving_of_rows (fun n => s₀ * n) (c₀ / 4) (5 * G * (5 * G / (c₀ / 4) + 1) ^ 5)
    (by positivity) k k (by omega) (by omega) (by linarith) fun z hz => ?_
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hn1 : (1 : ℝ) ≤ z.1 := by exact_mod_cast hz1
  have hn0 : (0 : ℝ) < z.1 := by linarith
  have hw : |(z.2 : ℝ) - s₀ * z.1| ≤ z.1 := hz2.trans (by nlinarith)
  -- the slope is within `δ` of `s₀`
  have hs : |(z.2 : ℝ) / z.1 - s₀| ≤ δ := by
    have e : (z.2 : ℝ) / z.1 - s₀ = ((z.2 : ℝ) - s₀ * z.1) / z.1 := by
      field_simp
    rw [e, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    exact hz2
  have hs1 : |(z.2 : ℝ) / z.1 - s₀| ≤ 1 := hs.trans hδ1
  -- the main form stays at least half of its value at `s₀`
  have hmain : c₀ / 2 ≤ aeval ((z.2 : ℝ) / z.1) (form a k) := by
    have h1 := hC _ hs1
    have h2 : C * |(z.2 : ℝ) / z.1 - s₀| ≤ (|C| + 1) * δ :=
      mul_le_mul ((le_abs_self C).trans (by linarith)) hs (abs_nonneg _) hC1.le
    have h3 := (abs_le.1 (h1.trans h2)).1
    linarith
  -- the forms below the main one
  have hlow : -(5 * G * (z.1 : ℝ) ^ (k - 1)) ≤
      ∑ j ∈ range k, (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) (form a j) := by
    have hb : ∀ j ∈ range k, -(G * (z.1 : ℝ) ^ (k - 1)) ≤
        (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) (form a j) := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have h1 := (abs_le.1 (hGb j (by omega) _ hs1)).1
      have h2 : (z.1 : ℝ) ^ j ≤ (z.1 : ℝ) ^ (k - 1) := pow_le_pow_right₀ hn1 (by omega)
      have h3 : (0 : ℝ) < (z.1 : ℝ) ^ j := by positivity
      nlinarith
    have hsum := Finset.sum_le_sum hb
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
    have hGn : 0 ≤ G * (z.1 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hIoc : Finset.Ico (k + 1) 6 = Finset.Ioc k 5 := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hsplit : pv a z = ∑ j ∈ range k, (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) (form a j)
      + (z.1 : ℝ) ^ k * aeval ((z.2 : ℝ) / z.1) (form a k)
      + ∑ j ∈ Finset.Ioc k 5, (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) (form a j) := by
    rw [pv, pval_eq_forms a _ _ hn0.ne', ← Finset.sum_range_succ, ← hIoc,
      Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 6)]
  have hhi := hhigh z ⟨hz1, hz2.trans (by nlinarith), hz3⟩
  have habs := pow_absorb (c₀ / 4) (5 * G) (by positivity) (by positivity) k (by omega) hk5
    (z.1 : ℝ) hn1
  have hnk : (0 : ℝ) < (z.1 : ℝ) ^ k := by positivity
  have hkey : c₀ / 4 * (z.1 : ℝ) ^ k - 5 * G * (5 * G / (c₀ / 4) + 1) ^ 5 ≤ pv a z := by
    rw [hsplit]
    nlinarith
  refine ⟨by rwa [abs_of_pos hn0], ?_⟩
  have hp : |(z.2 : ℝ) - s₀ * z.1| ^ k ≤ (z.1 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) hw k
  have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ c₀ / 4)
  linarith

end FueterPolya.DegreeFive

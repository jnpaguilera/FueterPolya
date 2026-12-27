import FueterPolya.DegreeThree.Analysis

/-!
# Counting lattice points under the cone bounds

If a function on the quadrant lattice is bounded below by `c (x + y)² - C` and, for one of
finitely many slopes `r`, by `c |y - r (x + y)|³ - C`, then it takes too few small values to be
a bijection onto the natural numbers.
-/

namespace FueterPolya.DegreeThree

open Finset

open Classical in
/-- Lattice points of height at most `S` in a strip of width `W` about a line. -/
noncomputable def strip (r : ℝ) (S W : ℕ) : Finset (ℕ × ℕ) :=
  ((range (S + 1)) ×ˢ (range (S + 1))).filter
    (fun q : ℕ × ℕ => q.1 + q.2 ≤ S ∧ |(q.2 : ℝ) - r * ((q.1 : ℝ) + q.2)| ≤ W)

theorem card_strip_le (r : ℝ) (S W : ℕ) : (strip r S W).card ≤ (S + 1) * (2 * W + 3) := by
  classical
  have hcard : ((range (S + 1)) ×ˢ (Finset.Icc (-((W : ℤ) + 1)) (W + 1))).card
      = (S + 1) * (2 * W + 3) := by
    rw [card_product, card_range, Int.card_Icc]
    congr 1
    omega
  rw [← hcard]
  apply card_le_card_of_injOn
    (fun q : ℕ × ℕ => (q.1 + q.2, (q.2 : ℤ) - ⌊r * ((q.1 : ℝ) + q.2)⌋))
  · intro q hq
    simp only [strip, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq
    obtain ⟨-, hs, hw⟩ := hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, Finset.mem_Icc]
    refine ⟨by omega, ?_, ?_⟩
    · have h1 := Int.floor_le (r * ((q.1 : ℝ) + q.2))
      have h2 := (abs_le.1 hw).1
      have : (-((W : ℝ) + 1)) ≤ ((q.2 : ℤ) - ⌊r * ((q.1 : ℝ) + q.2)⌋ : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    · have h1 := Int.lt_floor_add_one (r * ((q.1 : ℝ) + q.2))
      have h2 := (abs_le.1 hw).2
      have : (((q.2 : ℤ) - ⌊r * ((q.1 : ℝ) + q.2)⌋ : ℤ) : ℝ) < (W : ℝ) + 1 := by
        push_cast; linarith
      have h3 : ((q.2 : ℤ) - ⌊r * ((q.1 : ℝ) + q.2)⌋ : ℤ) < (W : ℤ) + 1 := by exact_mod_cast this
      exact h3.le
  · intro q _ q' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have h3 : ((q.1 : ℝ) + q.2) = ((q'.1 : ℝ) + q'.2) := by exact_mod_cast h1
    rw [h3] at h2
    have h4 : q.2 = q'.2 := by
      have : (q.2 : ℤ) = q'.2 := by linarith
      exact_mod_cast this
    ext
    · omega
    · exact h4

theorem no_bijection (f : ℕ → ℕ → ℕ)
    (hsurj : ∀ n : ℕ, ∃ x y : ℕ, f x y = n)
    (R : Finset ℝ) (c C : ℝ) (hc : 0 < c)
    (hb : ∀ x y : ℕ, c * ((x : ℝ) + y) ^ 2 - C ≤ f x y ∧
      ∃ r ∈ R, c * |(y : ℝ) - r * ((x : ℝ) + y)| ^ 3 - C ≤ f x y) : False := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max (1 / c) C) 1)
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have hMc : 1 / c ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hMC : C ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM1' : 1 ≤ M := by exact_mod_cast hM1
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 21 * M ^ 2 * R.card + M := ⟨_, rfl⟩
  have hTM : M ≤ T := by rw [hT]; exact Nat.le_add_left _ _
  have hT1 : 1 ≤ T := hM1'.trans hTM
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hMT : (M : ℝ) ≤ (T : ℝ) ^ 6 := by
    have h1 : (M : ℝ) ≤ T := by exact_mod_cast hTM
    exact h1.trans (le_self_pow₀ hTr (by norm_num))
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 2 * M * T ^ 3 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * M * T ^ 2 := ⟨_, rfl⟩
  have hT6 : (0 : ℝ) < (T : ℝ) ^ 6 := by positivity
  -- a bound `c * z ≤ f + C` with `f ≤ T ^ 6` gives `z ≤ 2 M T ^ 6`
  have hz : ∀ (z : ℝ) (v : ℕ), v ≤ T ^ 6 → c * z - C ≤ v → z ≤ 2 * M * (T : ℝ) ^ 6 := by
    intro z v hv hzv
    have hv' : (v : ℝ) ≤ (T : ℝ) ^ 6 := by exact_mod_cast hv
    have h1 : c * z ≤ 2 * (T : ℝ) ^ 6 := by linarith
    have h2 : z ≤ 1 / c * (2 * (T : ℝ) ^ 6) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
      linarith
    have h3 : 1 / c * (2 * (T : ℝ) ^ 6) ≤ M * (2 * (T : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_right hMc (by positivity)
    linarith
  have key : ∀ x y : ℕ, f x y ≤ T ^ 6 →
      x + y ≤ S ∧ ∃ r ∈ R, |(y : ℝ) - r * ((x : ℝ) + y)| ≤ W := by
    intro x y hf
    obtain ⟨b1, r, hr, b2⟩ := hb x y
    have z1 := hz _ _ hf b1
    have z2 := hz _ _ hf b2
    have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ hM1 (by norm_num)
    have hM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ hM1 (by norm_num)
    constructor
    · have h1 : ((x : ℝ) + y) ^ 2 ≤ (2 * M * (T : ℝ) ^ 3) ^ 2 := by
        have : (2 * M * (T : ℝ) ^ 3) ^ 2 = 4 * (M : ℝ) ^ 2 * (T : ℝ) ^ 6 := by ring
        rw [this]
        nlinarith
      have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
      rw [hS]
      exact_mod_cast h2
    · refine ⟨r, hr, ?_⟩
      have h1 : |(y : ℝ) - r * ((x : ℝ) + y)| ^ 3 ≤ (2 * M * (T : ℝ) ^ 2) ^ 3 := by
        have : (2 * M * (T : ℝ) ^ 2) ^ 3 = 8 * (M : ℝ) ^ 3 * (T : ℝ) ^ 6 := by ring
        rw [this]
        nlinarith
      have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
      rw [hW]
      push_cast
      exact h2
  choose gx gy hg using hsurj
  have ginj : Function.Injective (fun n => (gx n, gy n)) := by
    intro n n' h
    simp only [Prod.mk.injEq] at h
    rw [← hg n, ← hg n', h.1, h.2]
  have hsub : (range (T ^ 6 + 1)).image (fun n => (gx n, gy n))
      ⊆ R.biUnion (fun r => strip r S W) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hq
    have hfn : f (gx n) (gy n) ≤ T ^ 6 := by
      rw [hg n]
      have := mem_range.1 hn
      omega
    obtain ⟨hs, r, hr, hw⟩ := key _ _ hfn
    refine mem_biUnion.2 ⟨r, hr, ?_⟩
    simp only [strip, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega⟩, hs, hw⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ ginj, card_range] at h1
  have h2 := h1.trans card_biUnion_le
  have h3 : ∑ r ∈ R, (strip r S W).card ≤ R.card * ((S + 1) * (2 * W + 3)) := by
    calc ∑ r ∈ R, (strip r S W).card ≤ ∑ _r ∈ R, (S + 1) * (2 * W + 3) :=
          sum_le_sum fun r _ => card_strip_le r S W
      _ = R.card * ((S + 1) * (2 * W + 3)) := by simp
  have h4 : T ^ 6 + 1 ≤ R.card * ((S + 1) * (2 * W + 3)) := h2.trans h3
  have hT3 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1
  have hT2 : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ hT1
  have hS1 : S + 1 ≤ 3 * M * T ^ 3 := by
    have : 1 ≤ M * T ^ 3 := Nat.mul_pos hM1' hT3
    rw [hS]; nlinarith
  have hW1 : 2 * W + 3 ≤ 7 * M * T ^ 2 := by
    have : 1 ≤ M * T ^ 2 := Nat.mul_pos hM1' hT2
    rw [hW]; nlinarith
  have h5 : R.card * ((S + 1) * (2 * W + 3)) ≤ R.card * ((3 * M * T ^ 3) * (7 * M * T ^ 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hS1 hW1)
  have h6 : R.card * ((3 * M * T ^ 3) * (7 * M * T ^ 2)) = (21 * M ^ 2 * R.card) * T ^ 5 := by
    ring
  have h7 : (21 * M ^ 2 * R.card) * T ^ 5 ≤ T * T ^ 5 :=
    Nat.mul_le_mul_right _ (by rw [hT]; exact Nat.le_add_right _ _)
  have h8 : T * T ^ 5 = T ^ 6 := by ring
  omega

end FueterPolya.DegreeThree

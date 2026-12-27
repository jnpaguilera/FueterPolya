import FueterPolya.Analysis.DividedDiff

/-!
# Real-variable tools for the middle range of the gap-face count

Elementary estimates with real powers, a count of finite sets of reals in which any `h + 1`
points are spread out, a connectedness dichotomy, and the comparison of a divided difference of
data close to the bottom level of a derivative tower with the top level of the tower.
-/

noncomputable section

namespace FueterPolya

namespace GapMiddle

open Finset

/-- A negative power is eventually smaller than any positive bound. -/
theorem exists_rpow_small (C s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X ≥ X0, C * X ^ (-s) < ε := by
  have h1 : Filter.Tendsto (fun x : ℝ => C * x ^ (-s)) Filter.atTop (nhds (C * 0)) :=
    (tendsto_rpow_neg_atTop hs).const_mul C
  rw [mul_zero] at h1
  have h2 := h1.eventually (eventually_lt_nhds hε)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp h2
  exact ⟨max X0 1, le_max_right _ _, fun X hX => hX0 X (le_trans (le_max_left _ _) hX)⟩

/-- Monotonicity of real powers of a base `≥ 1` in the exponent. -/
theorem rpow_le_rpow_exp {X s t : ℝ} (hX : 1 ≤ X) (h : s ≤ t) : X ^ s ≤ X ^ t :=
  Real.rpow_le_rpow_of_exponent_le hX h

/-- A finite set of reals in `[L, R]` in which any `h + 1` points span more than `g` has at
most `h ((R - L) / g + 1)` elements. -/
theorem card_le_of_spread (S : Finset ℝ) (h : ℕ) (L R g : ℝ) (hg : 0 < g) (hLR : L ≤ R)
    (hS : ∀ x ∈ S, L ≤ x ∧ x ≤ R)
    (hsp : ∀ x : Fin (h + 1) → ℝ, StrictMono x → (∀ i, x i ∈ S) → g < x (Fin.last h) - x 0) :
    (S.card : ℝ) ≤ h * ((R - L) / g + 1) := by
  classical
  set φ : ℝ → ℕ := fun x => ⌊(x - L) / g⌋₊ with hφ
  have hfib : ∀ a ∈ S.image φ, (S.filter fun x => φ x = a).card ≤ h := by
    intro a _
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
    set x : Fin (h + 1) → ℝ := fun i => U.orderEmbOfFin hUc i with hx
    have hxm : StrictMono x := (U.orderEmbOfFin hUc).strictMono
    have hxU : ∀ i, x i ∈ S.filter fun x => φ x = a := fun i =>
      hU (Finset.orderEmbOfFin_mem U hUc i)
    have hxS : ∀ i, x i ∈ S := fun i => (Finset.mem_filter.mp (hxU i)).1
    have h1 := hsp x hxm hxS
    have ha0 : φ (x 0) = a := (Finset.mem_filter.mp (hxU 0)).2
    have ha1 : φ (x (Fin.last h)) = a := (Finset.mem_filter.mp (hxU (Fin.last h))).2
    have hn0 : 0 ≤ (x 0 - L) / g := div_nonneg (by linarith [(hS _ (hxS 0)).1]) hg.le
    have hn1 : 0 ≤ (x (Fin.last h) - L) / g :=
      div_nonneg (by linarith [(hS _ (hxS (Fin.last h))).1]) hg.le
    have e0 := Nat.floor_le hn0
    have e1 := Nat.lt_floor_add_one ((x (Fin.last h) - L) / g)
    simp only [hφ] at ha0 ha1
    rw [ha0] at e0
    rw [ha1] at e1
    have h2 : (x (Fin.last h) - L) / g - (x 0 - L) / g < 1 := by linarith
    rw [← sub_div, div_lt_one hg] at h2
    linarith
  have h1 := Finset.card_le_mul_card_image S h hfib
  have himg : S.image φ ⊆ Finset.range (⌊(R - L) / g⌋₊ + 1) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := (hS x hx).2
    gcongr
  have h2 := Finset.card_le_card himg
  rw [Finset.card_range] at h2
  have h3 : S.card ≤ h * (⌊(R - L) / g⌋₊ + 1) := h1.trans (Nat.mul_le_mul_left h h2)
  have h4 : ((⌊(R - L) / g⌋₊ : ℕ) : ℝ) ≤ (R - L) / g :=
    Nat.floor_le (div_nonneg (by linarith) hg.le)
  calc (S.card : ℝ) ≤ ((h * (⌊(R - L) / g⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    _ = h * (((⌊(R - L) / g⌋₊ : ℕ) : ℝ) + 1) := by push_cast; ring
    _ ≤ h * ((R - L) / g + 1) := by gcongr

/-- A continuous function on a half-line which never takes values in `(ρ', ρ]` stays on one
side. -/
theorem dichotomy (g : ℝ → ℝ) (u1 ρ ρ' : ℝ) (hρ : ρ' < ρ) (hc : ContinuousOn g (Set.Ici u1))
    (H : ∀ u ≥ u1, g u ≤ ρ → g u ≤ ρ') :
    (∀ u ≥ u1, g u ≤ ρ') ∨ (∀ u ≥ u1, ρ < g u) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a, ha, hga⟩ := h1
  obtain ⟨b, hb, hgb⟩ := h2
  have hgb' := H b hb hgb
  have hga' : ρ < g a := by
    by_contra h
    exact absurd (H a ha (not_lt.mp h)) (not_le.mpr hga)
  have hpre : IsPreconnected (g '' Set.Ici u1) := isPreconnected_Ici.image g hc
  have hmem : ρ ∈ g '' Set.Ici u1 :=
    hpre.Icc_subset (Set.mem_image_of_mem g hb) (Set.mem_image_of_mem g ha)
      ⟨by linarith, hga'.le⟩
  obtain ⟨u, hu, hgu⟩ := hmem
  have := H u hu hgu.le
  linarith

/-- The divided difference of data close to the bottom level of a derivative tower, at
separated nodes, is close to a value of the top level divided by a factorial. -/
theorem dividedDiff_near_tower (Ξ : ℕ → ℝ → ℝ) (h : ℕ) (t1 : ℝ)
    (hd : ∀ i < h, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (D : ℕ) (hD : 0 < D) (x y : Fin (h + 1) → ℝ) (hx : StrictMono x) (hx0 : t1 < x 0)
    (hxi : ∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) (ε : ℝ)
    (hy : ∀ i, |y i - Ξ 0 (x i)| ≤ ε) :
    ∃ τ ∈ Set.Icc (x 0) (x (Fin.last h)),
      |dividedDiff x y - Ξ h τ / (h.factorial : ℝ)| ≤ ((h : ℝ) + 1) * ε * (D : ℝ) ^ h := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hmem : ∀ i, x i ∈ Set.Icc (x 0) (x (Fin.last h)) := fun i =>
    ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩
  obtain ⟨τ, hτ, hτe⟩ := exists_eq_factorial_mul_dividedDiff Ξ (x 0) (x (Fin.last h)) x
    hx hmem (fun i hi t ht => hd i hi t (lt_of_lt_of_le hx0 ht.1))
  refine ⟨τ, hτ, ?_⟩
  have hfac : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos h).ne'
  have e : Ξ h τ / (h.factorial : ℝ) = dividedDiff x (fun i => Ξ 0 (x i)) := by
    rw [hτe, mul_div_cancel_left₀ _ hfac]
  rw [e]
  refine abs_dividedDiff_sub_le x y _ (D : ℝ) ε hD0 hy fun i j hij => ?_
  obtain ⟨a, ha⟩ := hxi i
  obtain ⟨b, hb⟩ := hxi j
  have hne : a ≠ b := by
    rintro rfl
    have : (D : ℝ) * x i = (D : ℝ) * x j := by rw [ha, hb]
    exact hij (hx.injective (mul_left_cancel₀ hD0.ne' this))
  have h1 : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have h2 : ((a - b : ℤ) : ℝ) = (D : ℝ) * (x i - x j) := by
    push_cast
    rw [← ha, ← hb]
    ring
  rw [h2, abs_mul, abs_of_pos hD0] at h1
  rw [div_le_iff₀ hD0]
  linarith

end GapMiddle

end FueterPolya

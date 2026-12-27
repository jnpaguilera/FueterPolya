import Mathlib

/-!
# Real-variable estimates for cubic polynomials on a cone

Writing a point of the quadrant as `(s (1 - τ), s τ)` with `s ≥ 0` and `τ ∈ [0, 1]`, a cubic
polynomial becomes `s³ g₃(τ) + s² g₂(τ) + s g₁(τ) + e`.  This file contains the local lower
bounds near a direction `τ₀` and the compactness argument gluing them.
-/

namespace FueterPolya.DegreeThree

open Set Polynomial

/-- Lower bound near a direction where the leading form is positive. -/
theorem local_pos (g3 g2 g1 : ℝ → ℝ) (e τ₀ G : ℝ) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousAt g3 τ₀) (hpos : 0 < g3 τ₀)
    (hG2 : ∀ τ ∈ Icc (0 : ℝ) 1, |g2 τ| ≤ G) (hG1 : ∀ τ ∈ Icc (0 : ℝ) 1, |g1 τ| ≤ G) :
    ∃ δ > 0, ∃ c > 0, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ →
      c * s ^ 2 - C ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e ∧
      c * s ^ 3 * |τ - τ₀| ^ 3 - C ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hG2 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = g3 τ₀ / 2 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hev : ∀ᶠ τ in nhds τ₀, κ < g3 τ := hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = 4 * G / κ + 1 := ⟨_, rfl⟩
  have hs₀1 : 1 ≤ s₀ := by rw [hs₀]; have : 0 ≤ 4 * G / κ := by positivity
                           linarith
  have hκs₀ : κ * s₀ = 4 * G + κ := by rw [hs₀]; field_simp
  refine ⟨δ, hδ, κ / 2, by positivity, 2 * G * s₀ ^ 2 + |e| + κ / 2, fun s hs τ hτ hd => ?_⟩
  have h3 : κ < g3 τ := hball (by rwa [Real.dist_eq])
  have h2 := abs_le.1 (hG2 τ hτ)
  have h1 := abs_le.1 (hG1 τ hτ)
  have he := neg_abs_le e
  have hs2 : 0 ≤ s ^ 2 := by positivity
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hmain : κ / 2 * s ^ 3 - 2 * G * s₀ ^ 2 ≤ κ * s ^ 3 - G * s ^ 2 - G * s := by
    rcases le_or_gt s₀ s with hs0 | hs0
    · have hs1 : 1 ≤ s := hs₀1.trans hs0
      have e1 : 4 * G ≤ κ * s := by nlinarith
      have e2 : 4 * G * s ^ 2 ≤ κ * s * s ^ 2 := mul_le_mul_of_nonneg_right e1 hs2
      have e3 : G * s ≤ G * s ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hG
      have e4 : 0 ≤ G * s₀ ^ 2 := by positivity
      nlinarith
    · have e1 : G * s ^ 2 ≤ G * s₀ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hG
        nlinarith
      have e2 : G * s ≤ G * s₀ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hG
        nlinarith
      have e3 : 0 ≤ κ * s ^ 3 := by positivity
      nlinarith
  have hF : κ * s ^ 3 - G * s ^ 2 - G * s - |e|
      ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e := by
    have e1 : s ^ 3 * κ ≤ s ^ 3 * g3 τ := mul_le_mul_of_nonneg_left h3.le hs3
    have e2 : s ^ 2 * (-G) ≤ s ^ 2 * g2 τ := mul_le_mul_of_nonneg_left h2.1 hs2
    have e3 : s * (-G) ≤ s * g1 τ := mul_le_mul_of_nonneg_left h1.1 hs
    linarith
  have habs : |τ - τ₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]
  have hcube : |τ - τ₀| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  constructor
  · have : s ^ 2 - 1 ≤ s ^ 3 := by
      rcases le_or_gt 1 s with h | h
      · nlinarith
      · nlinarith
    nlinarith
  · have : κ / 2 * s ^ 3 * |τ - τ₀| ^ 3 ≤ κ / 2 * s ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    linarith

/-- Lower bound near a zero direction of the leading form at which the quadratic part is
positive. -/
theorem local_zero (g3 g2 g1 : ℝ → ℝ) (e τ₀ G κ δ₁ : ℝ) (hκ : 0 < κ) (hδ₁ : 0 < δ₁)
    (h3 : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ₁ → κ * |τ - τ₀| ^ 3 ≤ g3 τ)
    (hc : ContinuousAt g2 τ₀) (hpos : 0 < g2 τ₀)
    (hG1 : ∀ τ ∈ Icc (0 : ℝ) 1, |g1 τ| ≤ G) :
    ∃ δ > 0, ∃ c > 0, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ →
      c * s ^ 2 - C ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e ∧
      c * s ^ 3 * |τ - τ₀| ^ 3 - C ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hG1 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = g2 τ₀ / 2 := ⟨_, rfl⟩
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hev : ∀ᶠ τ in nhds τ₀, γ < g2 τ := hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min κ (γ / 2), lt_min hκ (by positivity),
    G ^ 2 / (2 * γ) + |e|, fun s hs τ hτ hd => ?_⟩
  have h3' := h3 τ hτ (hd.trans_le (min_le_left _ _))
  have h2 : γ < g2 τ := hball (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _))
  have h1 := abs_le.1 (hG1 τ hτ)
  have he := neg_abs_le e
  have hs2 : 0 ≤ s ^ 2 := by positivity
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hw : 0 ≤ |τ - τ₀| ^ 3 := by positivity
  have hF : κ * s ^ 3 * |τ - τ₀| ^ 3 + γ * s ^ 2 - G * s - |e|
      ≤ s ^ 3 * g3 τ + s ^ 2 * g2 τ + s * g1 τ + e := by
    have e1 : s ^ 3 * (κ * |τ - τ₀| ^ 3) ≤ s ^ 3 * g3 τ := mul_le_mul_of_nonneg_left h3' hs3
    have e2 : s ^ 2 * γ ≤ s ^ 2 * g2 τ := mul_le_mul_of_nonneg_left h2.le hs2
    have e3 : s * (-G) ≤ s * g1 τ := mul_le_mul_of_nonneg_left h1.1 hs
    linarith
  have hsq : G * s ≤ γ / 2 * s ^ 2 + G ^ 2 / (2 * γ) := by
    have : γ / 2 * s ^ 2 + G ^ 2 / (2 * γ) - G * s = (γ * s - G) ^ 2 / (2 * γ) := by
      field_simp; ring
    have h0 : 0 ≤ (γ * s - G) ^ 2 / (2 * γ) := by positivity
    linarith
  have hsw : 0 ≤ s ^ 3 * |τ - τ₀| ^ 3 := by positivity
  have c1 : min κ (γ / 2) * s ^ 2 ≤ γ / 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hs2
  have c2 : min κ (γ / 2) * s ^ 3 * |τ - τ₀| ^ 3 ≤ κ * s ^ 3 * |τ - τ₀| ^ 3 := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hsw
  have c3 : 0 ≤ κ * s ^ 3 * |τ - τ₀| ^ 3 := by positivity
  have c4 : 0 ≤ γ / 2 * s ^ 2 := by positivity
  constructor <;> linarith

/-- A nonzero polynomial of degree at most three that is nonnegative on `[0, 1]` is bounded
below by a multiple of `|τ - τ₀|³` near any point `τ₀` of `[0, 1]`. -/
theorem factor_bound (p : ℝ[X]) (hp : p ≠ 0) (hdeg : p.natDegree ≤ 3) (τ₀ : ℝ)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval τ) :
    ∃ κ > 0, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ → κ * |τ - τ₀| ^ 3 ≤ p.eval τ := by
  obtain ⟨k, hk, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp τ₀
  set m := rootMultiplicity τ₀ p with hm
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hp (by rw [hk, mul_zero])
  have hm3 : m ≤ 3 := by
    have h1 : p.natDegree = m + k.natDegree := by
      conv_lhs => rw [hk]
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero τ₀)) hk0, natDegree_pow,
        natDegree_X_sub_C, mul_one]
    omega
  have hkτ : k.eval τ₀ ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have hev : ∀ᶠ τ in nhds τ₀, |k.eval τ₀| / 2 < |k.eval τ| :=
    (k.continuous.abs.continuousAt (x := τ₀)).eventually
      (lt_mem_nhds (by have := abs_pos.2 hkτ; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨|k.eval τ₀| / 2, by have := abs_pos.2 hkτ; positivity, δ, hδ, fun τ hτ hd => ?_⟩
  have h2 : |k.eval τ₀| / 2 < |k.eval τ| := hball (by rwa [Real.dist_eq])
  have habs : |τ - τ₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]
  have hpow : |τ - τ₀| ^ 3 ≤ |τ - τ₀| ^ m := pow_le_pow_of_le_one (abs_nonneg _) habs hm3
  have hval : p.eval τ = |τ - τ₀| ^ m * |k.eval τ| := by
    rw [← abs_of_nonneg (hnn τ hτ)]
    conv_lhs => rw [hk]
    simp [abs_mul, abs_pow]
  rw [hval, mul_comm]
  exact mul_le_mul hpow h2.le (by positivity) (by positivity)

/-- The uniform lower bound on a set of directions. -/
def Good (F : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ (R : Finset ℝ) (c C : ℝ), 0 < c ∧ ∀ s : ℝ, 0 ≤ s → ∀ τ ∈ S,
    c * s ^ 2 - C ≤ F s τ ∧ ∃ r ∈ R, c * s ^ 3 * |τ - r| ^ 3 - C ≤ F s τ

open Classical in
/-- Local lower bounds at every direction glue to a uniform bound, by compactness. -/
theorem good_Icc (F : ℝ → ℝ → ℝ)
    (h : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∃ c > 0, ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ →
        c * s ^ 2 - C ≤ F s τ ∧ c * s ^ 3 * |τ - τ₀| ^ 3 - C ≤ F s τ) :
    Good F (Icc 0 1) := by
  refine isCompact_Icc.induction_on (p := Good F) ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, 0, one_pos, fun s _ τ hτ => absurd hτ (notMem_empty τ)⟩
  · rintro S T hST ⟨R, c, C, hc, hb⟩
    exact ⟨R, c, C, hc, fun s hs τ hτ => hb s hs τ (hST hτ)⟩
  · rintro S T ⟨R, c, C, hc, hb⟩ ⟨R', c', C', hc', hb'⟩
    refine ⟨R ∪ R', min c c', max C C', lt_min hc hc', fun s hs τ hτ => ?_⟩
    have hs2 : 0 ≤ s ^ 2 := by positivity
    have m1 : min c c' * s ^ 2 ≤ c * s ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hs2
    have m2 : min c c' * s ^ 2 ≤ c' * s ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hs2
    have n1 : ∀ r : ℝ, min c c' * s ^ 3 * |τ - r| ^ 3 ≤ c * s ^ 3 * |τ - r| ^ 3 := fun r => by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have n2 : ∀ r : ℝ, min c c' * s ^ 3 * |τ - r| ^ 3 ≤ c' * s ^ 3 * |τ - r| ^ 3 := fun r => by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have k1 := le_max_left C C'
    have k2 := le_max_right C C'
    rcases hτ with hτ | hτ
    · obtain ⟨b1, r, hr, b2⟩ := hb s hs τ hτ
      exact ⟨by linarith, r, Finset.mem_union_left _ hr, by linarith [n1 r]⟩
    · obtain ⟨b1, r, hr, b2⟩ := hb' s hs τ hτ
      exact ⟨by linarith, r, Finset.mem_union_right _ hr, by linarith [n2 r]⟩
  · intro τ₀ hτ₀
    obtain ⟨δ, hδ, c, hc, C, hb⟩ := h τ₀ hτ₀
    refine ⟨Icc 0 1 ∩ Metric.ball τ₀ δ, ?_, {τ₀}, c, C, hc, fun s hs τ hτ => ?_⟩
    · exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ))
    · have hd : |τ - τ₀| < δ := by
        have := hτ.2
        rwa [Metric.mem_ball, Real.dist_eq] at this
      obtain ⟨b1, b2⟩ := hb s hs τ hτ.1 hd
      exact ⟨b1, τ₀, Finset.mem_singleton_self _, b2⟩

/-- A common real zero of a nonzero rational cubic and its derivative is rational. -/
theorem rational_of_double_root (A B C D : ℚ) (hne : ¬(A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0)) (τ : ℝ)
    (h0 : (A : ℝ) + B * τ + C * τ ^ 2 + D * τ ^ 3 = 0)
    (h1 : (B : ℝ) + 2 * C * τ + 3 * D * τ ^ 2 = 0) : ∃ r : ℚ, τ = r := by
  by_cases hD : D = 0
  · subst hD
    by_cases hC : C = 0
    · subst hC
      exfalso
      apply hne
      have hB : (B : ℝ) = 0 := by simpa using h1
      have hA : (A : ℝ) = 0 := by simpa [hB] using h0
      exact ⟨by exact_mod_cast hA, by exact_mod_cast hB, rfl, rfl⟩
    · refine ⟨-B / (2 * C), ?_⟩
      have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC
      push_cast
      field_simp
      simp only [Rat.cast_zero, mul_zero, zero_mul, add_zero] at h1
      linarith
  · have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    by_cases hE : 2 * C ^ 2 - 6 * B * D = 0
    · refine ⟨-C / (3 * D), ?_⟩
      have hE' : (2 : ℝ) * C ^ 2 - 6 * B * D = 0 := by exact_mod_cast hE
      have hsq : ((C : ℝ) + 3 * D * τ) ^ 2 = 0 := by
        linear_combination 3 * (D : ℝ) * h1 + (1 / 2) * hE'
      have hlin : (C : ℝ) + 3 * D * τ = 0 := by simpa using hsq
      push_cast
      field_simp
      linarith
    · refine ⟨(9 * A * D - B * C) / (2 * C ^ 2 - 6 * B * D), ?_⟩
      have hE' : (2 : ℝ) * C ^ 2 - 6 * B * D ≠ 0 := by exact_mod_cast hE
      push_cast
      rw [eq_div_iff hE']
      linear_combination ((C : ℝ) + 3 * D * τ) * h1 - 9 * D * h0

/-- At an interior zero of a cubic that is nonnegative on `[0, 1]`, the derivative vanishes. -/
theorem deriv_zero_of_min (A B C D τ₀ : ℝ) (h0 : 0 < τ₀) (h1 : τ₀ < 1)
    (hz : A + B * τ₀ + C * τ₀ ^ 2 + D * τ₀ ^ 3 = 0)
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ A + B * τ + C * τ ^ 2 + D * τ ^ 3) :
    B + 2 * C * τ₀ + 3 * D * τ₀ ^ 2 = 0 := by
  set p : ℝ[X] := Polynomial.C A + Polynomial.C B * X + Polynomial.C C * X ^ 2
    + Polynomial.C D * X ^ 3 with hp
  have hd := p.hasDerivAt τ₀
  have hmin : IsLocalMin (fun x => eval x p) τ₀ := by
    refine Filter.eventually_of_mem (Icc_mem_nhds h0 h1) fun τ hτ => ?_
    have := hnn τ hτ
    simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linarith
  have := hmin.hasDerivAt_eq_zero hd
  simp only [hp, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
    eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add, mul_one] at this
  simp at this
  linarith

end FueterPolya.DegreeThree

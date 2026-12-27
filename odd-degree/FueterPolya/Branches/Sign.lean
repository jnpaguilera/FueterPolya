import FueterPolya.Branches.Clear

/-!
# Eventual sign of a polynomial expression along a continuous algebraic branch
-/

namespace FueterPolya

open Polynomial

noncomputable section

theorem eval_eval_eq_eval_eval_C (a : Polynomial (Polynomial ℝ)) (q : Polynomial ℝ) (t : ℝ) :
    (a.eval q).eval t = (a.eval (C (q.eval t))).eval t := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eval_monomial]

theorem evalEval_comp (a S : Polynomial (Polynomial ℝ)) (t x : ℝ) :
    (a.comp S).evalEval t x = a.evalEval t (S.evalEval t x) := by
  rw [evalEval, eval_comp, eval_eval_eq_eval_eval_C]

theorem evalEval_zero_right (a : Polynomial (Polynomial ℝ)) (t : ℝ) :
    a.evalEval t 0 = (a.coeff 0).eval t := by
  rw [evalEval, C_0, coeff_zero_eq_eval_zero]

/-- Along the zero set of a nonzero `B`, the values of `S` satisfy a nontrivial polynomial
relation with coefficients in `ℝ[t]`. -/
theorem exists_relation {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0)
    (S : Polynomial (Polynomial ℝ)) :
    ∃ a : Polynomial (Polynomial ℝ), a ≠ 0 ∧
      ∀ t x : ℝ, B.evalEval t x = 0 → a.evalEval t (S.evalEval t x) = 0 := by
  have hBK : toRatFunc B ≠ 0 := fun h => hB (toRatFunc_injective (by rw [h, map_zero]))
  have : Module.Finite (RatFunc ℝ) (AdjoinRoot (toRatFunc B)) :=
    (AdjoinRoot.powerBasis hBK).finite
  obtain ⟨m, hm, hm0⟩ :=
    Algebra.IsIntegral.isIntegral (R := RatFunc ℝ) (AdjoinRoot.mk (toRatFunc B) (toRatFunc S))
  have hdvd : toRatFunc B ∣ m.comp (toRatFunc S) := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    have : (AdjoinRoot.mk (toRatFunc B)).comp C = algebraMap (RatFunc ℝ) _ := by
      ext x; simp
    rw [this]; exact hm0
  obtain ⟨Q, hQ⟩ := hdvd
  obtain ⟨ca, hca, a0, ha0⟩ := exists_clear_denominators m
  obtain ⟨cq, hcq, Q', hQ'⟩ := exists_clear_denominators Q
  have key : (C cq * a0).comp S = C ca * B * Q' := by
    apply toRatFunc_injective
    rw [toRatFunc_comp, map_mul, map_mul, map_mul, ha0, hQ', toRatFunc_C, toRatFunc_C,
      mul_comp, mul_comp, C_comp, C_comp, hQ]
    ring
  refine ⟨C cq * a0, ?_, fun t x h => ?_⟩
  · intro h
    have h2 : toRatFunc (C cq * a0) = 0 := by rw [h, map_zero]
    rw [map_mul, ha0, toRatFunc_C] at h2
    exact mul_ne_zero (C_ne_zero.mpr (algebraMap_ratFunc_ne_zero hcq))
      (mul_ne_zero (C_ne_zero.mpr (algebraMap_ratFunc_ne_zero hca)) hm.ne_zero) h2
  · rw [← evalEval_comp, key, evalEval_mul, evalEval_mul, h]
    ring

/-- A continuous function without zeros on a closed half-line has constant sign. -/
theorem sign_const_of_ne_zero {φ : ℝ → ℝ} {t2 : ℝ} (hc : ContinuousOn φ (Set.Ici t2))
    (hne : ∀ t ≥ t2, φ t ≠ 0) : (∀ t ≥ t2, 0 < φ t) ∨ (∀ t ≥ t2, φ t < 0) := by
  rcases lt_or_gt_of_ne (hne t2 le_rfl) with h | h
  · right
    intro t ht
    by_contra hcon
    have hpos : 0 < φ t := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hne t ht))
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc ht
      (hc.mono fun x hx => hx.1) ⟨h.le, hpos.le⟩
    exact hne c hc1.1 hc2
  · left
    intro t ht
    by_contra hcon
    have hneg : φ t < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne t ht)
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' ht
      (hc.mono fun x hx => hx.1) ⟨hneg.le, h.le⟩
    exact hne c hc1.1 hc2

/-- **Eventual sign.**  Along a continuous branch of the zero set of a nonzero polynomial,
every polynomial expression is eventually identically zero, positive, or negative. -/
theorem eventually_sign {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) {ξ : ℝ → ℝ} {t1 : ℝ}
    (hξ : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B.evalEval t (ξ t) = 0)
    (S : Polynomial (Polynomial ℝ)) :
    ∃ t2 ≥ t1, (∀ t ≥ t2, S.evalEval t (ξ t) = 0) ∨ (∀ t ≥ t2, 0 < S.evalEval t (ξ t)) ∨
      (∀ t ≥ t2, S.evalEval t (ξ t) < 0) := by
  obtain ⟨a, ha, hrel⟩ := exists_relation hB S
  obtain ⟨a', ha', hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha 0
  set n := a.rootMultiplicity 0
  rw [C_0, sub_zero] at ha' hnd
  have hc0 : a'.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.mpr h)
  obtain ⟨t0, ht0⟩ := exists_forall_ge_eval_ne_zero hc0
  set t2 := max t1 t0
  have hsub : Set.Ici t2 ⊆ Set.Ici t1 := Set.Ici_subset_Ici.mpr (le_max_left _ _)
  set φ : ℝ → ℝ := fun t => S.evalEval t (ξ t) with hφ
  have hφc : ContinuousOn φ (Set.Ici t2) := (continuousOn_evalEval_comp S hξ).mono hsub
  have hψc : ContinuousOn (fun t => a'.evalEval t (φ t)) (Set.Ici t2) :=
    continuousOn_evalEval_comp a' hφc
  have hprod : ∀ t ≥ t2, φ t = 0 ∨ a'.evalEval t (φ t) = 0 := by
    intro t ht
    have h := hrel t (ξ t) (h0 t (hsub ht))
    rw [ha', evalEval_mul, evalEval_pow, evalEval_X] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (eq_zero_of_pow_eq_zero h)
    · exact Or.inr h
  have hdisj : ∀ t ≥ t2, φ t = 0 → a'.evalEval t (φ t) ≠ 0 := by
    intro t ht h
    rw [h, evalEval_zero_right]
    exact ht0 t (le_trans (le_max_right _ _) ht)
  have hZ : IsClosed (Set.Ici t2 ∩ φ ⁻¹' {0}) :=
    hφc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hW : IsClosed (Set.Ici t2 ∩ (fun t => a'.evalEval t (φ t)) ⁻¹' {0}) :=
    hψc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hconn := isPreconnected_closed_iff.mp (isPreconnected_Ici (a := t2)) _ _ hZ hW
    (fun t ht => (hprod t ht).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩))
  refine ⟨t2, le_max_left _ _, ?_⟩
  by_cases hex : ∃ t ≥ t2, φ t = 0
  · left
    intro t ht
    by_contra hne
    obtain ⟨s, hs, hs0⟩ := hex
    have hW' : a'.evalEval t (φ t) = 0 := (hprod t ht).resolve_left hne
    obtain ⟨u, hu, ⟨-, hu1⟩, ⟨-, hu2⟩⟩ := hconn ⟨s, hs, hs, hs0⟩ ⟨t, ht, ht, hW'⟩
    exact hdisj u hu hu1 hu2
  · right
    push Not at hex
    exact sign_const_of_ne_zero hφc hex

/-- The substitution `t = τ ^ p` in the parameter of a bivariate polynomial. -/
def substPow (p : ℕ) (B : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  B.map (expand ℝ p : Polynomial ℝ →+* Polynomial ℝ)

theorem evalEval_substPow (p : ℕ) (B : Polynomial (Polynomial ℝ)) (τ x : ℝ) :
    (substPow p B).evalEval τ x = B.evalEval (τ ^ p) x := by
  rw [evalEval_eq_eval_specialize, evalEval_eq_eval_specialize, specialize, specialize,
    substPow, map_map]
  congr 2
  exact RingHom.ext fun q => by simp [expand_eval]

theorem substPow_ne_zero {p : ℕ} (hp : 1 ≤ p) {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    substPow p B ≠ 0 := by
  intro h
  apply hB
  have hinj : Function.Injective (expand ℝ p : Polynomial ℝ →+* Polynomial ℝ) :=
    expand_injective hp
  exact map_injective _ hinj (by rw [Polynomial.map_zero]; exact h)

/-- **Eventual sign after the substitution `t = τ ^ p`.**  Here `S` is a polynomial in the
new parameter `τ` and in `x`. -/
theorem eventually_sign_pow {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) {ξ : ℝ → ℝ} {t1 : ℝ}
    (hξ : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B.evalEval t (ξ t) = 0)
    {p : ℕ} (hp : 1 ≤ p) (S : Polynomial (Polynomial ℝ)) :
    ∃ τ2 ≥ max 1 t1, (∀ τ ≥ τ2, S.evalEval τ (ξ (τ ^ p)) = 0) ∨
      (∀ τ ≥ τ2, 0 < S.evalEval τ (ξ (τ ^ p))) ∨ (∀ τ ≥ τ2, S.evalEval τ (ξ (τ ^ p)) < 0) := by
  have hmaps : ∀ τ : ℝ, τ ≥ max 1 t1 → t1 ≤ τ ^ p := by
    intro τ hτ
    have h1 : (1 : ℝ) ≤ τ := le_trans (le_max_left _ _) hτ
    exact le_trans (le_trans (le_max_right _ _) hτ) (le_self_pow₀ h1 (by omega))
  have hc : ContinuousOn (fun τ : ℝ => ξ (τ ^ p)) (Set.Ici (max 1 t1)) :=
    hξ.comp (continuous_pow p).continuousOn fun τ hτ => hmaps τ hτ
  exact eventually_sign (substPow_ne_zero hp hB) hc
    (fun τ hτ => by rw [evalEval_substPow]; exact h0 _ (hmaps τ hτ)) S

end

end FueterPolya

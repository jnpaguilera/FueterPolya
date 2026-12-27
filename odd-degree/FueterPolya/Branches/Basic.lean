import Mathlib

/-!
# Bivariate real polynomials along a parameter

Convention used throughout the `Branches` modules: a bivariate polynomial is
`B : Polynomial (Polynomial ℝ)`; the inner variable is the parameter `t` and the outer
variable is the unknown `x`.  The value at `(t, x)` is `B.evalEval t x`.  The partial
derivative in `x` is `Polynomial.derivative B` and the partial derivative in `t` is
`B.map Polynomial.derivative`.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- Specialization of the parameter: the univariate polynomial `x ↦ Q(t, x)`. -/
def specialize (t : ℝ) (Q : Polynomial (Polynomial ℝ)) : Polynomial ℝ :=
  Q.map (evalRingHom t)

theorem evalEval_eq_eval_specialize (t x : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    Q.evalEval t x = (specialize t Q).eval x := by
  rw [specialize, eval_map, eval₂_evalRingHom]

theorem specialize_derivative (t : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    specialize t (derivative Q) = derivative (specialize t Q) := by
  rw [specialize, specialize, derivative_map]

theorem natDegree_specialize_le (t : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    (specialize t Q).natDegree ≤ Q.natDegree :=
  natDegree_map_le

theorem coeff_specialize (t : ℝ) (Q : Polynomial (Polynomial ℝ)) (i : ℕ) :
    (specialize t Q).coeff i = (Q.coeff i).eval t := by
  rw [specialize, coeff_map, coe_evalRingHom]

theorem specialize_ne_zero {t : ℝ} {Q : Polynomial (Polynomial ℝ)}
    (h : Q.leadingCoeff.eval t ≠ 0) : specialize t Q ≠ 0 := by
  intro h0
  apply h
  have := coeff_specialize t Q Q.natDegree
  rw [h0, coeff_zero] at this
  exact this.symm

theorem evalEval_eq_sum_range {Q : Polynomial (Polynomial ℝ)} {N : ℕ} (hN : Q.natDegree < N)
    (t x : ℝ) : Q.evalEval t x = ∑ i ∈ Finset.range N, (Q.coeff i).eval t * x ^ i := by
  rw [evalEval_eq_eval_specialize,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_specialize_le t Q) hN)]
  simp only [coeff_specialize]

theorem continuous_evalEval (Q : Polynomial (Polynomial ℝ)) :
    Continuous fun p : ℝ × ℝ => Q.evalEval p.1 p.2 := by
  simp only [evalEval_eq_sum_range (Nat.lt_succ_self Q.natDegree)]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((Q.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

theorem hasDerivAt_evalEval_snd (Q : Polynomial (Polynomial ℝ)) (t x : ℝ) :
    HasDerivAt (fun y => Q.evalEval t y) ((derivative Q).evalEval t x) x := by
  simp only [evalEval_eq_eval_specialize, specialize_derivative]
  exact (specialize t Q).hasDerivAt x

/-- If `ξ` is continuous within a set at a point, so is `t ↦ Q(t, ξ t)`. -/
theorem continuousWithinAt_evalEval_comp (Q : Polynomial (Polynomial ℝ)) {ξ : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} (h : ContinuousWithinAt ξ s t) :
    ContinuousWithinAt (fun t => Q.evalEval t (ξ t)) s t :=
  ContinuousAt.comp_continuousWithinAt (f := fun t => (t, ξ t))
    ((continuous_evalEval Q).continuousAt (x := (t, ξ t))) (continuousWithinAt_id.prodMk h)

theorem continuousOn_evalEval_comp (Q : Polynomial (Polynomial ℝ)) {ξ : ℝ → ℝ}
    {s : Set ℝ} (h : ContinuousOn ξ s) :
    ContinuousOn (fun t => Q.evalEval t (ξ t)) s :=
  fun t ht => continuousWithinAt_evalEval_comp Q (h t ht)

theorem continuousAt_evalEval_comp (Q : Polynomial (Polynomial ℝ)) {ξ : ℝ → ℝ}
    {t : ℝ} (h : ContinuousAt ξ t) :
    ContinuousAt (fun t => Q.evalEval t (ξ t)) t :=
  ContinuousAt.comp (f := fun t => (t, ξ t))
    ((continuous_evalEval Q).continuousAt (x := (t, ξ t))) (continuousAt_id.prodMk h)

/-- Beyond some point a nonzero real polynomial has no zeros. -/
theorem exists_forall_ge_eval_ne_zero {d : Polynomial ℝ} (hd : d ≠ 0) :
    ∃ t0 : ℝ, ∀ t ≥ t0, d.eval t ≠ 0 := by
  classical
  by_cases hne : d.roots.toFinset.Nonempty
  · refine ⟨d.roots.toFinset.max' hne + 1, fun t ht h0 => ?_⟩
    have hmem : t ∈ d.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hd]; exact h0
    have := Finset.le_max' _ _ hmem
    linarith
  · refine ⟨0, fun t _ h0 => hne ⟨t, ?_⟩⟩
    rw [Multiset.mem_toFinset, mem_roots hd]; exact h0

end

end FueterPolya

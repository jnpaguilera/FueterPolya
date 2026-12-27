import FueterPolya.Branches.Basic

/-!
# Derivatives of algebraic branches

A continuous branch `ξ` of the zero set of `B0` along which `∂_x B0` does not vanish is
differentiable, and quotients `S(t, ξ t) / (∂_x B0)(t, ξ t) ^ k` are closed under
differentiation.

The partial derivative in the parameter is `derivT`; (`Polynomial.map` only accepts ring
homomorphisms, so the coefficientwise derivative is defined separately).
-/

namespace FueterPolya

open Polynomial Filter Topology

noncomputable section

/-- Partial derivative with respect to the parameter `t` (coefficientwise derivative). -/
def derivT (F : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  F.sum fun i c => monomial i (derivative c)

theorem derivT_add (F G : Polynomial (Polynomial ℝ)) : derivT (F + G) = derivT F + derivT G := by
  rw [derivT, derivT, derivT, sum_add_index] <;> simp

theorem derivT_monomial (n : ℕ) (c : Polynomial ℝ) :
    derivT (monomial n c) = monomial n (derivative c) := by
  rw [derivT, sum_monomial_index]; simp

theorem coeff_derivT (F : Polynomial (Polynomial ℝ)) (j : ℕ) :
    (derivT F).coeff j = derivative (F.coeff j) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [derivT_add, hp, hq]
  | monomial n c =>
    rw [derivT_monomial]
    by_cases h : n = j
    · subst h; simp
    · simp [coeff_monomial, h]

theorem natDegree_derivT_le (F : Polynomial (Polynomial ℝ)) :
    (derivT F).natDegree ≤ F.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_derivT, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

theorem evalEval_monomial (n : ℕ) (c : Polynomial ℝ) (t x : ℝ) :
    (monomial n c : Polynomial (Polynomial ℝ)).evalEval t x = c.eval t * x ^ n := by
  simp [evalEval, eval_monomial]

/-- Chain rule along a differentiable curve `t ↦ (t, ξ t)`. -/
theorem hasDerivAt_evalEval_comp (S : Polynomial (Polynomial ℝ)) {ξ : ℝ → ℝ} {ξ' t0 : ℝ}
    (h : HasDerivAt ξ ξ' t0) :
    HasDerivAt (fun t => S.evalEval t (ξ t))
      ((derivT S).evalEval t0 (ξ t0) + (derivative S).evalEval t0 (ξ t0) * ξ') t0 := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add, derivT_add, derivative_add]
    exact (hp.add hq).congr_deriv (by ring)
  | monomial n c =>
    simp only [evalEval_monomial, derivT_monomial, derivative_monomial]
    refine ((c.hasDerivAt t0).fun_mul (h.fun_pow n)).congr_deriv ?_
    simp only [eval_mul, eval_natCast]
    ring

theorem eval_sub_eval_eq (p : Polynomial ℝ) (a x : ℝ) :
    p.eval x - p.eval a = (x - a) * (p /ₘ (X - C a)).eval x := by
  have h := modByMonic_add_div p (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have h2 := congrArg (eval x) h
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h2
  linarith

theorem eval_divByMonic_X_sub_C (p : Polynomial ℝ) (a : ℝ) :
    (p /ₘ (X - C a)).eval a = (derivative p).eval a := by
  have h := modByMonic_add_div p (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have h2 := congrArg (fun r => (derivative r).eval a) h
  simp only [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero, eval_one] at h2
  linarith

/-- Divided difference in the parameter. -/
def tSlope (t0 : ℝ) (F : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ i ∈ Finset.range (F.natDegree + 1), monomial i (F.coeff i /ₘ (X - C t0))

theorem evalEval_tSlope (t0 : ℝ) (F : Polynomial (Polynomial ℝ)) (t x : ℝ) :
    (tSlope t0 F).evalEval t x =
      ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i /ₘ (X - C t0)).eval t * x ^ i := by
  simp only [tSlope, evalEval_finsetSum, evalEval_monomial]

theorem evalEval_sub_evalEval_fst (t0 : ℝ) (F : Polynomial (Polynomial ℝ)) (t x : ℝ) :
    F.evalEval t x - F.evalEval t0 x = (t - t0) * (tSlope t0 F).evalEval t x := by
  rw [evalEval_tSlope, evalEval_eq_sum_range (Nat.lt_succ_self _),
    evalEval_eq_sum_range (Nat.lt_succ_self _), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, eval_sub_eval_eq, mul_assoc]

theorem evalEval_tSlope_self (t0 : ℝ) (F : Polynomial (Polynomial ℝ)) (x : ℝ) :
    (tSlope t0 F).evalEval t0 x = (derivT F).evalEval t0 x := by
  rw [evalEval_tSlope,
    evalEval_eq_sum_range (lt_of_le_of_lt (natDegree_derivT_le F) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_divByMonic_X_sub_C, coeff_derivT]

/-- **Differentiability of a branch.** -/
theorem hasDerivAt_branch {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t0 : ℝ}
    (hc : ContinuousAt ξ t0) (h0 : ∀ᶠ t in 𝓝 t0, B0.evalEval t (ξ t) = 0)
    (hx : (derivative B0).evalEval t0 (ξ t0) ≠ 0) :
    HasDerivAt ξ (-(derivT B0).evalEval t0 (ξ t0) / (derivative B0).evalEval t0 (ξ t0)) t0 := by
  set q : Polynomial ℝ := specialize t0 B0 /ₘ (X - C (ξ t0)) with hq
  have hq0 : q.eval (ξ t0) = (derivative B0).evalEval t0 (ξ t0) := by
    rw [hq, eval_divByMonic_X_sub_C, evalEval_eq_eval_specialize, specialize_derivative]
  have hqc : ContinuousAt (fun t => q.eval (ξ t)) t0 :=
    ContinuousAt.comp (f := ξ) q.continuous.continuousAt hc
  have hGc : ContinuousAt (fun t => (tSlope t0 B0).evalEval t (ξ t)) t0 :=
    continuousAt_evalEval_comp _ hc
  have hqne : ∀ᶠ t in 𝓝 t0, q.eval (ξ t) ≠ 0 :=
    hqc.eventually_ne (by rw [hq0]; exact hx)
  have hlim : Tendsto (fun t => -(tSlope t0 B0).evalEval t (ξ t) / q.eval (ξ t)) (𝓝 t0)
      (𝓝 (-(derivT B0).evalEval t0 (ξ t0) / (derivative B0).evalEval t0 (ξ t0))) := by
    have h1 : Tendsto (fun t => -(tSlope t0 B0).evalEval t (ξ t) / q.eval (ξ t)) (𝓝 t0)
        (𝓝 (-(tSlope t0 B0).evalEval t0 (ξ t0) / q.eval (ξ t0))) :=
      Filter.Tendsto.div hGc.tendsto.neg hqc.tendsto (by rw [hq0]; exact hx)
    rwa [evalEval_tSlope_self, hq0] at h1
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev : ∀ᶠ t in 𝓝[≠] t0, B0.evalEval t (ξ t) = 0 ∧ q.eval (ξ t) ≠ 0 :=
    nhdsWithin_le_nhds (h0.and hqne)
  filter_upwards [hev, self_mem_nhdsWithin] with t ⟨ht0, htq⟩ htne
  have htne' : t - t0 ≠ 0 := sub_ne_zero.mpr htne
  have e1 := evalEval_sub_evalEval_fst t0 B0 t (ξ t)
  have e2 : B0.evalEval t0 (ξ t) - B0.evalEval t0 (ξ t0) = (ξ t - ξ t0) * q.eval (ξ t) := by
    rw [evalEval_eq_eval_specialize, evalEval_eq_eval_specialize, eval_sub_eval_eq]
  rw [ht0] at e1
  rw [h0.self_of_nhds] at e2
  rw [slope_def_field, div_eq_div_iff htq htne']
  linarith

/-- The numerator produced by differentiating `S(t, ξ t) / (∂_x B0)(t, ξ t) ^ k`. -/
def branchStep (B0 S : Polynomial (Polynomial ℝ)) (k : ℕ) : Polynomial (Polynomial ℝ) :=
  (derivT S * derivative B0 - derivative S * derivT B0) * derivative B0 -
    C (C (k : ℝ)) * S *
      (derivT (derivative B0) * derivative B0 - derivative (derivative B0) * derivT B0)

/-- **Closure under differentiation.** -/
theorem hasDerivAt_branch_quotient {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t0 : ℝ}
    (hc : ContinuousAt ξ t0) (h0 : ∀ᶠ t in 𝓝 t0, B0.evalEval t (ξ t) = 0)
    (hx : (derivative B0).evalEval t0 (ξ t0) ≠ 0) (S : Polynomial (Polynomial ℝ)) (k : ℕ) :
    HasDerivAt (fun t => S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k)
      ((branchStep B0 S k).evalEval t0 (ξ t0) / (derivative B0).evalEval t0 (ξ t0) ^ (k + 2))
      t0 := by
  have hξ := hasDerivAt_branch hc h0 hx
  have hS := hasDerivAt_evalEval_comp S hξ
  have hD := hasDerivAt_evalEval_comp (derivative B0) hξ
  refine (hS.fun_div (hD.fun_pow k) (pow_ne_zero k hx)).congr_deriv ?_
  simp only [branchStep, evalEval_sub, evalEval_mul, evalEval_CC]
  generalize (derivative B0).evalEval t0 (ξ t0) = u at hx ⊢
  generalize (derivT B0).evalEval t0 (ξ t0) = v
  generalize (derivT S).evalEval t0 (ξ t0) = a
  generalize (derivative S).evalEval t0 (ξ t0) = b
  generalize (derivT (derivative B0)).evalEval t0 (ξ t0) = c
  generalize (derivative (derivative B0)).evalEval t0 (ξ t0) = d
  generalize S.evalEval t0 (ξ t0) = s
  cases k with
  | zero => simp; field_simp; ring
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Numerators of the successive derivatives of a branch. -/
def branchPoly (B0 : Polynomial (Polynomial ℝ)) : ℕ → Polynomial (Polynomial ℝ)
  | 0 => X
  | i + 1 => branchStep B0 (branchPoly B0 i) (2 * i)

/-- The `i`-th derivative of a branch, as an explicit quotient. -/
def branchTower (B0 : Polynomial (Polynomial ℝ)) (ξ : ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (branchPoly B0 i).evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ (2 * i)

theorem branchTower_zero (B0 : Polynomial (Polynomial ℝ)) (ξ : ℝ → ℝ) :
    branchTower B0 ξ 0 = ξ := by
  funext t
  simp [branchTower, branchPoly]

theorem hasDerivAt_branchTower {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t1 : ℝ}
    (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) (i : ℕ) {t : ℝ} (ht : t1 < t) :
    HasDerivAt (branchTower B0 ξ i) (branchTower B0 ξ (i + 1) t) t :=
  hasDerivAt_branch_quotient (hc.continuousAt (Ici_mem_nhds ht))
    (Filter.eventually_of_mem (Ici_mem_nhds ht) h0) (hx t ht.le) (branchPoly B0 i) (2 * i)

/-- **Derivative tower of a branch.** -/
theorem exists_derivative_tower {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t1 : ℝ}
    (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) :
    ∃ Ξ : ℕ → ℝ → ℝ, Ξ 0 = ξ ∧ (∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t) ∧
      ∀ i, ∃ (S : Polynomial (Polynomial ℝ)) (k : ℕ), ∀ t > t1,
        Ξ i t = S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k :=
  ⟨branchTower B0 ξ, branchTower_zero B0 ξ, fun i _ ht => hasDerivAt_branchTower hc h0 hx i ht,
    fun i => ⟨branchPoly B0 i, 2 * i, fun _ _ => rfl⟩⟩

end

end FueterPolya

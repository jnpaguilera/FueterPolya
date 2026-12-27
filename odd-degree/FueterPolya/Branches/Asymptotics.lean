import FueterPolya.Branches.Roots
import FueterPolya.Branches.Sign
import FueterPolya.Analysis.Secant

/-!
# Asymptotics of the derivatives of an algebraic branch

For a simple continuous branch `ξ` of the zero set of `B0` with a derivative tower `Ξ`
(as produced by `exists_derivative_tower` / `exists_branches_tower`):

* `branch_asymptotics`: a power asymptotic `ξ t = c t ^ (q / p) + O(t ^ ν)` can be
  differentiated termwise any number of times;
* `branch_growth`: the case `c = 0`;
* `branch_iterate_trichotomy`: every member of the tower has eventually constant sign;
* `branch_eq_poly_of_iterate_zero`: if a member of the tower vanishes on a half-line, the
  branch is a polynomial there.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- A function whose derivative has constant sign on a closed half-line is monotone or
antitone there. -/
theorem monotoneOn_or_antitoneOn_of_sign (f f' : ℝ → ℝ) (T : ℝ)
    (hd : ∀ t ≥ T, HasDerivAt f (f' t) t)
    (hs : (∀ t ≥ T, f' t = 0) ∨ (∀ t ≥ T, 0 < f' t) ∨ (∀ t ≥ T, f' t < 0)) :
    MonotoneOn f (Set.Ici T) ∨ AntitoneOn f (Set.Ici T) := by
  have hcont : ContinuousOn f (Set.Ici T) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici T)) := fun x hx =>
    (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hsign : (∀ t ≥ T, 0 ≤ f' t) ∨ (∀ t ≥ T, f' t ≤ 0) := by
    rcases hs with h | h | h
    · exact Or.inl fun t ht => (h t ht).ge
    · exact Or.inl fun t ht => (h t ht).le
    · exact Or.inr fun t ht => (h t ht).le
  rcases hsign with h | h
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) hcont hdiff fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    exact h x (interior_subset hx)
  · right
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) hcont hdiff fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    exact h x (interior_subset hx)

/-- **Eventual sign of a branch quotient minus a rational power.** -/
theorem eventually_sign_quotient_sub_rpow {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ}
    {t1 : ℝ} (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) {p : ℕ} (hp : 1 ≤ p)
    (S : Polynomial (Polynomial ℝ)) (k : ℕ) (a : ℝ) (m : ℤ) :
    ∃ t2, max 1 t1 < t2 ∧
      ((∀ t ≥ t2, S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k
          - a * t ^ ((m : ℝ) / p) = 0) ∨
        (∀ t ≥ t2, 0 < S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k
          - a * t ^ ((m : ℝ) / p)) ∨
        (∀ t ≥ t2, S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k
          - a * t ^ ((m : ℝ) / p) < 0)) := by
  have hB0 : B0 ≠ 0 := by
    rintro rfl
    exact hx t1 le_rfl (by simp)
  set M : ℕ := m.natAbs with hM
  set n : ℕ := (m + M).toNat with hn'
  have hn : (n : ℤ) = m + M := Int.toNat_of_nonneg (by omega)
  set N : Polynomial (Polynomial ℝ) :=
    C (X ^ M) * substPow p S - C (C a * X ^ n) * (substPow p (derivative B0)) ^ k with hNdef
  have hN : ∀ τ x : ℝ, N.evalEval τ x =
      τ ^ M * S.evalEval (τ ^ p) x - a * τ ^ n * (derivative B0).evalEval (τ ^ p) x ^ k := by
    intro τ x
    simp [hNdef, evalEval_mul, evalEval_sub, evalEval_pow, evalEval_C, evalEval_substPow]
  obtain ⟨τ2, hτ2, hs⟩ := eventually_sign_pow hB0 hc h0 hp N
  have hτ1 : 1 ≤ τ2 := le_trans (le_max_left _ _) hτ2
  have hτt : t1 ≤ τ2 := le_trans (le_max_right _ _) hτ2
  have hDc : ContinuousOn (fun t => (derivative B0).evalEval t (ξ t) ^ k) (Set.Ici t1) :=
    (continuousOn_evalEval_comp _ hc).pow k
  have hDs := sign_const_of_ne_zero hDc (fun t ht => pow_ne_zero k (hx t ht))
  have hpow : τ2 ≤ τ2 ^ p := le_self_pow₀ hτ1 (by omega)
  have key : ∀ t ≥ τ2 ^ p + 1, ∃ τ ≥ τ2, t1 ≤ t ∧ 0 < τ ^ M ∧
      S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k - a * t ^ ((m : ℝ) / p) =
        N.evalEval τ (ξ (τ ^ p)) / (τ ^ M * (derivative B0).evalEval t (ξ t) ^ k) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have htt : t1 ≤ t := by linarith
    set τ : ℝ := t ^ ((p : ℝ)⁻¹) with hτdef
    have hτp : τ ^ p = t := Real.rpow_inv_natCast_pow ht0.le (by omega)
    have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht0 _
    have hτ : τ2 ≤ τ := by
      by_contra hlt
      have : τ ^ p < τ2 ^ p := pow_lt_pow_left₀ (not_le.mp hlt) hτ0.le (by omega)
      linarith
    refine ⟨τ, hτ, htt, pow_pos hτ0 M, ?_⟩
    have hzp : t ^ ((m : ℝ) / p) = τ ^ m := by
      rw [← Real.rpow_intCast, hτdef, ← Real.rpow_mul ht0.le]
      congr 1
      rw [div_eq_inv_mul]
    have hτn : τ ^ n = τ ^ M * τ ^ m := by
      rw [← zpow_natCast τ n, hn, zpow_add₀ hτ0.ne', zpow_natCast]
      ring
    have hD := pow_ne_zero k (hx t htt)
    have hτM : τ ^ M ≠ 0 := pow_ne_zero M hτ0.ne'
    rw [hN, hτp, hzp, hτn]
    field_simp
  refine ⟨τ2 ^ p + 1, by rw [max_lt_iff]; constructor <;> linarith, ?_⟩
  rcases hs with hs | hs | hs
  · left
    intro t ht
    obtain ⟨τ, hτ, -, -, e⟩ := key t ht
    rw [e, hs τ hτ, zero_div]
  · rcases hDs with hD | hD
    · right; left
      intro t ht
      obtain ⟨τ, hτ, htt, hM0, e⟩ := key t ht
      rw [e]
      exact div_pos (hs τ hτ) (mul_pos hM0 (hD t htt))
    · right; right
      intro t ht
      obtain ⟨τ, hτ, htt, hM0, e⟩ := key t ht
      rw [e]
      exact div_neg_of_pos_of_neg (hs τ hτ) (mul_neg_of_pos_of_neg hM0 (hD t htt))
  · rcases hDs with hD | hD
    · right; right
      intro t ht
      obtain ⟨τ, hτ, htt, hM0, e⟩ := key t ht
      rw [e]
      exact div_neg_of_neg_of_pos (hs τ hτ) (mul_pos hM0 (hD t htt))
    · right; left
      intro t ht
      obtain ⟨τ, hτ, htt, hM0, e⟩ := key t ht
      rw [e]
      exact div_pos_of_neg_of_neg (hs τ hτ) (mul_neg_of_pos_of_neg hM0 (hD t htt))

/-- **Trichotomy for the members of a derivative tower.** -/
theorem branch_iterate_trichotomy {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t1 : ℝ}
    (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) {Ξ : ℕ → ℝ → ℝ}
    (hΞq : ∀ i, ∃ (S : Polynomial (Polynomial ℝ)) (k : ℕ), ∀ t > t1,
      Ξ i t = S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k) (i : ℕ) :
    ∃ t2 > t1, (∀ t ≥ t2, Ξ i t = 0) ∨ (∀ t ≥ t2, 0 < Ξ i t) ∨ (∀ t ≥ t2, Ξ i t < 0) := by
  obtain ⟨S, k, hS⟩ := hΞq i
  obtain ⟨t2, ht2, hs⟩ := eventually_sign_quotient_sub_rpow hc h0 hx le_rfl S k 0 0
  have ht21 : t1 < t2 := lt_of_le_of_lt (le_max_right _ _) ht2
  simp only [zero_mul, sub_zero] at hs
  refine ⟨t2, ht21, ?_⟩
  rcases hs with hs | hs | hs
  · exact Or.inl fun t ht => by rw [hS t (lt_of_lt_of_le ht21 ht)]; exact hs t ht
  · exact Or.inr (Or.inl fun t ht => by rw [hS t (lt_of_lt_of_le ht21 ht)]; exact hs t ht)
  · exact Or.inr (Or.inr fun t ht => by rw [hS t (lt_of_lt_of_le ht21 ht)]; exact hs t ht)

/-- **Termwise differentiation of a power asymptotic along a branch.** -/
theorem branch_asymptotics {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t1 : ℝ}
    (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) {Ξ : ℕ → ℝ → ℝ}
    (hΞ0 : Ξ 0 = ξ) (hΞd : ∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (hΞq : ∀ i, ∃ (S : Polynomial (Polynomial ℝ)) (k : ℕ), ∀ t > t1,
      Ξ i t = S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k)
    (c : ℝ) (q p : ℕ) (hp : 1 ≤ p) (ν C t0 : ℝ)
    (hb : ∀ t ≥ t0, |ξ t - c * t ^ ((q : ℝ) / p)| ≤ C * t ^ ν) (i : ℕ) :
    ∃ Ci ti : ℝ, 0 ≤ Ci ∧ ∀ t ≥ ti,
      |Ξ i t - c * (∏ l ∈ Finset.range i, ((q : ℝ) / p - l)) * t ^ ((q : ℝ) / p - i)|
        ≤ Ci * t ^ (ν - i) := by
  set lam : ℝ := (q : ℝ) / p with hlam
  set b : ℕ → ℝ → ℝ := fun j t =>
    Ξ j t - c * (∏ l ∈ Finset.range j, (lam - l)) * t ^ (lam - j) with hbdef
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  -- the differences form a derivative tower as well
  have hbd : ∀ j, ∀ t > max 1 t1, HasDerivAt (b j) (b (j + 1) t) t := by
    intro j t ht
    have htt : t1 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have ht0 : 0 < t := by linarith [le_max_left 1 t1]
    have h1 := (Real.hasDerivAt_rpow_const (p := lam - j) (Or.inl ht0.ne')).const_mul
      (c * (∏ l ∈ Finset.range j, (lam - l)))
    refine ((hΞd j t htt).sub h1).congr_deriv ?_
    have e : lam - ((j + 1 : ℕ) : ℝ) = lam - j - 1 := by push_cast; ring
    simp only [hbdef, Finset.prod_range_succ, e]
    ring
  -- each difference has eventually constant sign
  have hbs : ∀ j, ∃ T, max 1 t1 < T ∧
      ((∀ t ≥ T, b j t = 0) ∨ (∀ t ≥ T, 0 < b j t) ∨ (∀ t ≥ T, b j t < 0)) := by
    intro j
    obtain ⟨S, k, hS⟩ := hΞq j
    obtain ⟨T, hT, hs⟩ := eventually_sign_quotient_sub_rpow hc h0 hx hp S k
      (c * (∏ l ∈ Finset.range j, (lam - l))) ((q : ℤ) - j * p)
    have hT1 : t1 < T := lt_of_le_of_lt (le_max_right _ _) hT
    have e : (((q : ℤ) - j * p : ℤ) : ℝ) / p = lam - j := by
      push_cast
      rw [hlam]
      field_simp
    rw [e] at hs
    have hb' : ∀ t ≥ T, b j t = S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k
        - c * (∏ l ∈ Finset.range j, (lam - l)) * t ^ (lam - j) := by
      intro t ht
      simp only [hbdef]
      rw [hS t (lt_of_lt_of_le hT1 ht)]
    refine ⟨T, hT, ?_⟩
    rcases hs with hs | hs | hs
    · exact Or.inl fun t ht => by rw [hb' t ht]; exact hs t ht
    · exact Or.inr (Or.inl fun t ht => by rw [hb' t ht]; exact hs t ht)
    · exact Or.inr (Or.inr fun t ht => by rw [hb' t ht]; exact hs t ht)
  -- hence each difference is eventually monotone
  have hbm : ∀ j, ∃ T, max 1 t1 < T ∧
      (MonotoneOn (b j) (Set.Ici T) ∨ AntitoneOn (b j) (Set.Ici T)) := by
    intro j
    obtain ⟨T, hT, hs⟩ := hbs (j + 1)
    exact ⟨T, hT, monotoneOn_or_antitoneOn_of_sign (b j) (b (j + 1)) T
      (fun t ht => hbd j t (lt_of_lt_of_le hT ht)) hs⟩
  have main : ∀ j, ∃ Cj tj : ℝ, 0 ≤ Cj ∧ ∀ t ≥ tj, |b j t| ≤ Cj * t ^ (ν - j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨max C 0, max t0 1, le_max_right _ _, fun t ht => ?_⟩
      have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
      have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
      have hpos : 0 ≤ t ^ ν := Real.rpow_nonneg (by linarith) _
      have h := hb t ht0
      have e : b 0 t = ξ t - c * t ^ lam := by
        simp [hbdef, hΞ0]
      rw [e]
      simp only [Nat.cast_zero, sub_zero]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    | succ j ih =>
      obtain ⟨Cj, tj, hCj, hj⟩ := ih
      obtain ⟨T, hT, hm⟩ := hbm (j + 1)
      have hT1 : (1 : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
      set T0 : ℝ := max tj T with hT0
      have hTT0 : T ≤ T0 := le_max_right _ _
      have hsub : Set.Ici T0 ⊆ Set.Ici T := Set.Ici_subset_Ici.mpr hTT0
      obtain ⟨C', hC', hbound⟩ := secant_bound (b j) (b (j + 1)) T0 Cj (ν - j)
        (by linarith) hCj
        (fun t ht => hbd j t (lt_of_lt_of_le hT (hTT0.trans ht)))
        (hm.imp (fun h => h.mono hsub) (fun h => h.mono hsub))
        (fun t ht => hj t (le_trans (le_max_left _ _) ht))
      refine ⟨C', 2 * T0, hC', fun t ht => ?_⟩
      have e : ν - ((j + 1 : ℕ) : ℝ) = ν - j - 1 := by push_cast; ring
      rw [e]
      exact hbound t ht
  exact main i

/-- **Growth of the derivatives of a branch.** -/
theorem branch_growth {B0 : Polynomial (Polynomial ℝ)} {ξ : ℝ → ℝ} {t1 : ℝ}
    (hc : ContinuousOn ξ (Set.Ici t1)) (h0 : ∀ t ≥ t1, B0.evalEval t (ξ t) = 0)
    (hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ t) ≠ 0) {Ξ : ℕ → ℝ → ℝ}
    (hΞ0 : Ξ 0 = ξ) (hΞd : ∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (hΞq : ∀ i, ∃ (S : Polynomial (Polynomial ℝ)) (k : ℕ), ∀ t > t1,
      Ξ i t = S.evalEval t (ξ t) / (derivative B0).evalEval t (ξ t) ^ k)
    (ν C t0 : ℝ) (hb : ∀ t ≥ t0, |ξ t| ≤ C * t ^ ν) (i : ℕ) :
    ∃ Ci ti : ℝ, 0 ≤ Ci ∧ ∀ t ≥ ti, |Ξ i t| ≤ Ci * t ^ (ν - i) := by
  obtain ⟨Ci, ti, hCi, h⟩ := branch_asymptotics hc h0 hx hΞ0 hΞd hΞq 0 0 1 le_rfl ν C t0
    (fun t ht => by simpa using hb t ht) i
  exact ⟨Ci, ti, hCi, fun t ht => by simpa using h t ht⟩

/-- A real polynomial of degree `< j` has an antiderivative of degree `< j + 1`. -/
theorem exists_antiderivative (A : Polynomial ℝ) (j : ℕ) (hA : A.degree < j) :
    ∃ A' : Polynomial ℝ, derivative A' = A ∧ A'.degree < (j + 1 : ℕ) := by
  refine ⟨∑ n ∈ Finset.range j, monomial (n + 1) (A.coeff n / (n + 1)), ?_, ?_⟩
  · ext m
    have hterm : ∀ n : ℕ, (derivative (monomial (n + 1) (A.coeff n / ((n : ℝ) + 1)))).coeff m
        = if m = n then A.coeff n else 0 := by
      intro n
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      have e : A.coeff n / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = A.coeff n := by
        push_cast
        field_simp
      rw [derivative_monomial, Nat.add_sub_cancel, e]
      exact coeff_monomial_apply
    rw [derivative_sum, finsetSum_coeff]
    simp only [hterm]
    rw [Finset.sum_ite_eq (Finset.range j) m]
    by_cases hm : m < j
    · simp [hm]
    · simp only [Finset.mem_range, hm, ite_false]
      rw [coeff_eq_zero_of_degree_lt]
      exact lt_of_lt_of_le hA (by exact_mod_cast not_lt.mp hm)
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun n hn => ?_
    have := Finset.mem_range.mp hn
    exact coeff_monomial_of_ne _ (by omega)

/-- If the `h`-th member of a derivative tower vanishes on a closed half-line, the first
member is a polynomial of degree `< h` there. -/
theorem eq_poly_of_iterate_zero (t2 : ℝ) : ∀ (h : ℕ) (F : ℕ → ℝ → ℝ),
    (∀ i, ∀ t ≥ t2, HasDerivAt (F i) (F (i + 1) t) t) → (∀ t ≥ t2, F h t = 0) →
    ∃ A : Polynomial ℝ, A.degree < h ∧ ∀ t ≥ t2, F 0 t = A.eval t := by
  intro h
  induction h with
  | zero =>
    intro F _ hz
    exact ⟨0, by simp, fun t ht => by simpa using hz t ht⟩
  | succ j ih =>
    intro F hd hz
    obtain ⟨A, hA, hF⟩ := ih (fun i => F (i + 1)) (fun i t ht => hd (i + 1) t ht) hz
    obtain ⟨A', hA', hdeg⟩ := exists_antiderivative A j hA
    set g : ℝ → ℝ := fun t => F 0 t - A'.eval t with hg
    have hgd : ∀ t ≥ t2, HasDerivAt g 0 t := by
      intro t ht
      refine ((hd 0 t ht).sub (A'.hasDerivAt t)).congr_deriv ?_
      rw [hA', ← hF t ht]
      simp
    have hconst : ∀ t ≥ t2, g t = g t2 := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
          (fun x hx => (hgd x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => hgd x hx.1.le)
        have hne : t - t2 ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hce
        linarith
    refine ⟨A' + C (g t2), ?_, fun t ht => ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt hdeg (lt_of_le_of_lt degree_C_le ?_))
      exact_mod_cast Nat.succ_pos j
    · have := hconst t ht
      simp only [eval_add, eval_C]
      simp only [hg] at this ⊢
      linarith

/-- **A branch with an eventually vanishing iterated derivative is a polynomial.** -/
theorem branch_eq_poly_of_iterate_zero {ξ : ℝ → ℝ} {t1 : ℝ} {Ξ : ℕ → ℝ → ℝ}
    (hΞ0 : Ξ 0 = ξ) (hΞd : ∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    {h : ℕ} {t2 : ℝ} (ht2 : t1 < t2) (hz : ∀ t ≥ t2, Ξ h t = 0) :
    ∃ A : Polynomial ℝ, A.degree < h ∧ ∀ t ≥ t2, ξ t = A.eval t := by
  obtain ⟨A, hA, hF⟩ := eq_poly_of_iterate_zero t2 h Ξ
    (fun i t ht => hΞd i t (lt_of_lt_of_le ht2 ht)) hz
  exact ⟨A, hA, fun t ht => by rw [← hF t ht, hΞ0]⟩

end

end FueterPolya

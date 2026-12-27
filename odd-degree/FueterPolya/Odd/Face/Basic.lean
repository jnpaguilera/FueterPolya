import FueterPolya.Odd.State

/-!
# Weighted faces of a bivariate polynomial: evaluation and scaling

Monomial expansions of real evaluations, the weighted degree and face polynomial of a rational
bivariate polynomial, and the scaling estimate along a weighted curve, also for iterated partial
derivatives in the first variable.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

theorem evalR_eq_sum (F : Poly2) (v w : ℝ) :
    evalR F v w = ∑ m ∈ F.support, (F.coeff m : ℝ) * v ^ (m 0) * w ^ (m 1) := by
  unfold evalR
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem evalR₁_eq_sum (R : Polynomial ℚ) (z : ℝ) :
    evalR₁ R z = ∑ i ∈ R.support, (R.coeff i : ℝ) * z ^ i := by
  unfold evalR₁
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem evalR₁_eq_eval_map (R : Polynomial ℚ) (z : ℝ) :
    evalR₁ R z = (R.map (algebraMap ℚ ℝ)).eval z := by
  unfold evalR₁
  rw [Polynomial.eval_map_algebraMap]

/-- Exponent vectors over `Fin 2` are determined by their two entries. -/
theorem fin2_ext {m m' : Fin 2 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) : m = m' := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem le_wdeg (q p : ℕ) {F : Poly2} {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) :
    q * m 0 + p * m 1 ≤ wdeg q p F :=
  Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => q * m 0 + p * m 1) hm

theorem exists_mem_support_eq_wdeg (q p : ℕ) {F : Poly2} (hF : F ≠ 0) :
    ∃ m ∈ F.support, q * m 0 + p * m 1 = wdeg q p F := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup F.support hne
    (fun m : Fin 2 →₀ ℕ => q * m 0 + p * m 1)
  exact ⟨m, hm, h.symm⟩

@[simp] theorem wdeg_zero (q p : ℕ) : wdeg q p (0 : Poly2) = 0 := by
  simp [wdeg]

@[simp] theorem facePoly_zero (q p : ℕ) : facePoly q p (0 : Poly2) = 0 := by
  simp [facePoly]

theorem facePoly_coeff (q p : ℕ) (F : Poly2) (i : ℕ) :
    (facePoly q p F).coeff i =
      ∑ m ∈ F.support.filter (fun m => q * m 0 + p * m 1 = wdeg q p F),
        if m 0 = i then F.coeff m else 0 := by
  simp only [facePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_congr rfl fun m _ => by
    rw [Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

/-- The coefficient of the face polynomial at the first exponent of a monomial of maximal
weight is the coefficient of that monomial. -/
theorem facePoly_coeff_of_face {q p : ℕ} (hp : 0 < p) (F : Poly2) (m : Fin 2 →₀ ℕ)
    (hm : q * m 0 + p * m 1 = wdeg q p F) : (facePoly q p F).coeff (m 0) = F.coeff m := by
  rw [facePoly_coeff]
  have key : ∀ m' ∈ F.support.filter (fun m => q * m 0 + p * m 1 = wdeg q p F),
      (if m' 0 = m 0 then F.coeff m' else 0) = if m' = m then F.coeff m else 0 := by
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    by_cases h : m' 0 = m 0
    · have h1 : m' 1 = m 1 := by
        have h2 : p * m' 1 = p * m 1 := by
          have := hm'.2
          rw [h] at this
          omega
        exact Nat.eq_of_mul_eq_mul_left hp h2
      have : m' = m := fin2_ext h h1
      simp [this]
    · have : m' ≠ m := fun e => h (by rw [e])
      simp [h, this]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_filter] at h
    by_contra hne
    exact h ⟨MvPolynomial.mem_support_iff.mpr (Ne.symm hne), hm⟩

/-- A nonzero coefficient of the face polynomial comes from a monomial of maximal weight. -/
theorem exists_of_facePoly_coeff_ne_zero {q p : ℕ} {F : Poly2} {i : ℕ}
    (h : (facePoly q p F).coeff i ≠ 0) :
    ∃ m ∈ F.support, m 0 = i ∧ q * m 0 + p * m 1 = wdeg q p F := by
  rw [facePoly_coeff] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, ?_, hm.2⟩
  by_contra h0
  exact hne (by simp [h0])

theorem facePoly_ne_zero {q p : ℕ} (hp : 0 < p) {F : Poly2} (hF : F ≠ 0) :
    facePoly q p F ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := exists_mem_support_eq_wdeg q p hF
  intro h0
  have := facePoly_coeff_of_face hp F m hw
  rw [h0, Polynomial.coeff_zero] at this
  exact (MvPolynomial.mem_support_iff.mp hm) this.symm

theorem wdeg_one_one (F : Poly2) : wdeg 1 1 F = F.totalDegree := by
  unfold wdeg MvPolynomial.totalDegree
  refine Finset.sup_congr rfl fun m _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp

/-! ### Iterated derivatives of monomials -/

theorem iterate_pderiv_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) (j : ℕ) :
    (pderiv (0 : Fin 2))^[j] (monomial m c) =
      monomial (m - Finsupp.single 0 j) (c * ((m 0).descFactorial j : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_monomial]
    have h1 : m - Finsupp.single (0 : Fin 2) j - Finsupp.single 0 1
        = m - Finsupp.single 0 (j + 1) := by
      rw [tsub_tsub, ← Finsupp.single_add]
    rw [h1, Nat.descFactorial_succ]
    congr 1
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    push_cast
    ring

theorem iterate_derivative_monomial' (i : ℕ) (c : ℚ) (j : ℕ) :
    Polynomial.derivative^[j] (Polynomial.monomial i c) =
      Polynomial.monomial (i - j) (c * (i.descFactorial j : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_monomial, Nat.descFactorial_succ]
    have : i - j - 1 = i - (j + 1) := by omega
    rw [this]
    congr 1
    push_cast
    ring

theorem iterate_pderiv_sum (j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Poly2) :
    (pderiv (0 : Fin 2))^[j] (∑ i ∈ s, f i) = ∑ i ∈ s, (pderiv (0 : Fin 2))^[j] (f i) := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- Monomial expansion of the real evaluation of an iterated partial derivative in the first
variable. -/
theorem evalR_iterate_pderiv (F : Poly2) (j : ℕ) (v w : ℝ) :
    evalR ((pderiv (0 : Fin 2))^[j] F) v w =
      ∑ m ∈ F.support,
        (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * v ^ (m 0 - j) * w ^ (m 1) := by
  have h : (pderiv (0 : Fin 2))^[j] F =
      ∑ m ∈ F.support, monomial (m - Finsupp.single 0 j)
        (F.coeff m * ((m 0).descFactorial j : ℚ)) := by
    have := congrArg ((pderiv (0 : Fin 2))^[j]) F.as_sum
    rw [iterate_pderiv_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun m _ => iterate_pderiv_monomial m _ j
  rw [h]
  unfold evalR
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [mul_assoc]

/-- Expansion of the real evaluation of an iterated derivative of the face polynomial. -/
theorem evalR₁_iterate_derivative_facePoly (q p : ℕ) (F : Poly2) (j : ℕ) (z : ℝ) :
    evalR₁ (Polynomial.derivative^[j] (facePoly q p F)) z =
      ∑ m ∈ F.support.filter (fun m => q * m 0 + p * m 1 = wdeg q p F),
        (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j) := by
  unfold evalR₁ facePoly
  rw [Polynomial.iterate_derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [iterate_derivative_monomial', Polynomial.aeval_monomial]
  simp

/-- Scaling along the weighted curve `(z Y ^ q, Y ^ p)` for iterated derivatives in the first
variable: the leading term is given by the derivative of the face polynomial. -/
theorem scaling_iterate_pderiv (q p : ℕ) (F : Poly2) (j : ℕ) (Z : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z Y : ℝ, |z| ≤ Z → 1 ≤ Y →
      |evalR ((pderiv (0 : Fin 2))^[j] F) (z * Y ^ q) (Y ^ p) * Y ^ (q * j)
          - Y ^ (wdeg q p F) * evalR₁ (Polynomial.derivative^[j] (facePoly q p F)) z|
        ≤ K * Y ^ (wdeg q p F - 1) := by
  refine ⟨∑ m ∈ F.support, |(F.coeff m : ℝ)| * ((m 0).descFactorial j : ℝ) * |Z| ^ (m 0 - j),
    Finset.sum_nonneg fun m _ => by positivity, ?_⟩
  intro z Y hz hY
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  set W := wdeg q p F with hW
  have hterm : ∀ m ∈ F.support,
      (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * (z * Y ^ q) ^ (m 0 - j) * (Y ^ p) ^ (m 1)
          * Y ^ (q * j)
        = (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j)
          * Y ^ (q * m 0 + p * m 1) := by
    intro m _
    by_cases hj : j ≤ m 0
    · have e : q * m 0 + p * m 1 = q * (m 0 - j) + p * m 1 + q * j := by
        have : q * m 0 = q * (m 0 - j) + q * j := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj]
        omega
      rw [e, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
      ring
    · have : (m 0).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [this]
  rw [evalR_iterate_pderiv, evalR₁_iterate_derivative_facePoly, Finset.sum_mul,
    Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_add_sum_filter_not F.support (fun m => q * m 0 + p * m 1 = W),
    Finset.mul_sum]
  have hface : ∑ m ∈ F.support.filter (fun m => q * m 0 + p * m 1 = W),
        (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j) * Y ^ (q * m 0 + p * m 1)
      = ∑ m ∈ F.support.filter (fun m => q * m 0 + p * m 1 = W),
        Y ^ W * ((F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
    ring
  rw [hface, add_sub_cancel_left]
  have hzZ : |z| ≤ |Z| := hz.trans (le_abs_self Z)
  calc |∑ m ∈ F.support.filter (fun m => ¬ q * m 0 + p * m 1 = W),
          (F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j)
            * Y ^ (q * m 0 + p * m 1)|
      ≤ ∑ m ∈ F.support.filter (fun m => ¬ q * m 0 + p * m 1 = W),
          |(F.coeff m : ℝ) * ((m 0).descFactorial j : ℝ) * z ^ (m 0 - j)
            * Y ^ (q * m 0 + p * m 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F.support.filter (fun m => ¬ q * m 0 + p * m 1 = W),
          |(F.coeff m : ℝ)| * ((m 0).descFactorial j : ℝ) * |Z| ^ (m 0 - j) * Y ^ (W - 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_filter] at hm
        have hle : q * m 0 + p * m 1 ≤ W - 1 := by
          have := le_wdeg q p hm.1
          omega
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, abs_of_nonneg hY0]
        have h1 : |z| ^ (m 0 - j) ≤ |Z| ^ (m 0 - j) := pow_le_pow_left₀ (abs_nonneg z) hzZ _
        have h2 : Y ^ (q * m 0 + p * m 1) ≤ Y ^ (W - 1) := pow_le_pow_right₀ hY hle
        gcongr
    _ ≤ ∑ m ∈ F.support,
          |(F.coeff m : ℝ)| * ((m 0).descFactorial j : ℝ) * |Z| ^ (m 0 - j) * Y ^ (W - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro m _ _
        positivity
    _ = _ := by rw [Finset.sum_mul]

/-- Scaling along the weighted curve `(z Y ^ q, Y ^ p)`: the leading term is given by the face
polynomial. -/
theorem scaling (q p : ℕ) (F : Poly2) (Z : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z Y : ℝ, |z| ≤ Z → 1 ≤ Y →
      |evalR F (z * Y ^ q) (Y ^ p) - Y ^ (wdeg q p F) * evalR₁ (facePoly q p F) z|
        ≤ K * Y ^ (wdeg q p F - 1) := by
  obtain ⟨K, hK, h⟩ := scaling_iterate_pderiv q p F 0 Z
  refine ⟨K, hK, fun z Y hz hY => ?_⟩
  simpa using h z Y hz hY

/-- Sub-faces below a face of slope `q`: monomials with first exponent above the multiplicity of
the root `0` of the face polynomial lie strictly below every face of smaller slope. -/
theorem subface_bounds {q r s : ℕ} {F : Poly2} (hF : F ≠ 0)
    (hmult : (facePoly q 1 F).rootMultiplicity 0 = r) (hw : wdeg q 1 F = q * r + s)
    {q' p' : ℕ} (hlt : q' < q * p') :
    (facePoly q' p' F).natDegree ≤ r ∧ q' * r + p' * s ≤ wdeg q' p' F := by
  have hR : facePoly q 1 F ≠ 0 := facePoly_ne_zero one_pos hF
  have hcoeff : (facePoly q 1 F).coeff r ≠ 0 := by
    rw [← hmult, Polynomial.rootMultiplicity_eq_natTrailingDegree']
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR
  obtain ⟨m, hm, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hcoeff
  have hm1 : m 1 = s := by
    rw [hw, hm0] at hmw
    omega
  have hbig : q' * r + p' * s ≤ wdeg q' p' F := by
    have := le_wdeg q' p' hm
    rwa [hm0, hm1] at this
  refine ⟨?_, hbig⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  by_contra hne
  obtain ⟨n, hn, hn0, hnw⟩ := exists_of_facePoly_coeff_ne_zero hne
  have h1 := le_wdeg q 1 hn
  rw [hw, hn0] at h1
  rw [hn0] at hnw
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h3 : q' * (d + 1) < q * p' * (d + 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h4 : p' * (q * (r + d + 1) + 1 * n 1) ≤ p' * (q * r + s) := Nat.mul_le_mul_left _ h1
  nlinarith [h3, h4, hbig, hnw]

end FueterPolya

import FueterPolya.Odd.Face.Basic

/-!
# Structure and positive roots of face polynomials

For coprime weights the face polynomial is a power of the variable times a polynomial in the
`p`-th power of the variable.  A positive real root then yields a factorization by a power of an
expanded minimal polynomial.  Nonnegative real polynomials have even multiplicity at positive
roots.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- For coprime weights, the exponents of the face polynomial are congruent modulo `p`. -/
theorem facePoly_eq_X_pow_mul_expand {q p : ℕ} (hqp : Nat.Coprime q p) (hp : 0 < p) (F : Poly2) :
    ∃ (i0 : ℕ) (R0 : Polynomial ℚ),
      facePoly q p F = Polynomial.X ^ i0 * Polynomial.expand ℚ p R0 ∧
      (F ≠ 0 → R0.coeff 0 ≠ 0) := by
  by_cases hF : F = 0
  · exact ⟨0, 0, by simp [hF], fun h => absurd hF h⟩
  set R := facePoly q p F with hRdef
  have hR : R ≠ 0 := facePoly_ne_zero hp hF
  set i0 := R.natTrailingDegree with hi0
  have hci0 : R.coeff i0 ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR
  obtain ⟨n, -, hn0, hnw⟩ := exists_of_facePoly_coeff_ne_zero hci0
  have key : ∀ i ∈ R.support, (i - i0) / p * p + i0 = i := by
    intro i hi
    have hci : R.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hle : i0 ≤ i := Polynomial.natTrailingDegree_le_of_ne_zero hci
    obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hci
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [hm0] at hmw
    rw [hn0] at hnw
    have hdvd : p ∣ q * d := by
      have e : q * d = p * n 1 - p * m 1 := by
        rw [Nat.mul_add] at hmw
        omega
      rw [e]
      exact Nat.dvd_sub (dvd_mul_right p _) (dvd_mul_right p _)
    have hd : p ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hqp.symm hdvd
    rw [Nat.add_sub_cancel_left, Nat.div_mul_cancel hd, add_comm]
  refine ⟨i0, ∑ i ∈ R.support, Polynomial.monomial ((i - i0) / p) (R.coeff i), ?_, fun _ => ?_⟩
  · rw [map_sum, Finset.mul_sum]
    conv_lhs => rw [R.as_sum_support]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.expand_monomial, Polynomial.X_pow_mul_monomial, key i hi]
  · have h : (∑ i ∈ R.support, Polynomial.monomial ((i - i0) / p) (R.coeff i)).coeff 0
        = R.coeff i0 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i0]
      · simp
      · intro i hi hne
        have hne' : (i - i0) / p ≠ 0 := by
          intro h0
          have := key i hi
          rw [h0] at this
          omega
        simp [Ne.symm hne']
      · intro h
        rw [Polynomial.notMem_support_iff.mp h]
        simp
    rw [h]
    exact hci0

theorem rootMultiplicity_pow_of_ne_zero {E : Polynomial ℝ} (hE : E ≠ 0) (c : ℝ) (n : ℕ) :
    (E ^ n).rootMultiplicity c = n * E.rootMultiplicity c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hE) hE), ih]
    ring

theorem isCoprime_expand (p : ℕ) {A B : Polynomial ℚ} (h : IsCoprime A B) :
    IsCoprime (Polynomial.expand ℚ p A) (Polynomial.expand ℚ p B) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨Polynomial.expand ℚ p a, Polynomial.expand ℚ p b, by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]⟩

/-- A positive real root `c` of the face polynomial for coprime weights: `c ^ p` is algebraic,
and the face polynomial splits off the expanded minimal polynomial of `c ^ p` to the power of the
multiplicity of `c`, with a cofactor that is coprime to it and does not vanish at `c`. -/
theorem facePoly_root_factor {q p : ℕ} (hqp : Nat.Coprime q p) (hp : 0 < p) {F : Poly2}
    (hF : F ≠ 0) {c : ℝ} (hc : 0 < c) (hroot : evalR₁ (facePoly q p F) c = 0) :
    IsIntegral ℚ (c ^ p) ∧
    1 ≤ ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c ∧
    1 ≤ (minpoly ℚ (c ^ p)).natDegree ∧
    ∃ (i0 : ℕ) (R0 B0 : Polynomial ℚ),
      facePoly q p F = Polynomial.X ^ i0 * Polynomial.expand ℚ p R0 ∧
      R0.coeff 0 ≠ 0 ∧
      R0 = minpoly ℚ (c ^ p) ^ ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c * B0 ∧
      Polynomial.aeval (c ^ p) B0 ≠ 0 ∧
      facePoly q p F =
        Polynomial.expand ℚ p
            (minpoly ℚ (c ^ p) ^ ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c)
          * (Polynomial.X ^ i0 * Polynomial.expand ℚ p B0) ∧
      (Polynomial.expand ℚ p
        (minpoly ℚ (c ^ p) ^
          ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c)).Monic ∧
      (Polynomial.expand ℚ p
        (minpoly ℚ (c ^ p) ^
          ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c)).natDegree
        = p * (minpoly ℚ (c ^ p)).natDegree
          * ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c ∧
      IsCoprime
        (Polynomial.expand ℚ p
          (minpoly ℚ (c ^ p) ^ ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c))
        (Polynomial.X ^ i0 * Polynomial.expand ℚ p B0) ∧
      evalR₁ (Polynomial.X ^ i0 * Polynomial.expand ℚ p B0) c ≠ 0 ∧
      p * (minpoly ℚ (c ^ p)).natDegree
          * ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c
        ≤ (facePoly q p F).natDegree := by
  obtain ⟨i0, R0, hR, hR0c⟩ := facePoly_eq_X_pow_mul_expand hqp hp F
  replace hR0c := hR0c hF
  have hRne : facePoly q p F ≠ 0 := facePoly_ne_zero hp hF
  have hR0ne : R0 ≠ 0 := fun h => hR0c (by rw [h, Polynomial.coeff_zero])
  set γ : ℝ := c ^ p with hγ
  have hγpos : 0 < γ := pow_pos hc p
  have hci0 : c ^ i0 ≠ 0 := pow_ne_zero _ hc.ne'
  have hγroot : Polynomial.aeval γ R0 = 0 := by
    have h1 : evalR₁ (facePoly q p F) c = c ^ i0 * Polynomial.aeval γ R0 := by
      unfold evalR₁
      rw [hR, map_mul, map_pow, Polynomial.aeval_X, Polynomial.expand_aeval]
    rw [h1] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left hci0
  have hint : IsIntegral ℚ γ := isAlgebraic_iff_isIntegral.mp ⟨R0, hR0ne, hγroot⟩
  set M := minpoly ℚ γ with hM
  have hMirr : Irreducible M := minpoly.irreducible hint
  have hMmonic : M.Monic := minpoly.monic hint
  have hk : 1 ≤ M.natDegree := minpoly.natDegree_pos hint
  obtain ⟨n, B0, hndvd, hfac⟩ := WfDvdMonoid.max_power_factor hR0ne hMirr
  have hB0 : Polynomial.aeval γ B0 ≠ 0 := fun h => hndvd (minpoly.dvd ℚ γ h)
  -- the real multiplicity of `c` equals `n`
  set E : Polynomial ℝ := (Polynomial.expand ℚ p M).map (algebraMap ℚ ℝ) with hE
  have hEmonic : E.Monic := (hMmonic.expand hp).map _
  have hEne : E ≠ 0 := hEmonic.ne_zero
  have hEroot : E.IsRoot c := by
    rw [Polynomial.IsRoot, hE, Polynomial.eval_map_algebraMap, Polynomial.expand_aeval]
    exact minpoly.aeval ℚ γ
  have hEder : ¬ (Polynomial.derivative E).IsRoot c := by
    rw [Polynomial.IsRoot, hE, Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
      Polynomial.derivative_expand, map_mul, Polynomial.expand_aeval]
    have h1 : Polynomial.aeval γ (Polynomial.derivative M) ≠ 0 :=
      hMirr.separable.aeval_derivative_ne_zero (minpoly.aeval ℚ γ)
    have h2 : Polynomial.aeval c ((p : Polynomial ℚ) * Polynomial.X ^ (p - 1)) ≠ 0 := by
      rw [map_mul, map_pow, Polynomial.aeval_X, map_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ hc.ne')
    exact mul_ne_zero h1 h2
  have hE1 : E.rootMultiplicity c = 1 := by
    have h1 : 0 < E.rootMultiplicity c := (Polynomial.rootMultiplicity_pos hEne).mpr hEroot
    have h2 : ¬ 1 < E.rootMultiplicity c := fun h =>
      hEder ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hEne).mp h).2
    omega
  have hmap : (facePoly q p F).map (algebraMap ℚ ℝ)
      = Polynomial.X ^ i0 * (E ^ n * (Polynomial.expand ℚ p B0).map (algebraMap ℚ ℝ)) := by
    rw [hR, hfac, hE]
    simp only [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hmapne : (facePoly q p F).map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hRne
  have hXroot : ¬ (Polynomial.X ^ i0 : Polynomial ℝ).IsRoot c := by
    simp [Polynomial.IsRoot, hc.ne']
  have hBroot : ¬ ((Polynomial.expand ℚ p B0).map (algebraMap ℚ ℝ)).IsRoot c := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.expand_aeval]
    exact hB0
  have hr : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c = n := by
    have hne := hmapne
    rw [hmap] at hne
    rw [hmap, Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_mul (right_ne_zero_of_mul hne),
      Polynomial.rootMultiplicity_eq_zero hXroot, Polynomial.rootMultiplicity_eq_zero hBroot,
      rootMultiplicity_pow_of_ne_zero hEne, hE1]
    ring
  have hn : 1 ≤ n := by
    rw [← hr]
    refine (Polynomial.rootMultiplicity_pos hmapne).mpr ?_
    rw [Polynomial.IsRoot, ← evalR₁_eq_eval_map]
    exact hroot
  rw [hr]
  -- coprimality
  have hM0 : M.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hγpos.ne'
  have hXM : IsCoprime (Polynomial.X : Polynomial ℚ) M := by
    refine (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr fun h => hM0 ?_
    exact Polynomial.X_dvd_iff.mp h
  have hMB : IsCoprime M B0 := hMirr.coprime_iff_not_dvd.mpr hndvd
  have hAX : IsCoprime (Polynomial.expand ℚ p (M ^ n)) (Polynomial.X ^ i0) := by
    have h1 : IsCoprime (Polynomial.X ^ p) (Polynomial.expand ℚ p M) := by
      have := isCoprime_expand p hXM
      rwa [Polynomial.expand_X] at this
    have h2 : IsCoprime (Polynomial.X : Polynomial ℚ) (Polynomial.expand ℚ p M) :=
      (IsCoprime.pow_left_iff hp).mp h1
    rw [map_pow]
    exact (h2.symm.pow_left).pow_right
  have hAB : IsCoprime (Polynomial.expand ℚ p (M ^ n)) (Polynomial.expand ℚ p B0) :=
    isCoprime_expand p hMB.pow_left
  have hfact : facePoly q p F =
      Polynomial.expand ℚ p (M ^ n) * (Polynomial.X ^ i0 * Polynomial.expand ℚ p B0) := by
    rw [hR, hfac, map_mul]
    ring
  have hAmonic : (Polynomial.expand ℚ p (M ^ n)).Monic := (hMmonic.pow n).expand hp
  have hAdeg : (Polynomial.expand ℚ p (M ^ n)).natDegree = p * M.natDegree * n := by
    rw [Polynomial.natDegree_expand, Polynomial.natDegree_pow]
    ring
  have hBval : evalR₁ (Polynomial.X ^ i0 * Polynomial.expand ℚ p B0) c ≠ 0 := by
    unfold evalR₁
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.expand_aeval]
    exact mul_ne_zero hci0 hB0
  refine ⟨hint, hn, hk, i0, R0, B0, hR, hR0c, hfac, hB0, hfact, hAmonic, hAdeg,
    hAX.mul_right hAB, hBval, ?_⟩
  have hBne : Polynomial.X ^ i0 * Polynomial.expand ℚ p B0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfact
    exact hRne hfact
  rw [← hAdeg]
  conv_rhs => rw [hfact]
  rw [Polynomial.natDegree_mul hAmonic.ne_zero hBne]
  exact Nat.le_add_right _ _

/-- A real polynomial that is nonnegative on the positive half-line has even multiplicity at
every positive point. -/
theorem even_rootMultiplicity_of_nonneg (R : Polynomial ℝ) {c : ℝ} (hc : 0 < c)
    (hR : ∀ z : ℝ, 0 < z → 0 ≤ R.eval z) : Even (R.rootMultiplicity c) := by
  by_cases h0 : R = 0
  · simp [h0]
  obtain ⟨g, hg, hndvd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 c
  have gc : g.eval c ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  set n := R.rootMultiplicity c with hn
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hval : ∀ z : ℝ, R.eval z = (z - c) ^ n * g.eval z := by
    intro z
    have := congrArg (Polynomial.eval z) hg
    simpa using this
  have hcont : Continuous fun z : ℝ => g.eval z * g.eval c :=
    g.continuous.mul continuous_const
  have hev : ∀ᶠ z in nhds c, 0 < g.eval z * g.eval c :=
    hcont.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr gc))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp hev
  set δ := min ε c / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε c
    rw [hδ]
    linarith
  have hδc : δ < c := by
    have := min_le_right ε c
    rw [hδ]
    linarith
  rcases lt_or_gt_of_ne gc with hneg | hpos
  · have h1 : 0 < g.eval (c + δ) * g.eval c :=
      H (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]; exact hδε)
    have h2 : g.eval (c + δ) < 0 := by nlinarith
    have h3 := hR (c + δ) (by linarith)
    rw [hval, add_sub_cancel_left] at h3
    have h4 : 0 < δ ^ n := pow_pos hδpos n
    nlinarith
  · have h1 : 0 < g.eval (c - δ) * g.eval c :=
      H (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδpos]
        exact hδε)
    have h2 : 0 < g.eval (c - δ) := by nlinarith
    have h3 := hR (c - δ) (by linarith)
    rw [hval, sub_sub_cancel_left] at h3
    have h4 : (-δ) ^ n < 0 := hodd.pow_neg (by linarith)
    nlinarith

theorem two_le_rootMultiplicity_of_nonneg {R : Polynomial ℝ} (hR0 : R ≠ 0) {c : ℝ} (hc : 0 < c)
    (hR : ∀ z : ℝ, 0 < z → 0 ≤ R.eval z) (hroot : R.IsRoot c) : 2 ≤ R.rootMultiplicity c := by
  have h1 : 0 < R.rootMultiplicity c := (Polynomial.rootMultiplicity_pos hR0).mpr hroot
  obtain ⟨t, ht⟩ := even_rootMultiplicity_of_nonneg R hc hR
  omega

end FueterPolya

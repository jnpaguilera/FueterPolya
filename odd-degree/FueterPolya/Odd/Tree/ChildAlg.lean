import FueterPolya.Odd.ChartOps
import FueterPolya.Odd.Face.Roots

/-!
# Weighted faces under the elementary charts

The effect of a shear, of the reflection and of the swap on weighted degrees, on face
polynomials and on the multiplicities of the roots of face polynomials.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-! ### The weighted scaling of a polynomial -/

/-- The substitution `(v, w) ↦ (z T ^ q, T ^ p)`, with values in polynomials in `T` over
polynomials in `z`. -/
def scalePoly (q p : ℕ) : Poly2 →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  aeval ![Polynomial.C Polynomial.X * Polynomial.X ^ q, Polynomial.X ^ p]

theorem scalePoly_coeff (q p : ℕ) (G : Poly2) (n : ℕ) :
    (scalePoly q p G).coeff n =
      ∑ m ∈ G.support.filter (fun m => q * m 0 + p * m 1 = n),
        Polynomial.monomial (m 0) (G.coeff m) := by
  have h : scalePoly q p G = ∑ m ∈ G.support,
      Polynomial.C (Polynomial.monomial (m 0) (G.coeff m)) * Polynomial.X ^ (q * m 0 + p * m 1) := by
    unfold scalePoly
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_eq, map_mul, map_pow]
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
    ring
  rw [h, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  exact if_congr eq_comm rfl rfl

theorem scalePoly_coeff_wdeg (q p : ℕ) (G : Poly2) :
    (scalePoly q p G).coeff (wdeg q p G) = facePoly q p G := by
  rw [scalePoly_coeff]
  rfl

theorem scalePoly_natDegree_le (q p : ℕ) (G : Poly2) :
    (scalePoly q p G).natDegree ≤ wdeg q p G := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [scalePoly_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  have := le_wdeg q p hm.1
  omega

theorem scalePoly_natDegree {q p : ℕ} (hp : 0 < p) (G : Poly2) :
    (scalePoly q p G).natDegree = wdeg q p G := by
  by_cases hG : G = 0
  · simp [hG]
  refine le_antisymm (scalePoly_natDegree_le q p G) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [scalePoly_coeff_wdeg]
  exact facePoly_ne_zero hp hG

theorem scalePoly_leadingCoeff {q p : ℕ} (hp : 0 < p) (G : Poly2) :
    (scalePoly q p G).leadingCoeff = facePoly q p G := by
  rw [Polynomial.leadingCoeff, scalePoly_natDegree hp, scalePoly_coeff_wdeg]

/-- Transport of the weighted degree and the face polynomial along a chart that acts on the
weighted scaling through an injective substitution in the face variable. -/
theorem wdeg_facePoly_of_scalePoly_map {q p : ℕ} (hp : 0 < p) (e : Chart)
    (f : Polynomial ℚ →+* Polynomial ℚ) (hf : Function.Injective f)
    (h : ∀ G : Poly2, scalePoly q p (e G) = (scalePoly q p G).map f) (G : Poly2) :
    wdeg q p (e G) = wdeg q p G ∧ facePoly q p (e G) = f (facePoly q p G) := by
  have h1 : wdeg q p (e G) = wdeg q p G := by
    rw [← scalePoly_natDegree hp, ← scalePoly_natDegree hp, h,
      Polynomial.natDegree_map_eq_of_injective hf]
  refine ⟨h1, ?_⟩
  rw [← scalePoly_coeff_wdeg, h1, h, Polynomial.coeff_map, scalePoly_coeff_wdeg]

/-! ### Root multiplicities -/

/-- The multiplicity of a rational root does not change over the reals. -/
theorem rootMultiplicity_map_real (R : Polynomial ℚ) (c : ℚ) :
    (R.map (algebraMap ℚ ℝ)).rootMultiplicity (c : ℝ) = R.rootMultiplicity c :=
  (Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective c).symm

theorem rootMultiplicity_facePoly_map_real (q' p' : ℕ) (G : Poly2) (c : ℚ) :
    ((facePoly q' p' G).map (algebraMap ℚ ℝ)).rootMultiplicity (c : ℝ)
      = (facePoly q' p' G).rootMultiplicity c :=
  rootMultiplicity_map_real _ c

theorem rootMultiplicity_eq_of_factor {R g : Polynomial ℚ} {a c : ℚ} {n : ℕ} (ha : a ≠ 0)
    (hg : g.eval c ≠ 0)
    (h : R = Polynomial.C a * ((Polynomial.X - Polynomial.C c) ^ n * g)) :
    R.rootMultiplicity c = n := by
  have hg0 : g ≠ 0 := fun h0 => hg (by simp [h0])
  have hne : (Polynomial.X - Polynomial.C c) ^ n * g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)) hg0
  rw [h, Polynomial.rootMultiplicity_C_mul ha, Polynomial.rootMultiplicity_mul hne,
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hg, add_zero]

theorem rootMultiplicity_zero_comp_neg_X (R : Polynomial ℚ) :
    (R.comp (-Polynomial.X)).rootMultiplicity 0 = R.rootMultiplicity 0 := by
  classical
  rw [← Polynomial.count_roots, Polynomial.roots_comp_neg_X, ← Polynomial.count_roots]
  have := Multiset.count_map_eq_count' (fun x : ℚ => -x) R.roots neg_injective 0
  simpa using this

theorem reflect_X_sub_C_pow (γ : ℚ) (n : ℕ) :
    Polynomial.reflect n ((Polynomial.X - Polynomial.C γ) ^ n)
      = (1 - Polynomial.C γ * Polynomial.X) ^ n := by
  have h1 : Polynomial.reflect 1 (Polynomial.X - Polynomial.C γ)
      = 1 - Polynomial.C γ * Polynomial.X := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reflect_add, Polynomial.reflect_one_X,
      Polynomial.reflect_C, Polynomial.C_neg]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.reflect_mul _ _
      ((Polynomial.natDegree_pow_le).trans (by
        rw [Polynomial.natDegree_X_sub_C, mul_one]))
      (Polynomial.natDegree_X_sub_C_le γ), ih, h1, pow_succ]

/-- Reflecting a polynomial inverts its nonzero roots, with multiplicities. -/
theorem rootMultiplicity_reflect {R : Polynomial ℚ} (hR : R ≠ 0) {D : ℕ} (hD : R.natDegree ≤ D)
    {γ : ℚ} (hγ : γ ≠ 0) :
    (Polynomial.reflect D R).rootMultiplicity γ⁻¹ = R.rootMultiplicity γ := by
  obtain ⟨g, hg, hndvd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR γ
  set ρ := R.rootMultiplicity γ with hρ
  have gγ : g.eval γ ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hg0 : g ≠ 0 := fun h0 => gγ (by simp [h0])
  have hdeg : R.natDegree = ρ + g.natDegree := by
    conv_lhs => rw [hg]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero γ)) hg0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hgD : g.natDegree ≤ D - ρ := by omega
  have hDρ : D = ρ + (D - ρ) := by omega
  have hrefl : Polynomial.reflect D R
      = (1 - Polynomial.C γ * Polynomial.X) ^ ρ * Polynomial.reflect (D - ρ) g := by
    conv_lhs => rw [hDρ, hg]
    rw [Polynomial.reflect_mul _ _
      ((Polynomial.natDegree_pow_le).trans (by
        rw [Polynomial.natDegree_X_sub_C, mul_one])) hgD, reflect_X_sub_C_pow]
  have hlin : (1 - Polynomial.C γ * Polynomial.X : Polynomial ℚ)
      = Polynomial.C (-γ) * (Polynomial.X - Polynomial.C γ⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hγ]
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hev : (Polynomial.reflect (D - ρ) g).eval γ⁻¹ ≠ 0 := by
    intro h0
    have : Invertible γ := invertibleOfNonzero hγ
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℚ) γ (D - ρ) g hgD
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, h0, zero_mul] at this
    exact gγ this.symm
  refine rootMultiplicity_eq_of_factor (a := (-γ) ^ ρ) (pow_ne_zero _ (neg_ne_zero.mpr hγ)) hev ?_
  rw [hrefl, hlin, mul_pow, Polynomial.C_pow]
  ring

/-! ### Shears -/

theorem scalePoly_shear (c : ℚ) (k : ℕ) (G : Poly2) :
    scalePoly k 1 (Chart.shear c k G)
      = (scalePoly k 1 G).map (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)) := by
  have h : ((scalePoly k 1 : Poly2 →ₐ[ℚ] Polynomial (Polynomial ℚ)) : Poly2 →+* _).comp
        ((Chart.shear c k : Poly2 ≃ₐ[ℚ] Poly2) : Poly2 →+* Poly2)
      = (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X + Polynomial.C c))).comp
        ((scalePoly k 1 : Poly2 →ₐ[ℚ] Polynomial (Polynomial ℚ)) : Poly2 →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : Chart.shear c k (C r) = C r := by
        rw [← MvPolynomial.algebraMap_eq]
        exact (Chart.shear c k).commutes r
      simp [this, scalePoly]
    · intro i
      fin_cases i
      · simp [scalePoly]
        ring
      · simp [scalePoly]
  exact congrArg (fun f : Poly2 →+* Polynomial (Polynomial ℚ) => f G) h

theorem compRingHom_X_add_C_injective (c : ℚ) :
    Function.Injective (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact Polynomial.comp_X_add_C_eq_zero_iff.mp ha

theorem compRingHom_neg_X_injective :
    Function.Injective (Polynomial.compRingHom (-Polynomial.X : Polynomial ℚ)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact Polynomial.comp_neg_X_eq_zero_iff.mp ha

/-- A shear is homogeneous for its own weights: the weighted degree is unchanged. -/
theorem wdeg_shear (c : ℚ) (k : ℕ) (G : Poly2) :
    wdeg k 1 (Chart.shear c k G) = wdeg k 1 G :=
  (wdeg_facePoly_of_scalePoly_map one_pos (Chart.shear c k) _
    (compRingHom_X_add_C_injective c) (scalePoly_shear c k) G).1

/-- A shear translates the face polynomial for its own weights. -/
theorem facePoly_shear (c : ℚ) (k : ℕ) (G : Poly2) :
    facePoly k 1 (Chart.shear c k G)
      = (facePoly k 1 G).comp (Polynomial.X + Polynomial.C c) :=
  (wdeg_facePoly_of_scalePoly_map one_pos (Chart.shear c k) _
    (compRingHom_X_add_C_injective c) (scalePoly_shear c k) G).2

theorem rootMultiplicity_facePoly_shear (c : ℚ) (k : ℕ) (G : Poly2) :
    (facePoly k 1 (Chart.shear c k G)).rootMultiplicity 0
      = (facePoly k 1 G).rootMultiplicity c := by
  rw [facePoly_shear, ← Polynomial.rootMultiplicity_eq_rootMultiplicity]

/-! ### The reflection -/

theorem scalePoly_reflect (q p : ℕ) (G : Poly2) :
    scalePoly q p (Chart.reflect G)
      = (scalePoly q p G).map (Polynomial.compRingHom (-Polynomial.X : Polynomial ℚ)) := by
  have h : ((scalePoly q p : Poly2 →ₐ[ℚ] Polynomial (Polynomial ℚ)) : Poly2 →+* _).comp
        ((Chart.reflect : Poly2 ≃ₐ[ℚ] Poly2) : Poly2 →+* Poly2)
      = (Polynomial.mapRingHom (Polynomial.compRingHom (-Polynomial.X : Polynomial ℚ))).comp
        ((scalePoly q p : Poly2 →ₐ[ℚ] Polynomial (Polynomial ℚ)) : Poly2 →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : Chart.reflect (C r) = C r := by
        rw [← MvPolynomial.algebraMap_eq]
        exact Chart.reflect.commutes r
      simp [this, scalePoly]
    · intro i
      fin_cases i
      · simp [scalePoly]
        ring
      · simp [scalePoly]
  exact congrArg (fun f : Poly2 →+* Polynomial (Polynomial ℚ) => f G) h

theorem wdeg_reflect {q p : ℕ} (hp : 0 < p) (G : Poly2) :
    wdeg q p (Chart.reflect G) = wdeg q p G :=
  (wdeg_facePoly_of_scalePoly_map hp Chart.reflect _
    compRingHom_neg_X_injective (scalePoly_reflect q p) G).1

theorem facePoly_reflect {q p : ℕ} (hp : 0 < p) (G : Poly2) :
    facePoly q p (Chart.reflect G) = (facePoly q p G).comp (-Polynomial.X) :=
  (wdeg_facePoly_of_scalePoly_map hp Chart.reflect _
    compRingHom_neg_X_injective (scalePoly_reflect q p) G).2

theorem rootMultiplicity_facePoly_reflect {q p : ℕ} (hp : 0 < p) (G : Poly2) :
    (facePoly q p (Chart.reflect G)).rootMultiplicity 0 = (facePoly q p G).rootMultiplicity 0 := by
  rw [facePoly_reflect hp, rootMultiplicity_zero_comp_neg_X]

theorem totalDegree_reflect (G : Poly2) : (Chart.reflect G).totalDegree = G.totalDegree := by
  rw [← wdeg_one_one, ← wdeg_one_one, wdeg_reflect one_pos]

/-! ### The swap -/

theorem swap_eq_rename (G : Poly2) : Chart.swap G = rename (Equiv.swap (0 : Fin 2) 1) G := by
  have h : ((Chart.swap : Poly2 ≃ₐ[ℚ] Poly2) : Poly2 →ₐ[ℚ] Poly2)
      = rename (Equiv.swap (0 : Fin 2) 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact DFunLike.congr_fun h G

theorem swap_swap (G : Poly2) : Chart.swap (Chart.swap G) = G := by
  have h : ((Chart.swap : Poly2 ≃ₐ[ℚ] Poly2) : Poly2 →ₐ[ℚ] Poly2).comp
      ((Chart.swap : Poly2 ≃ₐ[ℚ] Poly2) : Poly2 →ₐ[ℚ] Poly2) = AlgHom.id ℚ Poly2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact DFunLike.congr_fun h G

/-- The exponent vector with its two entries exchanged. -/
def swapExp (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ := m.mapDomain (Equiv.swap (0 : Fin 2) 1)

@[simp] theorem swapExp_zero (m : Fin 2 →₀ ℕ) : swapExp m 0 = m 1 := by
  simp [swapExp, Finsupp.mapDomain_equiv_apply]

@[simp] theorem swapExp_one (m : Fin 2 →₀ ℕ) : swapExp m 1 = m 0 := by
  simp [swapExp, Finsupp.mapDomain_equiv_apply]

@[simp] theorem swapExp_swapExp (m : Fin 2 →₀ ℕ) : swapExp (swapExp m) = m :=
  fin2_ext (by simp) (by simp)

theorem coeff_swap (G : Poly2) (m : Fin 2 →₀ ℕ) :
    (Chart.swap G).coeff m = G.coeff (swapExp m) := by
  conv_lhs => rw [← swapExp_swapExp m, swap_eq_rename]
  exact coeff_rename_mapDomain _ (Equiv.injective _) G (swapExp m)

theorem wdeg_swap_le (p q : ℕ) (G : Poly2) : wdeg p q (Chart.swap G) ≤ wdeg q p G := by
  unfold wdeg
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_swap] at hm
  have := le_wdeg q p (MvPolynomial.mem_support_iff.mpr hm)
  simp only [swapExp_zero, swapExp_one] at this
  unfold wdeg at this
  omega

/-- The swap exchanges the two weights. -/
theorem wdeg_swap (p q : ℕ) (G : Poly2) : wdeg p q (Chart.swap G) = wdeg q p G := by
  refine le_antisymm (wdeg_swap_le p q G) ?_
  have := wdeg_swap_le q p (Chart.swap G)
  rwa [swap_swap] at this

/-- The exponent vector `(i, j)`. -/
def expPair (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem expPair_zero (i j : ℕ) : expPair i j 0 = i := by simp [expPair]

@[simp] theorem expPair_one (i j : ℕ) : expPair i j 1 = j := by simp [expPair]

/-- The face polynomials of a polynomial and of its swap list the same coefficients in opposite
orders. -/
theorem facePoly_swap_coeff {p' : ℕ} (hp : 0 < p') (G : Poly2) (j : ℕ) :
    (facePoly p' 1 (Chart.swap G)).coeff j =
      if p' * j ≤ wdeg 1 p' G then (facePoly 1 p' G).coeff (wdeg 1 p' G - p' * j) else 0 := by
  have hW : wdeg p' 1 (Chart.swap G) = wdeg 1 p' G := wdeg_swap p' 1 G
  split_ifs with hj
  · have h1 := facePoly_coeff_of_face (q := p') (p := 1) one_pos (Chart.swap G)
      (expPair j (wdeg 1 p' G - p' * j)) (by rw [hW]; simp; omega)
    have h2 := facePoly_coeff_of_face (q := 1) (p := p') hp G
      (expPair (wdeg 1 p' G - p' * j) j) (by simp; omega)
    simp only [expPair_zero] at h1 h2
    rw [h1, h2, coeff_swap]
    congr 1
    exact fin2_ext (by simp) (by simp)
  · by_contra hne
    obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hne
    rw [hW, hm0] at hmw
    omega

/-- If the face polynomial for weights `(1, p')` is `X ^ i0` times the expansion of `R0`, the
face polynomial of the swap for weights `(p', 1)` is a reflection of `R0`. -/
theorem facePoly_swap_eq_reflect {p' : ℕ} (hp : 0 < p') {G : Poly2} {i0 : ℕ}
    {R0 : Polynomial ℚ} (hR0 : R0 ≠ 0)
    (hface : facePoly 1 p' G = Polynomial.X ^ i0 * Polynomial.expand ℚ p' R0) :
    ∃ D : ℕ, R0.natDegree ≤ D ∧ wdeg 1 p' G = i0 + p' * D ∧
      facePoly p' 1 (Chart.swap G) = Polynomial.reflect D R0 := by
  have hc : (facePoly 1 p' G).coeff (i0 + p' * R0.natDegree) ≠ 0 := by
    rw [hface, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, Polynomial.coeff_expand_mul' hp]
    exact Polynomial.leadingCoeff_ne_zero.mpr hR0
  obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hc
  have hWeq : wdeg 1 p' G = i0 + p' * (R0.natDegree + m 1) := by
    rw [← hmw, hm0]
    ring
  refine ⟨R0.natDegree + m 1, Nat.le_add_right _ _, hWeq, ?_⟩
  set D := R0.natDegree + m 1 with hD
  ext j
  rw [facePoly_swap_coeff hp, Polynomial.coeff_reflect, hface]
  by_cases hjD : j ≤ D
  · have h1 : p' * j ≤ p' * D := Nat.mul_le_mul_left _ hjD
    have h2 : wdeg 1 p' G - p' * j = i0 + p' * (D - j) := by
      rw [hWeq, Nat.mul_sub]
      omega
    rw [ite_eq_left (by omega), h2, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, Polynomial.coeff_expand_mul' hp, Polynomial.revAt_le hjD]
  · have hlt : D < j := by omega
    have h1 : p' * D < p' * j := Nat.mul_lt_mul_of_pos_left hlt hp
    have hR : R0.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.revAt_eq_self_of_lt hlt, hR]
    split_ifs with h
    · rw [Polynomial.coeff_X_pow_mul']
      split_ifs with h'
      · omega
      · rfl
    · rfl

/-- A nonzero rational root `γ` of the reduced face polynomial for weights `(1, p')` gives the
root `γ⁻¹` of the face polynomial of the swap for weights `(p', 1)`, with the same
multiplicity. -/
theorem rootMultiplicity_facePoly_swap {p' : ℕ} (hp : 0 < p') {G : Poly2} {i0 : ℕ}
    {R0 : Polynomial ℚ}
    (hface : facePoly 1 p' G = Polynomial.X ^ i0 * Polynomial.expand ℚ p' R0)
    {γ : ℚ} (hγ : γ ≠ 0) :
    (facePoly p' 1 (Chart.swap G)).rootMultiplicity γ⁻¹ = R0.rootMultiplicity γ := by
  by_cases hR0 : R0 = 0
  · have hG : G = 0 := by
      by_contra hG
      exact facePoly_ne_zero hp hG (by rw [hface, hR0]; simp)
    simp [hG, hR0]
  obtain ⟨D, hD, -, hrefl⟩ := facePoly_swap_eq_reflect hp hR0 hface
  rw [hrefl, rootMultiplicity_reflect hR0 hD hγ]

end FueterPolya

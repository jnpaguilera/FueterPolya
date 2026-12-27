import FueterPolya.Odd.Tree.ChildAlg

/-!
# Face polynomials of a swapped polynomial

Exchanging the two variables turns the face polynomial for weights `(q, p)` into the face
polynomial for weights `(p, q)` with the coefficients listed in the opposite order.  Positive
real roots correspond under `c ↦ c ^ (-p / q)`, with equal multiplicities and equal degrees of
the associated algebraic numbers.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-! ### Reflection and expansion over a field -/

section Field

variable {K : Type*} [Field K]

theorem rootMultiplicity_eq_of_factor' {R g : Polynomial K} {a c : K} {n : ℕ} (ha : a ≠ 0)
    (hg : g.eval c ≠ 0)
    (h : R = Polynomial.C a * ((Polynomial.X - Polynomial.C c) ^ n * g)) :
    R.rootMultiplicity c = n := by
  have hg0 : g ≠ 0 := fun h0 => hg (by simp [h0])
  have hne : (Polynomial.X - Polynomial.C c) ^ n * g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)) hg0
  rw [h, Polynomial.rootMultiplicity_C_mul ha, Polynomial.rootMultiplicity_mul hne,
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hg, add_zero]

theorem reflect_X_sub_C_pow' (γ : K) (n : ℕ) :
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

/-- Reflecting a polynomial over a field inverts its nonzero roots, with multiplicities. -/
theorem rootMultiplicity_reflect' {R : Polynomial K} (hR : R ≠ 0) {D : ℕ}
    (hD : R.natDegree ≤ D) {γ : K} (hγ : γ ≠ 0) :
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
        rw [Polynomial.natDegree_X_sub_C, mul_one])) hgD, reflect_X_sub_C_pow']
  have hlin : (1 - Polynomial.C γ * Polynomial.X : Polynomial K)
      = Polynomial.C (-γ) * (Polynomial.X - Polynomial.C γ⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hγ]
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hev : (Polynomial.reflect (D - ρ) g).eval γ⁻¹ ≠ 0 := by
    intro h0
    have : Invertible γ := invertibleOfNonzero hγ
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id K) γ (D - ρ) g hgD
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, h0, zero_mul] at this
    exact gγ this.symm
  refine rootMultiplicity_eq_of_factor' (a := (-γ) ^ ρ) (pow_ne_zero _ (neg_ne_zero.mpr hγ))
    hev ?_
  rw [hrefl, hlin, mul_pow, Polynomial.C_pow, mul_assoc]

end Field

/-- The multiplicity of a nonzero real root `b` of the expansion of `R` by `p` is the
multiplicity of `b ^ p` in `R`. -/
theorem rootMultiplicity_expand_real {p : ℕ} (hp : 0 < p) (R : Polynomial ℝ) {b : ℝ}
    (hb : b ≠ 0) :
    (Polynomial.expand ℝ p R).rootMultiplicity b = R.rootMultiplicity (b ^ p) := by
  by_cases hR : R = 0
  · simp [hR]
  obtain ⟨g, hg, hndvd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR (b ^ p)
  set n := R.rootMultiplicity (b ^ p) with hn
  have gb : g.eval (b ^ p) ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hE : Polynomial.expand ℝ p R
      = (Polynomial.X ^ p - Polynomial.C (b ^ p)) ^ n * Polynomial.expand ℝ p g := by
    conv_lhs => rw [hg]
    simp
  have hQ0 : (Polynomial.X ^ p - Polynomial.C (b ^ p) : Polynomial ℝ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hp _
  have hroot : (Polynomial.X ^ p - Polynomial.C (b ^ p) : Polynomial ℝ).IsRoot b := by
    simp [Polynomial.IsRoot]
  have hder : ¬ (Polynomial.derivative
      (Polynomial.X ^ p - Polynomial.C (b ^ p) : Polynomial ℝ)).IsRoot b := by
    simp only [Polynomial.IsRoot, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simpa using mul_ne_zero this (pow_ne_zero (p - 1) hb)
  have h1 : (Polynomial.X ^ p - Polynomial.C (b ^ p) : Polynomial ℝ).rootMultiplicity b = 1 := by
    have hpos := (Polynomial.rootMultiplicity_pos hQ0).mpr hroot
    have hle : ¬ 1 < (Polynomial.X ^ p - Polynomial.C (b ^ p) :
        Polynomial ℝ).rootMultiplicity b := by
      rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hQ0]
      exact fun h => hder h.2
    omega
  have hgE : (Polynomial.expand ℝ p g).eval b ≠ 0 := by
    rw [Polynomial.expand_eval]
    exact gb
  have hgE0 : Polynomial.expand ℝ p g ≠ 0 := fun h0 => hgE (by simp [h0])
  rw [hE, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQ0) hgE0),
    rootMultiplicity_pow_of_ne_zero hQ0, h1, Polynomial.rootMultiplicity_eq_zero hgE]
  omega

/-! ### Coefficients of the swapped face polynomial -/

theorem facePoly_swap_coeff_gen {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (G : Poly2) {i j : ℕ}
    (h : q * i + p * j = wdeg q p G) :
    (facePoly p q (Chart.swap G)).coeff j = (facePoly q p G).coeff i := by
  have h1 := facePoly_coeff_of_face (q := p) (p := q) hq (Chart.swap G) (expPair j i)
    (by rw [wdeg_swap]; simp; omega)
  have h2 := facePoly_coeff_of_face (q := q) (p := p) hp G (expPair i j) (by simp; omega)
  simp only [expPair_zero] at h1 h2
  rw [h1, h2, coeff_swap]
  congr 1
  exact fin2_ext (by simp) (by simp)

/-- After expansion, the face polynomial of the swap is the reflection of the face polynomial. -/
theorem expand_facePoly_swap {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (G : Poly2) :
    Polynomial.expand ℚ p (facePoly p q (Chart.swap G))
      = Polynomial.reflect (wdeg q p G) (Polynomial.expand ℚ q (facePoly q p G)) := by
  have hS : ∀ j, (facePoly p q (Chart.swap G)).coeff j ≠ 0 →
      ∃ i, q * i + p * j = wdeg q p G := by
    intro j hj
    obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hj
    rw [wdeg_swap, hm0] at hmw
    exact ⟨m 1, by omega⟩
  have hR : ∀ i, (facePoly q p G).coeff i ≠ 0 → ∃ j, q * i + p * j = wdeg q p G := by
    intro i hi
    obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hi
    rw [hm0] at hmw
    exact ⟨m 1, hmw⟩
  ext n
  rw [Polynomial.coeff_reflect, Polynomial.coeff_expand hp, Polynomial.coeff_expand hq]
  by_cases hn : n ≤ wdeg q p G
  · rw [Polynomial.revAt_le hn]
    by_cases h1 : p ∣ n
    · obtain ⟨j, rfl⟩ := h1
      rw [ite_eq_left (dvd_mul_right p j), Nat.mul_div_cancel_left _ hp]
      by_cases h2 : q ∣ wdeg q p G - p * j
      · obtain ⟨i, hi⟩ := h2
        rw [ite_eq_left ⟨i, hi⟩, hi, Nat.mul_div_cancel_left _ hq]
        exact facePoly_swap_coeff_gen hq hp G (by omega)
      · rw [ite_eq_right h2]
        by_contra hne
        obtain ⟨i, hi⟩ := hS j hne
        exact h2 ⟨i, by omega⟩
    · rw [ite_eq_right h1]
      by_cases h2 : q ∣ wdeg q p G - n
      · obtain ⟨i, hi⟩ := h2
        rw [ite_eq_left ⟨i, hi⟩, hi, Nat.mul_div_cancel_left _ hq]
        by_contra hne
        obtain ⟨j, hj⟩ := hR i (Ne.symm hne)
        exact h1 ⟨j, by omega⟩
      · rw [ite_eq_right h2]
  · have hlt : wdeg q p G < n := by omega
    rw [Polynomial.revAt_eq_self_of_lt hlt]
    have hL : (if p ∣ n then (facePoly p q (Chart.swap G)).coeff (n / p) else 0) = 0 := by
      split_ifs with h1
      · obtain ⟨j, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left _ hp]
        by_contra hne
        obtain ⟨i, hi⟩ := hS j hne
        omega
      · rfl
    have hRr : (if q ∣ n then (facePoly q p G).coeff (n / q) else 0) = 0 := by
      split_ifs with h1
      · obtain ⟨i, rfl⟩ := h1
        rw [Nat.mul_div_cancel_left _ hq]
        by_contra hne
        obtain ⟨j, hj⟩ := hR i hne
        omega
      · rfl
    rw [hL, hRr]

/-! ### Roots of the swapped face polynomial -/

/-- A positive real number `c` and `c ^ (-p / q)` have the same multiplicity as roots of the
face polynomial for weights `(q, p)` and of the face polynomial of the swap for weights
`(p, q)`. -/
theorem rootMultiplicity_facePoly_swap_real {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {G : Poly2}
    (hG : G ≠ 0) {c : ℝ} (hc : 0 < c) :
    ((facePoly p q (Chart.swap G)).map (algebraMap ℚ ℝ)).rootMultiplicity (c ^ (-(p : ℝ) / q))
      = ((facePoly q p G).map (algebraMap ℚ ℝ)).rootMultiplicity c := by
  set d : ℝ := c ^ ((q : ℝ)⁻¹) with hd
  have hdpos : 0 < d := Real.rpow_pos_of_pos hc _
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdq : d ^ q = c := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, inv_mul_cancel₀ hqR, Real.rpow_one]
  have hy : c ^ (-(p : ℝ) / q) = d⁻¹ ^ p := by
    rw [hd, ← Real.rpow_neg hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    field_simp
  have hR0 : facePoly q p G ≠ 0 := facePoly_ne_zero hp hG
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  have hRm0 : (facePoly q p G).map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hR0
  have hE0 : Polynomial.expand ℝ q ((facePoly q p G).map (algebraMap ℚ ℝ)) ≠ 0 := by
    intro h0
    apply hRm0
    exact Polynomial.expand_injective hq (by rw [h0, map_zero])
  have hdeg : (Polynomial.expand ℝ q ((facePoly q p G).map (algebraMap ℚ ℝ))).natDegree
      ≤ wdeg q p G := by
    rw [Polynomial.natDegree_expand, Polynomial.natDegree_map_eq_of_injective hinj]
    have hlc : (facePoly q p G).coeff (facePoly q p G).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hR0
    obtain ⟨m, -, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hlc
    rw [hm0] at hmw
    rw [← hmw, mul_comm]
    exact Nat.le_add_right _ _
  have hmapE := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (expand_facePoly_swap hq hp G)
  rw [Polynomial.map_expand, ← Polynomial.reflect_map, Polynomial.map_expand] at hmapE
  rw [hy, ← rootMultiplicity_expand_real hp _ (inv_ne_zero hdpos.ne'), hmapE,
    rootMultiplicity_reflect' hE0 hdeg hdpos.ne', rootMultiplicity_expand_real hq _ hdpos.ne',
    hdq]

/-- The minimal polynomials of an algebraic number and of its inverse have the same degree. -/
theorem natDegree_minpoly_inv {x : ℝ} (hx : IsIntegral ℚ x) :
    (minpoly ℚ x⁻¹).natDegree = (minpoly ℚ x).natDegree := by
  have hx' : IsIntegral ℚ x⁻¹ := by
    rw [← isAlgebraic_iff_isIntegral] at hx ⊢
    exact IsAlgebraic.inv_iff.mpr hx
  rw [← IntermediateField.adjoin.finrank hx, ← IntermediateField.adjoin.finrank hx']
  have heq : IntermediateField.adjoin ℚ {x⁻¹} = IntermediateField.adjoin ℚ {x} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ x)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self ℚ x⁻¹)
      rwa [inv_inv] at this
  rw [heq]

theorem rpow_neg_div_pow {q p : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) :
    (c ^ (-(p : ℝ) / q)) ^ q = (c ^ p)⁻¹ := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c p,
    ← Real.rpow_neg hc.le]
  congr 1
  field_simp

end FueterPolya

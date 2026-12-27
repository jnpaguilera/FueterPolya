import FueterPolya.DegreeFive.Coeffs
import FueterPolya.Affine

/-!
# From a bivariate polynomial to a coefficient table in an integer chart

A rational polynomial `Q` of total degree at most five is rewritten in the coordinates `(n, u)`
of an integer-linear chart `(x, y) = (p n + r u, q n + s u)` as a coefficient table.  When the
chart is unimodular and maps a cone into the quadrant, the table inherits the admissibility
package from the natural-valuedness and injectivity of `Q`.  The top homogeneous form is tracked
through changes of chart, and it is shown to be nonzero when `Q` has total degree exactly five.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

/-! ## Reading off the coefficient table -/

/-- The exponent vector of `n ^ j * u ^ i`. -/
def expo (j i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 i

theorem expo_apply_zero (j i : ℕ) : expo j i 0 = j := by simp [expo]

theorem expo_apply_one (j i : ℕ) : expo j i 1 = i := by simp [expo]

theorem expo_eq (m : Fin 2 →₀ ℕ) : expo (m 0) (m 1) = m := by
  ext k
  fin_cases k <;> simp [expo]

theorem degree_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

/-- Exponent vectors in the support of a polynomial of total degree at most `d` have weight at
most `d`. -/
theorem weight_le_of_mem_support (P : MvPolynomial (Fin 2) ℚ) (d : ℕ) (h : P.totalDegree ≤ d)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) : m 0 + m 1 ≤ d := by
  rw [← degree_eq]
  exact (MvPolynomial.le_totalDegree hm).trans h

/-- A polynomial of total degree at most five evaluates as its table of coefficients. -/
theorem eval_eq_pvalQ (P : MvPolynomial (Fin 2) ℚ) (h : P.totalDegree ≤ 5) (n u : ℚ) :
    MvPolynomial.eval ![n, u] P = pvalQ (fun j i => P.coeff (expo j i)) n u := by
  rw [MvPolynomial.eval_eq', pvalQ, Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => expo x.1 x.2) ?_ ?_ ?_ ?_
  · intro x _ hx
    rw [MvPolynomial.mem_support_iff]
    intro h0
    exact hx (by rw [h0]; ring)
  · rintro ⟨j, i⟩ _ _ ⟨j', i'⟩ _ _ hEq
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) hEq
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) hEq
    simp only [expo_apply_zero, expo_apply_one] at h0 h1
    subst h0 h1
    rfl
  · intro m hm hne
    have hw := weight_le_of_mem_support P 5 h m hm
    refine ⟨⟨m 0, m 1⟩, ?_, ?_, expo_eq m⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rw [Fin.prod_univ_two] at hne
      simpa [expo_eq, mul_assoc] using hne
  · rintro ⟨j, i⟩ _ _
    rw [Fin.prod_univ_two]
    simp [expo_apply_zero, expo_apply_one, mul_assoc]

/-! ## Linear substitution -/

/-- The polynomial obtained from `Q` by the linear substitution with matrix entries
`p, q, r, s`. -/
def subst (Q : MvPolynomial (Fin 2) ℚ) (p q r s : ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval
    ![MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C r * MvPolynomial.X 1,
      MvPolynomial.C q * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1] Q

theorem eval_subst (Q : MvPolynomial (Fin 2) ℚ) (p q r s n u : ℚ) :
    MvPolynomial.eval ![n, u] (subst Q p q r s)
      = MvPolynomial.eval ![p * n + r * u, q * n + s * u] Q := by
  unfold subst
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]
    fin_cases k <;> simp

theorem totalDegree_lin_le (c d : ℚ) :
    (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

theorem totalDegree_subst_le (Q : MvPolynomial (Fin 2) ℚ) (d : ℕ) (hd : Q.totalDegree ≤ d)
    (p q r s : ℚ) : (subst Q p q r s).totalDegree ≤ d := by
  unfold subst
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  have hw := weight_le_of_mem_support Q d hd m hm
  rw [Fin.prod_univ_two]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) (Q.coeff m)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 := (MvPolynomial.totalDegree_pow
    (MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C r * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ) (m 0)).trans
    (Nat.mul_le_mul_left _ (totalDegree_lin_le p r))
  have h1 := (MvPolynomial.totalDegree_pow
    (MvPolynomial.C q * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ) (m 1)).trans
    (Nat.mul_le_mul_left _ (totalDegree_lin_le q s))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  omega

/-- In any integer-linear chart a polynomial of total degree at most five is given by a
coefficient table. -/
theorem exists_coeffs (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree ≤ 5) (p q r s : ℤ) :
    ∃ a : Coeffs, ∀ n u : ℚ,
      MvPolynomial.eval ![(p : ℚ) * n + r * u, (q : ℚ) * n + s * u] Q = pvalQ a n u :=
  ⟨fun j i => (subst Q p q r s).coeff (expo j i), fun n u => by
    rw [← eval_subst, eval_eq_pvalQ _ (totalDegree_subst_le Q 5 hd _ _ _ _)]⟩

/-! ## Admissibility in a unimodular chart -/

section Chart

variable (Q : MvPolynomial (Fin 2) ℚ) (p q r s : ℤ) (a : Coeffs)

/-- A lattice point whose chart image lies in the quadrant: the table value there is the value
of `Q` at a quadrant point. -/
theorem exists_quadrant_point
    (ha : ∀ n u : ℚ,
      MvPolynomial.eval ![(p : ℚ) * n + r * u, (q : ℚ) * n + s * u] Q = pvalQ a n u)
    (z : ℤ × ℤ) (hz : 0 ≤ p * z.1 + r * z.2 ∧ 0 ≤ q * z.1 + s * z.2) :
    ∃ x y : ℕ, (x : ℤ) = p * z.1 + r * z.2 ∧ (y : ℤ) = q * z.1 + s * z.2 ∧
      pvalQ a z.1 z.2 = MvPolynomial.eval (pt ℚ x y) Q := by
  refine ⟨(p * z.1 + r * z.2).toNat, (q * z.1 + s * z.2).toNat, Int.toNat_of_nonneg hz.1,
    Int.toNat_of_nonneg hz.2, ?_⟩
  rw [← ha, pt]
  have h1 : (((p * z.1 + r * z.2).toNat : ℕ) : ℚ) = (p : ℚ) * z.1 + r * z.2 := by
    have := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hz.1)
    push_cast at this
    exact this
  have h2 : (((q * z.1 + s * z.2).toNat : ℕ) : ℚ) = (q : ℚ) * z.1 + s * z.2 := by
    have := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hz.2)
    push_cast at this
    exact this
  rw [h1, h2]

theorem pv_eq_cast (z : ℤ × ℤ) : pv a z = ((pvalQ a z.1 z.2 : ℚ) : ℝ) := by
  rw [← pval_ratCast, pv]
  push_cast
  rfl

/-- A unimodular chart which maps a cone into the quadrant transports natural-valuedness and
injectivity of `Q` to the admissibility package of its coefficient table. -/
theorem adm_of_chart (Q : MvPolynomial (Fin 2) ℚ) (hN : NatValued Q) (hI : InjOnQuadrant Q)
    (p q r s : ℤ) (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (a : Coeffs)
    (ha : ∀ n u : ℚ,
      MvPolynomial.eval ![(p : ℚ) * n + r * u, (q : ℚ) * n + s * u] Q = pvalQ a n u)
    (s₀ δ₀ : ℝ) (os : Bool) (hδ : 0 < δ₀)
    (hquad : ∀ z ∈ cone s₀ δ₀ os, 0 ≤ p * z.1 + r * z.2 ∧ 0 ≤ q * z.1 + s * z.2) :
    Adm a s₀ δ₀ os := by
  have hdet0 : p * s - q * r ≠ 0 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  have hdetQ : ((p : ℚ) * s - q * r) ≠ 0 := by exact_mod_cast hdet0
  refine ⟨hδ, fun z hz => ?_, fun z hz z' hz' hEq => ?_, fun A B hAB hev => ?_⟩
  · obtain ⟨x, y, -, -, hxy⟩ := exists_quadrant_point Q p q r s a ha z (hquad z hz)
    obtain ⟨m, hm⟩ := hN x y
    rw [pv_eq_cast, hxy, hm]
    positivity
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_quadrant_point Q p q r s a ha z (hquad z hz)
    obtain ⟨x', y', hx', hy', hxy'⟩ := exists_quadrant_point Q p q r s a ha z' (hquad z' hz')
    rw [pv_eq_cast, pv_eq_cast] at hEq
    have hE : pvalQ a z.1 z.2 = pvalQ a z'.1 z'.2 := Rat.cast_injective hEq
    rw [hxy, hxy'] at hE
    obtain ⟨rfl, rfl⟩ := hI x y x' y' hE
    have e1 : p * z.1 + r * z.2 = p * z'.1 + r * z'.2 := hx.symm.trans hx'
    have e2 : q * z.1 + s * z.2 = q * z'.1 + s * z'.2 := hy.symm.trans hy'
    have k1 : (p * s - q * r) * (z.1 - z'.1) = 0 := by linear_combination s * e1 - r * e2
    have k2 : (p * s - q * r) * (z.2 - z'.2) = 0 := by linear_combination p * e2 - q * e1
    have l1 := (mul_eq_zero.1 k1).resolve_left hdet0
    have l2 := (mul_eq_zero.1 k2).resolve_left hdet0
    exact Prod.ext (by omega) (by omega)
  · set A' : ℚ[X] := C (p : ℚ) * A + C (r : ℚ) * B with hA'
    set B' : ℚ[X] := C (q : ℚ) * A + C (s : ℚ) * B with hB'
    have hAB' : ¬(A'.natDegree = 0 ∧ B'.natDegree = 0) := by
      rintro ⟨h1, h2⟩
      apply hAB
      have eA : C ((p : ℚ) * s - q * r) * A = C (s : ℚ) * A' - C (r : ℚ) * B' := by
        rw [hA', hB']; simp only [C_sub, C_mul]; ring
      have eB : C ((p : ℚ) * s - q * r) * B = C (p : ℚ) * B' - C (q : ℚ) * A' := by
        rw [hA', hB']; simp only [C_sub, C_mul]; ring
      have bd : ∀ c d : ℚ, (C c * A' - C d * B').natDegree = 0 ∧
          (C c * B' - C d * A').natDegree = 0 := by
        intro c d
        have i1 := natDegree_C_mul_le c A'
        have i2 := natDegree_C_mul_le d B'
        have i3 := natDegree_C_mul_le c B'
        have i4 := natDegree_C_mul_le d A'
        have j1 := natDegree_sub_le (C c * A') (C d * B')
        have j2 := natDegree_sub_le (C c * B') (C d * A')
        constructor
        · have := j1.trans (max_le (i1.trans h1.le) (i2.trans h2.le)); omega
        · have := j2.trans (max_le (i3.trans h2.le) (i4.trans h1.le)); omega
      constructor
      · rw [← natDegree_C_mul hdetQ, eA]; exact (bd _ _).1
      · rw [← natDegree_C_mul hdetQ, eB]; exact (bd _ _).2
    have hev' : ∀ᶠ t : ℕ in Filter.atTop, ∃ x y : ℕ,
        A'.eval (t : ℚ) = x ∧ B'.eval (t : ℚ) = y := by
      filter_upwards [hev] with t ht
      obtain ⟨z, hz, hAz, hBz⟩ := ht
      obtain ⟨hx, hy⟩ := hquad z hz
      refine ⟨(p * z.1 + r * z.2).toNat, (q * z.1 + s * z.2).toNat, ?_, ?_⟩
      · have := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hx)
        push_cast at this
        rw [this, hA']
        simp [hAz, hBz]
      · have := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hy)
        push_cast at this
        rw [this, hB']
        simp [hAz, hBz]
    have hcomp : MvPolynomial.aeval ![A', B'] Q = pcomp a A B := by
      refine Polynomial.funext fun t => ?_
      rw [eval_aeval_pair, eval_pcomp, ← ha, hA', hB']
      simp
    rw [← hcomp]
    exact two_le_natDegree_aeval Q hN hI A' B' hAB' hev'

end Chart

/-! ## The top form -/

/-- The homogeneous part of degree five of a coefficient table. -/
def top (a : Coeffs) (n u : ℚ) : ℚ := ∑ i ∈ range 6, a (5 - i) i * n ^ (5 - i) * u ^ i

theorem top_eq_form (a : Coeffs) (s : ℚ) : top a 1 s = (form a 5).eval s := by
  simp [top, form, eval_finsetSum]

theorem top_smul (a : Coeffs) (c n u : ℚ) : top a (c * n) (c * u) = c ^ 5 * top a n u := by
  simp only [top, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The top form is the coefficient of `X ^ 5` along a line through the origin. -/
theorem coeff_pcomp_line (a : Coeffs) (α β : ℚ) :
    (pcomp a (C α * X ^ 1) (C β * X ^ 1)).coeff 5 = top a α β := by
  rw [pcomp_monomial]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  simp only [top, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem top_transfer (a a' : Coeffs) (p q r s : ℤ)
    (h : ∀ n u : ℚ, pvalQ a' n u = pvalQ a ((p : ℚ) * n + r * u) ((q : ℚ) * n + s * u)) :
    ∀ n u : ℚ, top a' n u = top a ((p : ℚ) * n + r * u) ((q : ℚ) * n + s * u) := by
  intro n u
  have hpoly : pcomp a' (C n * X ^ 1) (C u * X ^ 1)
      = pcomp a (C ((p : ℚ) * n + r * u) * X ^ 1) (C ((q : ℚ) * n + s * u) * X ^ 1) := by
    refine Polynomial.funext fun t => ?_
    rw [eval_pcomp, eval_pcomp]
    simp only [eval_mul, eval_C, eval_X, pow_one]
    rw [h]
    congr 1 <;> ring
  rw [← coeff_pcomp_line, ← coeff_pcomp_line, hpoly]

theorem coeff_form_five (a : Coeffs) (k : ℕ) (hk : k ≤ 5) :
    (form a 5).coeff k = a (5 - k) k := by
  simp only [form, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hk'
    exact absurd (Finset.mem_range.2 (by omega)) hk'

/-- For a polynomial of total degree exactly five, the top form of the table in any unimodular
chart is not the zero polynomial. -/
theorem form5_ne_zero (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree = 5)
    (p q r s : ℤ) (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (a : Coeffs)
    (ha : ∀ n u : ℚ,
      MvPolynomial.eval ![(p : ℚ) * n + r * u, (q : ℚ) * n + s * u] Q = pvalQ a n u) :
    form a 5 ≠ 0 := by
  set a₀ : Coeffs := fun j i => Q.coeff (expo j i) with ha₀
  have h₀ : ∀ n u : ℚ, MvPolynomial.eval ![n, u] Q = pvalQ a₀ n u :=
    fun n u => eval_eq_pvalQ Q hd.le n u
  -- the top form in the identity chart is nonzero
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup Q.support
    (MvPolynomial.support_nonempty.2 hQ0) fun m => m.sum fun _ e => e
  have hw : m 0 + m 1 = 5 := by
    rw [← degree_eq, ← hsup]; exact hd
  have hf₀ : form a₀ 5 ≠ 0 := by
    intro h0
    have hc := coeff_form_five a₀ (m 1) (by omega)
    rw [h0, coeff_zero, ha₀] at hc
    have h5 : 5 - m 1 = m 0 := by omega
    simp only [h5, expo_eq] at hc
    exact MvPolynomial.mem_support_iff.1 hm hc.symm
  -- a slope at which neither the top form nor the pulled-back height vanishes
  have hlin : (C (s : ℚ) - C (r : ℚ) * X : ℚ[X]) ≠ 0 := by
    intro h0
    have c0 := congrArg (fun f : ℚ[X] => f.coeff 0) h0
    have c1 := congrArg (fun f : ℚ[X] => f.coeff 1) h0
    simp only [coeff_sub, coeff_C_mul, coeff_C_zero, coeff_X_zero, coeff_X_one, coeff_C_succ,
      coeff_zero, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at c0 c1
    have hs : s = 0 := by exact_mod_cast c0
    have hr : r = 0 := by exact_mod_cast c1
    rcases hdet with h | h <;> simp [hs, hr] at h
  have hprod : form a₀ 5 * (C (s : ℚ) - C (r : ℚ) * X) ≠ 0 := mul_ne_zero hf₀ hlin
  obtain ⟨t, ht⟩ :
      ∃ t : ℚ, (form a₀ 5 * (C (s : ℚ) - C (r : ℚ) * X)).eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (Polynomial.funext fun t => by rw [hall t, eval_zero])
  rw [eval_mul] at ht
  have ht1 : (form a₀ 5).eval t ≠ 0 := left_ne_zero_of_mul ht
  have ht2 : (s : ℚ) - r * t ≠ 0 := by
    have := right_ne_zero_of_mul ht
    simpa using this
  have htr : ∀ n u : ℚ, top a n u = top a₀ ((p : ℚ) * n + r * u) ((q : ℚ) * n + s * u) :=
    top_transfer a₀ a p q r s fun n u => by rw [← ha, h₀]
  set ε : ℚ := (p : ℚ) * s - q * r with hε
  have hε2 : ε * ε = 1 := by
    have : (p * s - q * r) * (p * s - q * r) = 1 := by
      rcases hdet with h | h <;> rw [h] <;> norm_num
    rw [hε]; exact_mod_cast this
  intro hzero
  have key := htr (ε * (s - r * t)) (ε * (-q + p * t))
  have e1 : (p : ℚ) * (ε * (s - r * t)) + r * (ε * (-q + p * t)) = 1 := by
    linear_combination hε2
  have e2 : (q : ℚ) * (ε * (s - r * t)) + s * (ε * (-q + p * t)) = t := by
    linear_combination t * hε2
  rw [e1, e2, top_eq_form] at key
  have hne : ε * ((s : ℚ) - r * t) ≠ 0 := mul_ne_zero (fun h => by simp [h] at hε2) ht2
  have hsm : top a (ε * (s - r * t)) (ε * (-q + p * t))
      = (ε * (s - r * t)) ^ 5 * top a 1 ((ε * (-q + p * t)) / (ε * (s - r * t))) := by
    rw [← top_smul]
    congr 1
    · ring
    · rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ hne).symm
  rw [hsm, top_eq_form, hzero, eval_zero, mul_zero] at key
  exact ht1 key.symm

end FueterPolya.DegreeFive

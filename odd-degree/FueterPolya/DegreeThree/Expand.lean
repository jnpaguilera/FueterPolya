import FueterPolya.Affine

/-!
# Explicit form of a bivariate polynomial of degree at most three
-/

noncomputable section

namespace FueterPolya.DegreeThree

open MvPolynomial

/-- The bivariate polynomial of degree at most three with the given coefficients. -/
def cubicPoly (a b c d e20 e11 e02 e10 e01 e00 : ℚ) : MvPolynomial (Fin 2) ℚ :=
  C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d * X 1 ^ 3
    + C e20 * X 0 ^ 2 + C e11 * X 0 * X 1 + C e02 * X 1 ^ 2 + C e10 * X 0 + C e01 * X 1 + C e00

/-- The exponent vector of `x ^ i * y ^ j`. -/
def mon (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem mon_eq (m : Fin 2 →₀ ℕ) : mon (m 0) (m 1) = m := by
  ext i
  fin_cases i <;> simp [mon]

theorem mon_inj {i j : ℕ} {m : Fin 2 →₀ ℕ} (h : mon i j = m) : i = m 0 ∧ j = m 1 := by
  subst h
  simp [mon]

theorem degree_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem X_pow_mul_X_pow (i j : ℕ) :
    (X 0 : MvPolynomial (Fin 2) ℚ) ^ i * X 1 ^ j = monomial (mon i j) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, mon]

theorem eq_sum_of_totalDegree_le (P : MvPolynomial (Fin 2) ℚ) (h : P.totalDegree ≤ 3) :
    P = ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, monomial (mon i j) (P.coeff (mon i j)) := by
  ext m
  have hterm : ∀ i j : ℕ, (monomial (mon i j) (P.coeff (mon i j))).coeff m
      = if i = m 0 ∧ j = m 1 then P.coeff m else 0 := by
    intro i j
    rw [coeff_monomial]
    by_cases hij : mon i j = m
    · have := mon_inj hij
      simp [this.1, this.2, mon_eq]
    · have : ¬(i = m 0 ∧ j = m 1) := by
        rintro ⟨rfl, rfl⟩
        exact hij (mon_eq m)
      simp [this, Ne.symm hij]
  simp only [coeff_sum, hterm]
  by_cases hm : m 0 < 4 ∧ m 1 < 4
  · rw [Finset.sum_eq_single (m 0), Finset.sum_eq_single (m 1)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h1
      exact absurd (Finset.mem_range.2 hm.2) h1
    · intro i _ hi
      simp [hi]
    · intro h0
      exact absurd (Finset.mem_range.2 hm.1) h0
  · have hz : P.coeff m = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have := degree_eq m
      rw [Finsupp.sum] at this
      rw [this]
      omega
    simp [hz]

theorem eq_cubicPoly (P : MvPolynomial (Fin 2) ℚ) (h : P.totalDegree ≤ 3) :
    P = cubicPoly (P.coeff (mon 3 0)) (P.coeff (mon 2 1)) (P.coeff (mon 1 2)) (P.coeff (mon 0 3))
      (P.coeff (mon 2 0)) (P.coeff (mon 1 1)) (P.coeff (mon 0 2))
      (P.coeff (mon 1 0)) (P.coeff (mon 0 1)) (P.coeff (mon 0 0)) := by
  have hz : ∀ i j : ℕ, 3 < i + j → P.coeff (mon i j) = 0 := by
    intro i j hij
    apply coeff_eq_zero_of_totalDegree_lt
    have := degree_eq (mon i j)
    rw [Finsupp.sum] at this
    rw [this]
    simp [mon]
    omega
  have hmon : ∀ (i j : ℕ) (r : ℚ), monomial (mon i j) r = C r * (X 0 ^ i * X 1 ^ j) := by
    intro i j r
    rw [X_pow_mul_X_pow, C_mul_monomial, mul_one]
  conv_lhs => rw [eq_sum_of_totalDegree_le P h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hz 1 3 (by norm_num), hz 2 2 (by norm_num), hz 2 3 (by norm_num), hz 3 1 (by norm_num),
    hz 3 2 (by norm_num), hz 3 3 (by norm_num)]
  simp only [hmon, cubicPoly, map_zero, zero_mul, add_zero, pow_zero, pow_one, mul_one, one_mul]
  ring

theorem lead_ne_zero (P : MvPolynomial (Fin 2) ℚ) (h : P.totalDegree = 3) :
    ¬(P.coeff (mon 3 0) = 0 ∧ P.coeff (mon 2 1) = 0 ∧ P.coeff (mon 1 2) = 0
      ∧ P.coeff (mon 0 3) = 0) := by
  rintro ⟨h30, h21, h12, h03⟩
  have hle : P.totalDegree ≤ 2 := by
    refine Finset.sup_le fun m hm => ?_
    rw [degree_eq]
    have h3 : m 0 + m 1 ≤ 3 := by
      rw [← degree_eq, ← h]
      exact le_totalDegree hm
    by_contra hgt
    have hne : P.coeff m ≠ 0 := mem_support_iff.1 hm
    apply hne
    rw [← mon_eq m]
    have h0 : m 0 ≤ 3 := by omega
    interval_cases hm0 : m 0
    · have : m 1 = 3 := by omega
      rw [this]; exact h03
    · have : m 1 = 2 := by omega
      rw [this]; exact h12
    · have : m 1 = 1 := by omega
      rw [this]; exact h21
    · have : m 1 = 0 := by omega
      rw [this]; exact h30
  omega

theorem eval_cubicPoly (a b c d e20 e11 e02 e10 e01 e00 : ℚ) (x y : ℕ) :
    eval (pt ℚ x y) (cubicPoly a b c d e20 e11 e02 e10 e01 e00)
      = a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3
        + e20 * x ^ 2 + e11 * x * y + e02 * y ^ 2 + e10 * x + e01 * y + e00 := by
  simp [cubicPoly, pt]

theorem aeval_ray (a b c d e20 e11 e02 e10 e01 e00 : ℚ) (x y : ℚ) :
    aeval ![Polynomial.C x * Polynomial.X, Polynomial.C y * Polynomial.X]
        (cubicPoly a b c d e20 e11 e02 e10 e01 e00)
      = Polynomial.C (a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3) * Polynomial.X ^ 3
        + Polynomial.C (e20 * x ^ 2 + e11 * x * y + e02 * y ^ 2) * Polynomial.X ^ 2
        + Polynomial.C (e10 * x + e01 * y) * Polynomial.X + Polynomial.C e00 := by
  simp only [cubicPoly, map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.algebraMap_eq]
  ring

end FueterPolya.DegreeThree

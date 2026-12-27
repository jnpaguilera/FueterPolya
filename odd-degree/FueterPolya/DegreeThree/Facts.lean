import FueterPolya.DegreeThree.Expand

/-!
# Sign conditions on the homogeneous parts of an injective natural-valued cubic
-/

namespace FueterPolya.DegreeThree

open MvPolynomial

/-- A cubic that is nonnegative at all natural numbers has nonnegative leading coefficient. -/
theorem lead_nonneg (α β γ ε : ℚ) (h : ∀ t : ℕ, 0 ≤ α * t ^ 3 + β * t ^ 2 + γ * t + ε) :
    0 ≤ α := by
  by_contra hneg
  push Not at hneg
  obtain ⟨K, hK⟩ : ∃ K : ℚ, K = |β| + |γ| + |ε| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (K / (-α))
  have ht' : K < t * (-α) := (div_lt_iff₀ (by linarith)).1 ht
  have h1 := h (t + 1)
  push_cast at h1
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (t : ℚ) + 1 := ⟨_, rfl⟩
  rw [← hu] at h1
  have hu1 : 1 ≤ u := by rw [hu]; have : (0 : ℚ) ≤ t := by positivity
                         linarith
  have hKu : K < u * (-α) := by rw [hu]; nlinarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu21 : 1 ≤ u ^ 2 := by nlinarith
  have e1 : β * u ^ 2 ≤ |β| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity)
  have e2 : γ * u ≤ |γ| * u ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self γ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hu2 (abs_nonneg γ))
  have e3 : ε ≤ |ε| * u ^ 2 := (le_abs_self ε).trans (by nlinarith [abs_nonneg ε])
  have e4 : α * u ^ 3 + K * u ^ 2 < 0 := by
    have : α * u ^ 3 + K * u ^ 2 = u ^ 2 * (K - u * (-α)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have e5 : K * u ^ 2 = |β| * u ^ 2 + |γ| * u ^ 2 + |ε| * u ^ 2 := by rw [hK]; ring
  linarith

variable {a b c d e20 e11 e02 e10 e01 e00 : ℚ}

/-- The leading form is nonnegative at lattice points of the quadrant. -/
theorem form_nonneg (hN : NatValued (cubicPoly a b c d e20 e11 e02 e10 e01 e00)) (x y : ℕ) :
    0 ≤ a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 := by
  apply lead_nonneg _ (e20 * x ^ 2 + e11 * x * y + e02 * y ^ 2) (e10 * x + e01 * y) e00
  intro t
  obtain ⟨n, hn⟩ := hN (t * x) (t * y)
  rw [eval_cubicPoly] at hn
  push_cast at hn
  have : (0 : ℚ) ≤ n := by positivity
  rw [← hn] at this
  linarith

/-- Where the leading form vanishes on a lattice ray, the quadratic form is positive. -/
theorem quad_pos (hN : NatValued (cubicPoly a b c d e20 e11 e02 e10 e01 e00))
    (hI : InjOnQuadrant (cubicPoly a b c d e20 e11 e02 e10 e01 e00)) (x y : ℕ)
    (hxy : 0 < x + y) (hz : a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 = 0) :
    0 < e20 * (x : ℚ) ^ 2 + e11 * x * y + e02 * y ^ 2 := by
  have hnn : 0 ≤ e20 * (x : ℚ) ^ 2 + e11 * x * y + e02 * y ^ 2 := by
    apply lead_nonneg _ (e10 * x + e01 * y) e00 0
    intro t
    obtain ⟨n, hn⟩ := hN (t * x) (t * y)
    rw [eval_cubicPoly] at hn
    push_cast at hn
    have h0 : (0 : ℚ) ≤ t * n := by positivity
    rw [← hn] at h0
    have h1 : (t : ℚ) ^ 4 * (a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3) = 0 := by
      rw [hz, mul_zero]
    linarith
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have h2 := two_le_natDegree_aeval _ hN hI (Polynomial.C (x : ℚ) * Polynomial.X)
    (Polynomial.C (y : ℚ) * Polynomial.X) ?_ ?_
  · rw [aeval_ray, hz, ← h0] at h2
    simp only [map_zero, zero_mul, zero_add] at h2
    have := Polynomial.natDegree_linear_le (a := e10 * (x : ℚ) + e01 * y) (b := e00)
    omega
  · rintro ⟨hx, hy⟩
    rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · have hy0 : (y : ℚ) ≠ 0 := by
        have : 0 < y := by omega
        exact_mod_cast this.ne'
      rw [Polynomial.natDegree_C_mul_X _ hy0] at hy
      exact one_ne_zero hy
    · have hx0' : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
      rw [Polynomial.natDegree_C_mul_X _ hx0'] at hx
      exact one_ne_zero hx
  · refine Filter.Eventually.of_forall fun t => ⟨x * t, y * t, ?_, ?_⟩ <;> simp

end FueterPolya.DegreeThree

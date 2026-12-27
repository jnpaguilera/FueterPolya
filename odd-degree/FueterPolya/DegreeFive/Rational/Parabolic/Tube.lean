import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Rational.Parabolic.Normal

/-!
# The degenerate multiplicity-four case: counting near the parabola

In the region where the shifted coordinate `t` satisfies `|t| ≤ ε u ^ 2` the normal form is
bounded below in two ways, according to the degree of the residual polynomial `R`.  If the degree
is at least three, the bound is `c u ^ 2 t ^ 2 + c |u| ^ 3 - K` and the points are counted by rows
with a floating centre.  If the degree is at most two, the lower bound for `α t ^ 2 + r₂` on levels
through lattice points gives `c u ^ 2 (1 + t ^ 2)`, with a tube width chosen after that bound, and
the points are counted by the hyperbolic primitive.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-! ## Two real inequalities -/

/-- A quadratic is bounded by the sum of the absolute values of its coefficients times
`1 + t ^ 2`. -/
theorem abs_quad_le (p q r t : ℝ) :
    |p * t ^ 2 + q * t + r| ≤ (|p| + |q| + |r|) * (1 + t ^ 2) := by
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have h1 : |p * t ^ 2| = |p| * t ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have h2 : |q * t| ≤ |q| * (1 + t ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg q)
  have h3 : |r| ≤ |r| * (1 + t ^ 2) := le_mul_of_one_le_right (abs_nonneg r) (by nlinarith)
  have h4 : |p| * t ^ 2 ≤ |p| * (1 + t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg p)
  calc |p * t ^ 2 + q * t + r| ≤ |p * t ^ 2| + |q * t| + |r| := abs_add_three _ _ _
    _ ≤ (|p| + |q| + |r|) * (1 + t ^ 2) := by rw [h1]; linarith

/-- The part of the normal form not involving the residual, in a tube of relative width one
quarter around the parabola and far from the axis. -/
theorem tube_high (al b2 g2 b1 g1 : ℝ) (hal : 0 < al) :
    ∃ U : ℝ, 1 ≤ U ∧ ∃ K : ℝ, ∀ u t : ℝ, U ≤ |u| → |t| ≤ 1 / 4 * u ^ 2 →
      al / 4 * u ^ 2 * t ^ 2 - K
        ≤ (al * u ^ 2 + b2 * u + g2) * t ^ 2 + (b1 * u + g1) * t - al * t ^ 3 := by
  refine ⟨max 1 (4 * (|b2| + |g2|) / al), le_max_left _ _, (|b1| + |g1|) ^ 2 / al,
    fun u t hu ht => ?_⟩
  have hu1 : 1 ≤ |u| := (le_max_left _ _).trans hu
  have hu2 : 4 * (|b2| + |g2|) ≤ |u| * al := by
    have := (le_max_right _ _).trans hu
    rwa [div_le_iff₀ hal] at this
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hlin : ∀ p q : ℝ, |p * u + q| ≤ (|p| + |q|) * |u| := fun p q => by
    have h1 : |p * u| = |p| * |u| := abs_mul p u
    have h2 : |q| ≤ |q| * |u| := le_mul_of_one_le_right (abs_nonneg q) hu1
    calc |p * u + q| ≤ |p * u| + |q| := abs_add_le _ _
      _ ≤ (|p| + |q|) * |u| := by rw [h1]; linarith
  have h1 : 3 * al / 4 * u ^ 2 * t ^ 2 ≤ (al * u ^ 2 + b2 * u + g2) * t ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ ht2
    have h5 := (abs_le.mp (hlin b2 g2)).1
    have h6 : (|b2| + |g2|) * |u| ≤ al / 4 * u ^ 2 := by
      rw [← hsq]
      nlinarith [mul_le_mul_of_nonneg_right hu2 (abs_nonneg u)]
    linarith
  have h2 : al * t ^ 3 ≤ al / 4 * u ^ 2 * t ^ 2 := by
    have h5 : t ≤ 1 / 4 * u ^ 2 := (le_abs_self t).trans ht
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 ht2) hal.le
    linarith
  have h3 : -(al / 4 * u ^ 2 * t ^ 2 + (|b1| + |g1|) ^ 2 / al) ≤ (b1 * u + g1) * t := by
    have hC : |(b1 * u + g1) * t| ≤ (|b1| + |g1|) * (|u| * |t|) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlin b1 g1) (abs_nonneg t)
    have hs : 0 ≤ al / 4 * (|u| * |t|) ^ 2 - (|b1| + |g1|) * (|u| * |t|)
        + (|b1| + |g1|) ^ 2 / al := by
      have e : al / 4 * (|u| * |t|) ^ 2 - (|b1| + |g1|) * (|u| * |t|) + (|b1| + |g1|) ^ 2 / al
          = (al * (|u| * |t|) / 2 - (|b1| + |g1|)) ^ 2 / al := by
        field_simp
        ring
      rw [e]
      positivity
    have e2 : (|u| * |t|) ^ 2 = u ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    rw [e2] at hs
    linarith [neg_abs_le ((b1 * u + g1) * t)]
  linarith

/-- The normal form with a residual of degree at most two, in a tube whose relative width is
adapted to a lower bound `η (1 + t ^ 2)` for the coefficient of `u ^ 2`. -/
theorem tube_low (al r2 b2 b1 r1 g2 g1 r0 η : ℝ) (hal : 0 < al) (hη : 0 < η) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u t : ℝ, U ≤ |u| → |t| ≤ η / (4 * al) * u ^ 2 →
      η * (1 + t ^ 2) ≤ al * t ^ 2 + r2 →
      η / 4 * u ^ 2 * (1 + t ^ 2)
        ≤ (al * u ^ 2 + b2 * u + g2) * t ^ 2 + (b1 * u + g1) * t - al * t ^ 3
          + (r0 + r1 * u + r2 * u ^ 2) := by
  set CB : ℝ := |b2| + |b1| + |r1| with hCB
  set CC : ℝ := |g2| + |g1| + |r0| with hCC
  have hCB0 : 0 ≤ CB := by positivity
  have hCC0 : 0 ≤ CC := by positivity
  refine ⟨1 + 4 * (CB + CC) / η, by have : 0 ≤ 4 * (CB + CC) / η := by positivity
                                    linarith, fun u t hu ht hA => ?_⟩
  have hq0 : 0 ≤ 4 * (CB + CC) / η := by positivity
  have hu1 : 1 ≤ |u| := by linarith
  have hu2 : 4 * (CB + CC) ≤ |u| * η := by
    have : 4 * (CB + CC) / η ≤ |u| := by linarith
    rwa [div_le_iff₀ hη] at this
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hs : 0 ≤ 1 + t ^ 2 := by positivity
  have hu20 : 0 ≤ u ^ 2 := sq_nonneg u
  have huu : |u| ≤ u ^ 2 := by rw [← hsq]; nlinarith
  -- the coefficient of `u`
  have hB : -(η / 4 * u ^ 2 * (1 + t ^ 2)) ≤ u * (b2 * t ^ 2 + b1 * t + r1) := by
    have h1 := abs_quad_le b2 b1 r1 t
    have h2 : |u * (b2 * t ^ 2 + b1 * t + r1)| ≤ |u| * (CB * (1 + t ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    have h3 : |u| * CB ≤ η / 4 * u ^ 2 := by
      rw [← hsq]
      nlinarith [mul_le_mul_of_nonneg_right hu2 (abs_nonneg u), mul_nonneg hCC0 (abs_nonneg u)]
    have h4 := mul_le_mul_of_nonneg_right h3 hs
    linarith [neg_abs_le (u * (b2 * t ^ 2 + b1 * t + r1))]
  -- the constant coefficient
  have hC : -(η / 4 * u ^ 2 * (1 + t ^ 2)) ≤ g2 * t ^ 2 + g1 * t + r0 := by
    have h1 := abs_quad_le g2 g1 r0 t
    have h3 : CC ≤ η / 4 * u ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hs
    linarith [neg_abs_le (g2 * t ^ 2 + g1 * t + r0)]
  -- the cubic term
  have hT : al * t ^ 3 ≤ η / 4 * u ^ 2 * (1 + t ^ 2) := by
    have h5 : t ≤ η / (4 * al) * u ^ 2 := (le_abs_self t).trans ht
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (sq_nonneg t)) hal.le
    have e : al * (η / (4 * al) * u ^ 2 * t ^ 2) = η / 4 * u ^ 2 * t ^ 2 := by
      field_simp
    rw [e] at h6
    have h7 : 0 ≤ η / 4 * u ^ 2 := by positivity
    nlinarith
  have hM : η * u ^ 2 * (1 + t ^ 2) ≤ u ^ 2 * (al * t ^ 2 + r2) := by
    have := mul_le_mul_of_nonneg_left hA hu20
    linarith
  have e : (al * u ^ 2 + b2 * u + g2) * t ^ 2 + (b1 * u + g1) * t - al * t ^ 3
      + (r0 + r1 * u + r2 * u ^ 2)
      = u ^ 2 * (al * t ^ 2 + r2) + u * (b2 * t ^ 2 + b1 * t + r1) + (g2 * t ^ 2 + g1 * t + r0)
        - al * t ^ 3 := by ring
  rw [e]
  linarith

/-! ## The count -/

/-- The centre of a row in the height variable: the height at which the shifted coordinate
vanishes. -/
def parCentre (a : Coeffs) (u : ℤ) : ℝ :=
  ((u : ℝ) ^ 2 - (parRho a : ℝ) * u - (parSigma a : ℝ)) / (parC a : ℝ)

theorem sq_sub_parCentre (h14 : 0 < a 1 4) (hf : a 2 2 < 0) (n u : ℤ) :
    ((n : ℝ) - parCentre a u) ^ 2 * (parC a : ℝ) ^ 2 = tcoR a n u ^ 2 := by
  have hc : (0 : ℝ) < parC a := by exact_mod_cast parC_pos h14 hf
  unfold parCentre tcoR
  field_simp
  ring

/-- **The tube.**  For a suitable relative width, the part of the cone near the parabola and away
from finitely many rows has a power saving. -/
theorem saving_tube (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (hf : a 2 2 < 0) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ U : ℕ, PowerSaving (pv a)
      {z : ℤ × ℤ | z ∈ cone 0 δ₀ os ∧ (U : ℤ) < |z.2|
        ∧ |tcoR a z.1 z.2| ≤ ε * (z.2 : ℝ) ^ 2} := by
  have hc : (0 : ℝ) < parC a := by exact_mod_cast parC_pos h14 hf
  have hal : (0 : ℝ) < parAl a := by exact_mod_cast parAl_pos h14 hf
  by_cases h3 : 3 ≤ (parR a).natDegree
  · -- residual of degree at least three
    obtain ⟨hl, hev⟩ := parR_high h hm h14 hd hf hbal h3
    obtain ⟨U₁, hU₁, hR⟩ := abs_aeval_sub_lead_le (parR a) (parR a).natDegree le_rfl hl
    obtain ⟨U₂, hU₂, K, hT⟩ := tube_high (parAl a) (parB2 a) (parG2 a) (parB1 a) (parG1 a) hal
    have hl' : (0 : ℝ) < (parR a).coeff (parR a).natDegree := by exact_mod_cast hl
    set lc : ℝ := ((parR a).coeff (parR a).natDegree : ℝ) with hlc
    set c' : ℝ := min (lc / 2) ((parAl a : ℝ) * (parC a : ℝ) ^ 2 / 4) with hc'
    have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
    refine ⟨1 / 4, by norm_num, le_rfl, ⌈max U₁ U₂⌉₊,
      powerSaving_of_rows_swap (parCentre a) c' K hc'0 3 2 (by norm_num) (by norm_num)
        (by norm_num) ?_⟩
    rintro ⟨n, u⟩ ⟨hcone, hU, htube⟩
    have hUu : max U₁ U₂ ≤ |(u : ℝ)| := by
      have h1 : ((⌈max U₁ U₂⌉₊ : ℤ) : ℝ) ≤ ((|u| : ℤ) : ℝ) := by exact_mod_cast hU.le
      have h2 : ((|u| : ℤ) : ℝ) = |(u : ℝ)| := by simp
      rw [h2] at h1
      exact (Nat.le_ceil _).trans (by simpa using h1)
    have hu1 : 1 ≤ |(u : ℝ)| := hU₁.trans ((le_max_left _ _).trans hUu)
    set t : ℝ := tcoR a n u with ht
    have hval := pv_parab hm h14 hd hf hbal n u
    have hTu := hT u t ((le_max_right _ _).trans hUu) htube
    have hpow : (u : ℝ) ^ (parR a).natDegree = |(u : ℝ)| ^ (parR a).natDegree := by
      cases hos : os with
      | true =>
        have h0 : 0 ≤ u := hcone.2.2 hos
        rw [abs_of_nonneg (by exact_mod_cast h0)]
      | false => exact ((hev hos).pow_abs _).symm
    have hRu : lc / 2 * |(u : ℝ)| ^ 3 ≤ aeval (u : ℝ) (parR a) := by
      have h1 := (abs_le.mp (hR u ((le_max_left _ _).trans hUu))).1
      rw [hpow] at h1
      have h2 : |(u : ℝ)| ^ 3 ≤ |(u : ℝ)| ^ (parR a).natDegree := pow_le_pow_right₀ hu1 h3
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ lc / 2)
      linarith
    have hu2 : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hA0 : 0 ≤ (parAl a : ℝ) / 4 * t ^ 2 := by positivity
    have hA1 : (parAl a : ℝ) / 4 * t ^ 2 ≤ (parAl a : ℝ) / 4 * (u : ℝ) ^ 2 * t ^ 2 := by
      nlinarith
    have hu3 : 0 ≤ |(u : ℝ)| ^ 3 := by positivity
    constructor
    · show c' * |(u : ℝ)| ^ 3 - K ≤ pv a (n, u)
      have := mul_le_mul_of_nonneg_right (min_le_left (lc / 2) _ : c' ≤ lc / 2) hu3
      rw [hval]
      linarith
    · show c' * |(n : ℝ) - parCentre a u| ^ 2 - K ≤ pv a (n, u)
      rw [sq_abs]
      have h5 := sq_sub_parCentre h14 hf n u
      have h6 := mul_le_mul_of_nonneg_right
        (min_le_right (lc / 2) _ : c' ≤ (parAl a : ℝ) * (parC a : ℝ) ^ 2 / 4)
        (sq_nonneg ((n : ℝ) - parCentre a u))
      have h7 : 0 ≤ lc / 2 * |(u : ℝ)| ^ 3 := by positivity
      rw [hval]
      nlinarith
  · -- residual of degree at most two
    have h2 : (parR a).natDegree ≤ 2 := by omega
    obtain ⟨η, hη, hlow⟩ := parA_lower h hm h14 hd hf hbal h2
    obtain ⟨U₂, hU₂, hT⟩ := tube_low (parAl a) ((parR a).coeff 2) (parB2 a) (parB1 a)
      ((parR a).coeff 1) (parG2 a) (parG1 a) ((parR a).coeff 0) η hal hη
    set c' : ℝ := min (η / 4) (η * (parC a : ℝ) ^ 2 / 4) with hc'
    have hc'0 : 0 < c' := lt_min (by positivity) (by positivity)
    refine ⟨min (1 / 4) (η / (4 * parAl a)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ⌈U₂⌉₊,
      powerSaving_of_hyperbolic_swap (parCentre a) c' 0 hc'0 2 (by norm_num) ?_⟩
    rintro ⟨n, u⟩ ⟨-, hU, htube⟩
    have hUu : U₂ ≤ |(u : ℝ)| := by
      have h1 : ((⌈U₂⌉₊ : ℤ) : ℝ) ≤ ((|u| : ℤ) : ℝ) := by exact_mod_cast hU.le
      have h2' : ((|u| : ℤ) : ℝ) = |(u : ℝ)| := by simp
      rw [h2'] at h1
      exact (Nat.le_ceil _).trans (by simpa using h1)
    have hu1 : 1 ≤ |(u : ℝ)| := hU₂.trans hUu
    set t : ℝ := tcoR a n u with ht
    have hval := pv_parab hm h14 hd hf hbal n u
    have hRe : aeval (u : ℝ) (parR a) = ((parR a).coeff 0 : ℝ) + ((parR a).coeff 1 : ℝ) * u
        + ((parR a).coeff 2 : ℝ) * (u : ℝ) ^ 2 := by
      rw [aeval_eq_sum _ 2 h2]
      simp [Finset.sum_range_succ]
    have htube' : |t| ≤ η / (4 * parAl a) * (u : ℝ) ^ 2 :=
      htube.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have hTu := hT u t hUu htube' (hlow n u)
    have hF : η / 4 * (u : ℝ) ^ 2 * (1 + t ^ 2) ≤ pv a (n, u) := by
      rw [hval, hRe]; exact hTu
    have hu2 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    refine ⟨?_, ?_, ?_⟩
    · show u ≠ 0
      rintro rfl
      simp at hu1
      linarith
    · show c' * |(u : ℝ)| ^ 2 - 0 ≤ pv a (n, u)
      rw [sq_abs, sub_zero]
      have h8 : c' * (u : ℝ) ^ 2 ≤ η / 4 * (u : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left (η / 4) _) hu2
      have h9 : 0 ≤ η / 4 * (u : ℝ) ^ 2 * t ^ 2 := by positivity
      linarith
    · show c' * |(u : ℝ)| ^ 2 * ((n : ℝ) - parCentre a u) ^ 2 - 0 ≤ pv a (n, u)
      rw [sq_abs, sub_zero]
      have h5 := sq_sub_parCentre h14 hf n u
      have h6 := mul_le_mul_of_nonneg_right
        (min_le_right (η / 4) _ : c' ≤ η * (parC a : ℝ) ^ 2 / 4)
        (mul_nonneg hu2 (sq_nonneg ((n : ℝ) - parCentre a u)))
      have h7 : 0 ≤ η / 4 * (u : ℝ) ^ 2 := by positivity
      have e : η * (parC a : ℝ) ^ 2 / 4 * ((u : ℝ) ^ 2 * ((n : ℝ) - parCentre a u) ^ 2)
          = η / 4 * (u : ℝ) ^ 2 * t ^ 2 := by rw [← h5]; ring
      rw [e] at h6
      linarith

end FueterPolya.DegreeFive

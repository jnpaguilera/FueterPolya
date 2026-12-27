import FueterPolya.DegreeFive.Rational.Four
import FueterPolya.DegreeFive.Rational.Parabolic.Normal

/-!
# The degenerate multiplicity-four case: away from the parabola

Outside a tube `|t| ≤ ε u ^ 2` around the parabola, of any prescribed relative width `ε`, the
square `A * n * (u ^ 2 - c * n) ^ 2` formed by the three monomials of top weight is bounded below
by a multiple of the weight `n ^ 3 + n * u ^ 4`; the remaining monomials are absorbed after
narrowing the cone and discarding finitely many rows.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs}

/-- If `u ^ 2 - c * n` is at least a fixed fraction of `u ^ 2` in absolute value, then its square
dominates a multiple of `n ^ 2 + u ^ 4`. -/
theorem outside_main (c ε u n : ℝ) (hc : 0 < c) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hn : 0 ≤ n)
    (hv : ε / 2 * u ^ 2 ≤ |u ^ 2 - c * n|) :
    ε ^ 2 * c ^ 2 * (n ^ 2 + u ^ 4) ≤ 4 * (c ^ 2 + 4) * (u ^ 2 - c * n) ^ 2 := by
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hv2 : (ε / 2 * u ^ 2) ^ 2 ≤ (u ^ 2 - c * n) ^ 2 := by
    rw [← sq_abs (u ^ 2 - c * n)]
    exact pow_le_pow_left₀ (by positivity) hv 2
  have hε20 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  rcases le_total (c * n) (2 * u ^ 2) with h1 | h1
  · have h2 : (c * n) ^ 2 ≤ (2 * u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hε20
    have h4 := mul_le_mul_of_nonneg_left hv2 (by positivity : (0 : ℝ) ≤ 4 * (c ^ 2 + 4))
    nlinarith
  · have h2 : c * n / 2 ≤ -(u ^ 2 - c * n) := by linarith
    have h3 : u ^ 2 ≤ -(u ^ 2 - c * n) := by linarith
    have h4 : (c * n / 2) ^ 2 ≤ (u ^ 2 - c * n) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [neg_sq] at this
    have h5 : (u ^ 2) ^ 2 ≤ (u ^ 2 - c * n) ^ 2 := by
      have := pow_le_pow_left₀ hu2 h3 2
      rwa [neg_sq] at this
    have h6 : ε ^ 2 * (c ^ 2 * n ^ 2) ≤ 1 * (c ^ 2 * n ^ 2) :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    have h7 : ε ^ 2 * (c ^ 2 * u ^ 4) ≤ 1 * (c ^ 2 * u ^ 4) :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 hc2
    nlinarith

/-- **Outside the tube.**  For every relative width `ε` there are a cone width and a row cutoff
beyond which the polynomial dominates a multiple of `n ^ 3 + n * u ^ 4` at all points whose
shifted coordinate exceeds `ε u ^ 2` in absolute value. -/
theorem outside_bound (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0) (hf : a 2 2 < 0)
    (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) (ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ κ > 0, ∃ δ > 0, ∃ U : ℝ, 1 ≤ U ∧ ∀ n u : ℝ, U ≤ |u| → |u| ≤ δ * n →
      ε * u ^ 2 < |tcoR a n u| → κ * (n ^ 3 + n * u ^ 4) ≤ pval a n u := by
  have hc : (0 : ℝ) < parC a := by exact_mod_cast parC_pos h14 hf
  have hA : (0 : ℝ) < a 1 4 := by exact_mod_cast h14
  obtain ⟨hF, hE⟩ := par_lead h14 hbal
  have hF' : (a 2 2 : ℝ) = -2 * a 1 4 * parC a := by exact_mod_cast hF
  have hE' : (a 3 0 : ℝ) = a 1 4 * (parC a : ℝ) ^ 2 := by exact_mod_cast hE
  set c : ℝ := (parC a : ℝ) with hcdef
  set κ' : ℝ := ε ^ 2 * c ^ 2 / (4 * (c ^ 2 + 4)) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set κ₀ : ℝ := (a 1 4 : ℝ) * κ' with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  obtain ⟨C, hC, hE4⟩ := weighted_remainder a hm hd
  set δ₁ : ℝ := min 1 (κ₀ / (4 * (C + 1))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (by positivity)
  have hCδ : C * δ₁ ≤ κ₀ / 4 := by
    have h1 : C * δ₁ ≤ C * (κ₀ / (4 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    have h2 : C * (κ₀ / (4 * (C + 1))) ≤ κ₀ / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  set S : ℝ := |(parRho a : ℝ)| + |(parSigma a : ℝ)| with hS
  have hS0 : 0 ≤ S := by positivity
  have hq1 : 0 ≤ 8 * C / κ₀ := by positivity
  have hq2 : 0 ≤ 2 * S / ε := by positivity
  refine ⟨κ₀ / 2, by positivity, δ₁, hδ₁0, 1 + 8 * C / κ₀ + 2 * S / ε, by linarith,
    fun n u hUu hcone hout => ?_⟩
  set U : ℝ := 1 + 8 * C / κ₀ + 2 * S / ε with hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUC : 8 * C ≤ κ₀ * U := by
    have h1 : 8 * C / κ₀ ≤ U := by linarith
    rw [div_le_iff₀ hκ₀0] at h1
    linarith
  have hu1 : 1 ≤ |u| := hU1.trans hUu
  have hu0 : 0 < |u| := by linarith
  have hn0 : 0 < n := by
    have : 0 < δ₁ * n := lt_of_lt_of_le hu0 hcone
    exact (mul_pos_iff_of_pos_left hδ₁0).1 this
  have hun : |u| ≤ n :=
    hcone.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (κ₀ / (4 * (C + 1)))) hn0.le
      linarith)
  have hnU : U ≤ n := hUu.trans hun
  have hn1 : 1 ≤ n := hU1.trans hnU
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hu4 : 0 ≤ u ^ 4 := by positivity
  -- the shift is small compared with `u ^ 2`
  have hshift : |(parRho a : ℝ) * u + parSigma a| ≤ ε / 2 * u ^ 2 := by
    have h1 : |(parRho a : ℝ) * u + parSigma a| ≤ S * |u| := by
      have h2 : |(parRho a : ℝ) * u| = |(parRho a : ℝ)| * |u| := abs_mul _ _
      have h3 : |(parSigma a : ℝ)| ≤ |(parSigma a : ℝ)| * |u| :=
        le_mul_of_one_le_right (abs_nonneg _) hu1
      calc |(parRho a : ℝ) * u + parSigma a| ≤ |(parRho a : ℝ) * u| + |(parSigma a : ℝ)| :=
            abs_add_le _ _
        _ ≤ S * |u| := by rw [h2, hS]; linarith
    have h4 : 2 * S ≤ |u| * ε := by
      have : 2 * S / ε ≤ |u| := by linarith
      rwa [div_le_iff₀ hε] at this
    have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg u)
    rw [← hsq]
    nlinarith
  have hv : ε / 2 * u ^ 2 ≤ |u ^ 2 - c * n| := by
    have e : tcoR a n u = (u ^ 2 - c * n) - ((parRho a : ℝ) * u + parSigma a) := by
      unfold tcoR; ring
    have h1 : |tcoR a n u| ≤ |u ^ 2 - c * n| + |(parRho a : ℝ) * u + parSigma a| := by
      rw [e]; exact abs_sub _ _
    linarith
  have hom := outside_main c ε u n hc hε hε4 hn0.le hv
  have hκv : κ' * (n ^ 2 + u ^ 4) ≤ (u ^ 2 - c * n) ^ 2 := by
    rw [hκ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set T : ℝ := n ^ 3 + n * u ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  have hmain : κ₀ * T ≤ (a 3 0 : ℝ) * n ^ 3 + a 2 2 * u ^ 2 * n ^ 2 + a 1 4 * u ^ 4 * n := by
    have h1 := mul_le_mul_of_nonneg_left hκv (mul_nonneg hA.le hn0.le)
    rw [hF', hE']
    calc κ₀ * T = (a 1 4 : ℝ) * n * (κ' * (n ^ 2 + u ^ 4)) := by rw [hκ₀, hT]; ring
      _ ≤ (a 1 4 : ℝ) * n * (u ^ 2 - c * n) ^ 2 := h1
      _ = _ := by ring
  have hW : 1 / |u| + 1 / n + |u| / n ≤ 2 / U + δ₁ := by
    have w1 : 1 / |u| ≤ 1 / U := one_div_le_one_div_of_le hU0 hUu
    have w2 : 1 / n ≤ 1 / U := one_div_le_one_div_of_le hU0 hnU
    have w3 : |u| / n ≤ δ₁ := by rw [div_le_iff₀ hn0]; exact hcone
    have : 2 / U = 1 / U + 1 / U := by ring
    linarith
  have hCW : C * (1 / |u| + 1 / n + |u| / n) ≤ κ₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hW hC
    have h2 : C * (2 / U) ≤ κ₀ / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hU0]
      linarith
    linarith
  have hEb : |E4 a n u| ≤ κ₀ / 2 * T :=
    (hE4 n u hn1 hu1).trans (mul_le_mul_of_nonneg_right hCW hT0)
  have e : pval a n u = E4 a n u + ((a 3 0 : ℝ) * n ^ 3 + a 2 2 * u ^ 2 * n ^ 2
      + a 1 4 * u ^ 4 * n) := by unfold E4; ring
  rw [e]
  linarith [(abs_le.mp hEb).1]

end FueterPolya.DegreeFive

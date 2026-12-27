import Mathlib

/-!
# Derivative bounds from secants

A function with a monotone derivative and a power bound has a derivative satisfying the
power bound with exponent lowered by one.
-/

namespace FueterPolya

theorem secant_bound_of_monotone (b b' : ℝ → ℝ) (t0 C ν : ℝ) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hder : ∀ t ≥ t0, HasDerivAt b (b' t) t)
    (hmono : MonotoneOn b' (Set.Ici t0))
    (hb : ∀ t ≥ t0, |b t| ≤ C * t ^ ν) :
    ∀ t ≥ 2 * t0, |b' t| ≤ (2 * C * (2 ^ ν + 1 + (1 / 2) ^ ν)) * t ^ (ν - 1) := by
  intro t ht
  have htpos : 0 < t := by linarith
  have ht1 : t0 ≤ t := by linarith
  have ht2 : t0 ≤ t / 2 := by linarith
  have hpow : t ^ ν = t ^ (ν - 1) * t := by
    rw [Real.rpow_sub_one htpos.ne']; field_simp
  have hp1 : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos htpos _
  have hP2 : (0 : ℝ) < 2 ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hPh : (0 : ℝ) < (1 / 2) ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hcont : ∀ u v : ℝ, t0 ≤ u → ContinuousOn b (Set.Icc u v) := fun u v hu x hx =>
    (hder x (hu.trans hx.1)).continuousAt.continuousWithinAt
  -- upper bound from the secant over `[t, 2 t]`
  obtain ⟨c1, hc1, hc1e⟩ := exists_hasDerivAt_eq_slope b b' (show t < 2 * t by linarith)
    (hcont _ _ ht1) (fun x hx => hder x (ht1.trans hx.1.le))
  have hup : b' t ≤ b' c1 := hmono (Set.mem_Ici.mpr ht1)
    (Set.mem_Ici.mpr (ht1.trans hc1.1.le)) hc1.1.le
  have hb2 := hb (2 * t) (by linarith)
  have hb1 := hb t ht1
  rw [Real.mul_rpow (by norm_num) htpos.le] at hb2
  have e1 : b' c1 * t = b (2 * t) - b t := by
    rw [hc1e]; field_simp; ring
  -- lower bound from the secant over `[t / 2, t]`
  obtain ⟨c2, hc2, hc2e⟩ := exists_hasDerivAt_eq_slope b b' (show t / 2 < t by linarith)
    (hcont _ _ ht2) (fun x hx => hder x (ht2.trans hx.1.le))
  have hlow : b' c2 ≤ b' t := hmono (Set.mem_Ici.mpr (ht2.trans hc2.1.le))
    (Set.mem_Ici.mpr ht1) hc2.2.le
  have hbh := hb (t / 2) ht2
  rw [show t / 2 = (1 / 2) * t by ring, Real.mul_rpow (by norm_num) htpos.le] at hbh
  have e2 : b' c2 * t = 2 * (b t - b (1 / 2 * t)) := by
    rw [hc2e, show t / 2 = (1 / 2) * t by ring]; field_simp; ring
  have a1 := abs_le.mp hb1
  have a2 := abs_le.mp hb2
  have a3 := abs_le.mp hbh
  have hX : 0 ≤ C * t ^ (ν - 1) := by positivity
  have hXt : C * t ^ ν = C * t ^ (ν - 1) * t := by rw [hpow]; ring
  -- multiply through by `t`
  have key : |b' t| * t ≤ (2 * C * (2 ^ ν + 1 + (1 / 2) ^ ν)) * t ^ (ν - 1) * t := by
    have hupt : b' t * t ≤ b' c1 * t := mul_le_mul_of_nonneg_right hup htpos.le
    have hlowt : b' c2 * t ≤ b' t * t := mul_le_mul_of_nonneg_right hlow htpos.le
    have hR : (2 * C * (2 ^ ν + 1 + (1 / 2) ^ ν)) * t ^ (ν - 1) * t
        = 2 * (2 ^ ν * (C * t ^ ν)) + 2 * (C * t ^ ν) + 2 * ((1 / 2) ^ ν * (C * t ^ ν)) := by
      rw [hXt]; ring
    have hY : 0 ≤ C * t ^ ν := by rw [hXt]; positivity
    have hY2 : 0 ≤ 2 ^ ν * (C * t ^ ν) := by positivity
    have hYh : 0 ≤ (1 / 2) ^ ν * (C * t ^ ν) := by positivity
    have e3 : C * (2 ^ ν * t ^ ν) = 2 ^ ν * (C * t ^ ν) := by ring
    have e4 : C * ((1 / 2) ^ ν * t ^ ν) = (1 / 2) ^ ν * (C * t ^ ν) := by ring
    rw [e3] at a2
    rw [e4] at a3
    rw [hR, ← abs_of_pos htpos, ← abs_mul, abs_of_pos htpos, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  exact le_of_mul_le_mul_right key htpos

/-- Secant bound: a power bound on a function with monotone derivative yields the power bound
with exponent lowered by one on the derivative. -/
theorem secant_bound (b b' : ℝ → ℝ) (t0 C ν : ℝ) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hder : ∀ t ≥ t0, HasDerivAt b (b' t) t)
    (hmono : MonotoneOn b' (Set.Ici t0) ∨ AntitoneOn b' (Set.Ici t0))
    (hb : ∀ t ≥ t0, |b t| ≤ C * t ^ ν) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ≥ 2 * t0, |b' t| ≤ C' * t ^ (ν - 1) := by
  have hP2 : (0 : ℝ) < 2 ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hPh : (0 : ℝ) < (1 / 2) ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 * C * (2 ^ ν + 1 + (1 / 2) ^ ν), by positivity, ?_⟩
  rcases hmono with hm | ha
  · exact secant_bound_of_monotone b b' t0 C ν ht0 hC hder hm hb
  · intro t ht
    have h := secant_bound_of_monotone (fun t => -b t) (fun t => -b' t) t0 C ν ht0 hC
      (fun t ht => (hder t ht).neg) (fun x hx y hy hxy => neg_le_neg (ha hx hy hxy))
      (fun t ht => by rw [abs_neg]; exact hb t ht) t ht
    rwa [abs_neg] at h

end FueterPolya

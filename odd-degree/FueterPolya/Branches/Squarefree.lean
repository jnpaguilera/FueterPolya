import FueterPolya.Branches.Clear

/-!
# Squarefree part of a bivariate polynomial

For a nonzero `B` there is a polynomial `B0` with the same zeros for large parameter and
which is coprime to its derivative in `x` up to a nonzero element of `ℝ[t]`.
-/

namespace FueterPolya

open Polynomial

noncomputable section

theorem exists_squarefree_part {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    ∃ (B0 U V H G : Polynomial (Polynomial ℝ)) (d e c : Polynomial ℝ) (n : ℕ),
      B0 ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ c ≠ 0 ∧
      U * B0 + V * derivative B0 = C d ∧ C e * B = B0 * H ∧ C c * B0 ^ n = B * G := by
  classical
  have hBK : toRatFunc B ≠ 0 := fun h => hB (toRatFunc_injective (by rw [h, map_zero]))
  set R := UniqueFactorizationMonoid.radical (toRatFunc B) with hR
  have hsep : R.Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨q, hq⟩ : R ∣ toRatFunc B := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨n, g, hg⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hBK
  obtain ⟨c0, hc0, B0, hB0⟩ := exists_clear_denominators R
  obtain ⟨cu, hcu, U0, hU0⟩ := exists_clear_denominators u
  obtain ⟨cv, hcv, V0, hV0⟩ := exists_clear_denominators v
  obtain ⟨cq, hcq, H0, hH0⟩ := exists_clear_denominators q
  obtain ⟨cg, hcg, G0, hG0⟩ := exists_clear_denominators g
  have hd : cu * cv * c0 ≠ 0 := mul_ne_zero (mul_ne_zero hcu hcv) hc0
  have h1 : C cv * U0 * B0 + C cu * V0 * derivative B0 = C (cu * cv * c0) := by
    apply toRatFunc_injective
    simp only [map_add, map_mul, toRatFunc_derivative, toRatFunc_C, hB0, hU0, hV0,
      derivative_C_mul]
    linear_combination
      (C (algebraMap (Polynomial ℝ) (RatFunc ℝ) cu) * C (algebraMap (Polynomial ℝ) (RatFunc ℝ) cv) *
        C (algebraMap (Polynomial ℝ) (RatFunc ℝ) c0)) * huv
  have h2 : C (c0 * cq) * B = B0 * H0 := by
    apply toRatFunc_injective
    simp only [map_mul, toRatFunc_C, hB0, hH0, hq]
    ring
  have h3 : C cg * B0 ^ n = B * (C (c0 ^ n) * G0) := by
    apply toRatFunc_injective
    simp only [map_mul, map_pow, toRatFunc_C, hB0, hG0]
    have hg' : R ^ n = toRatFunc B * g := hg
    linear_combination
      (C (algebraMap (Polynomial ℝ) (RatFunc ℝ) cg) *
        C (algebraMap (Polynomial ℝ) (RatFunc ℝ) c0) ^ n) * hg'
  refine ⟨B0, C cv * U0, C cu * V0, H0, C (c0 ^ n) * G0, cu * cv * c0, c0 * cq, cg, n,
    ?_, hd, mul_ne_zero hc0 hcq, hcg, h1, h2, h3⟩
  rintro rfl
  rw [derivative_zero, mul_zero, mul_zero, add_zero] at h1
  exact hd (C_eq_zero.mp h1.symm)

end

end FueterPolya

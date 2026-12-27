import FueterPolya.Branches.Basic

/-!
# Clearing denominators over the field of rational functions

Passage between `Polynomial (Polynomial ℝ)` and polynomials over `RatFunc ℝ`.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- Coefficientwise embedding of bivariate polynomials into polynomials over `RatFunc ℝ`. -/
def toRatFunc : Polynomial (Polynomial ℝ) →+* Polynomial (RatFunc ℝ) :=
  mapRingHom (algebraMap (Polynomial ℝ) (RatFunc ℝ))

theorem toRatFunc_injective : Function.Injective toRatFunc :=
  map_injective _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))

theorem toRatFunc_C (c : Polynomial ℝ) :
    toRatFunc (C c) = C (algebraMap (Polynomial ℝ) (RatFunc ℝ) c) := by
  simp [toRatFunc]

theorem toRatFunc_derivative (Q : Polynomial (Polynomial ℝ)) :
    toRatFunc (derivative Q) = derivative (toRatFunc Q) := by
  simp [toRatFunc, derivative_map]

theorem toRatFunc_comp (P Q : Polynomial (Polynomial ℝ)) :
    toRatFunc (P.comp Q) = (toRatFunc P).comp (toRatFunc Q) := by
  simp [toRatFunc, map_comp]

/-- Every polynomial over `RatFunc ℝ` has a nonzero multiple by an element of `ℝ[t]` with
coefficients in `ℝ[t]`. -/
theorem exists_clear_denominators (f : Polynomial (RatFunc ℝ)) :
    ∃ c : Polynomial ℝ, c ≠ 0 ∧ ∃ F : Polynomial (Polynomial ℝ),
      toRatFunc F = C (algebraMap (Polynomial ℝ) (RatFunc ℝ) c) * f := by
  obtain ⟨b, hb, hF⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℝ)) f
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℝ)) f, ?_⟩
  rw [toRatFunc, coe_mapRingHom, hF, ← smul_eq_C_mul, algebraMap_smul]

theorem algebraMap_ratFunc_ne_zero {c : Polynomial ℝ} (hc : c ≠ 0) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) c ≠ 0 := by
  intro h
  apply hc
  apply IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
  rw [h, map_zero]

end

end FueterPolya

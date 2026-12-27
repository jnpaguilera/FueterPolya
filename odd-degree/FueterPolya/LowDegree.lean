import FueterPolya.Affine
import FueterPolya.RationalDescent

/-!
# Pairing polynomials have degree at least two

Restricting to a coordinate axis and applying the curve lemma excludes constant and linear
polynomials.
-/

noncomputable section

namespace FueterPolya

open Polynomial

theorem natDegree_aeval_axis_zero_le (P : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.aeval ![(X : ℚ[X]), 0] P).natDegree ≤ P.degreeOf 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h0 : (((![(X : ℚ[X]), 0] : Fin 2 → ℚ[X]) 0) ^ s 0).natDegree ≤ s 0 := by
    simp
  have h1 : (((![(X : ℚ[X]), 0] : Fin 2 → ℚ[X]) 1) ^ s 1).natDegree = 0 := by
    simp
  have h2 := MvPolynomial.monomial_le_degreeOf 0 hs
  omega

theorem natDegree_aeval_axis_one_le (P : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.aeval ![0, (X : ℚ[X])] P).natDegree ≤ P.degreeOf 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h0 : (((![0, (X : ℚ[X])] : Fin 2 → ℚ[X]) 1) ^ s 1).natDegree ≤ s 1 := by
    simp
  have h1 : (((![0, (X : ℚ[X])] : Fin 2 → ℚ[X]) 0) ^ s 0).natDegree = 0 := by
    simp
  have h2 := MvPolynomial.monomial_le_degreeOf 1 hs
  omega

/-- An injective natural-valued polynomial has degree at least two in the first variable. -/
theorem two_le_degreeOf_zero (P : MvPolynomial (Fin 2) ℚ) (hN : NatValued P)
    (hI : InjOnQuadrant P) : 2 ≤ P.degreeOf 0 := by
  refine le_trans ?_ (natDegree_aeval_axis_zero_le P)
  refine two_le_natDegree_aeval P hN hI X 0 (by simp) (Filter.Eventually.of_forall fun t => ?_)
  exact ⟨t, 0, by simp, by simp⟩

/-- An injective natural-valued polynomial has degree at least two in the second variable. -/
theorem two_le_degreeOf_one (P : MvPolynomial (Fin 2) ℚ) (hN : NatValued P)
    (hI : InjOnQuadrant P) : 2 ≤ P.degreeOf 1 := by
  refine le_trans ?_ (natDegree_aeval_axis_one_le P)
  refine two_le_natDegree_aeval P hN hI 0 X (by simp) (Filter.Eventually.of_forall fun t => ?_)
  exact ⟨0, t, by simp, by simp⟩

/-- An injective natural-valued polynomial has total degree at least two. -/
theorem two_le_totalDegree (P : MvPolynomial (Fin 2) ℚ) (hN : NatValued P)
    (hI : InjOnQuadrant P) : 2 ≤ P.totalDegree :=
  (two_le_degreeOf_zero P hN hI).trans (MvPolynomial.degreeOf_le_totalDegree _ _)

/-- A pairing polynomial with real coefficients has total degree at least two. -/
theorem two_le_totalDegree_of_pairing (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    2 ≤ P.totalDegree := by
  obtain ⟨hN, hI, -⟩ := (pairing_iff P).1 h
  obtain ⟨Q, rfl⟩ := exists_rat_of_natValued P hN
  rw [totalDegree_map_rat]
  exact two_le_totalDegree Q ((natValued_map_iff Q).1 hN) ((injOnQuadrant_map_iff Q).1 hI)

end FueterPolya

import FueterPolya.Odd.Chain
import FueterPolya.Odd.GapFace.Middle
import FueterPolya.RationalDescent
import FueterPolya.LowDegree

/-!
# A pairing polynomial cannot have odd total degree
-/

namespace FueterPolya

open MvPolynomial

/-- The middle range of the gap-face lemma holds for every injective natural-valued rational
polynomial. -/
theorem gapFaceMiddleStatement (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P) :
    GapFaceMiddleStatement P :=
  fun e q p hp hpq hqp c hc hroot hr hk hW =>
    gapFace_middle P hN hI e q p hp hpq hqp c hc hroot hr hk hW

/-- An injective natural-valued rational polynomial of odd total degree at least three is not
surjective onto the natural numbers. -/
theorem not_surjOnQuadrant_of_odd (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree) : ¬ SurjOnQuadrant P :=
  not_surjOn_of_odd_of_middle P hN hI hodd h3 (gapFaceMiddleStatement P hN hI)

/-- A pairing polynomial over `ℝ` cannot have odd total degree. -/
theorem not_odd_totalDegree_of_pairing (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    ¬ Odd P.totalDegree := by
  intro hodd
  have h2 := two_le_totalDegree_of_pairing P h
  obtain ⟨hN, hI, hS⟩ := (pairing_iff P).1 h
  obtain ⟨Q, rfl⟩ := exists_rat_of_natValued P hN
  rw [totalDegree_map_rat] at hodd h2
  have h3 : 3 ≤ Q.totalDegree := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact not_surjOnQuadrant_of_odd Q ((natValued_map_iff Q).1 hN) ((injOnQuadrant_map_iff Q).1 hI)
    hodd h3 ((surjOnQuadrant_map_iff Q).1 hS)

/-- A pairing polynomial over `ℝ` cannot have odd total degree greater than one. -/
theorem not_pairing_of_odd_totalDegree_gt_one (P : MvPolynomial (Fin 2) ℝ)
    (hodd : Odd P.totalDegree) (_h1 : 1 < P.totalDegree) : ¬ Pairing P :=
  fun h => not_odd_totalDegree_of_pairing P h hodd

end FueterPolya

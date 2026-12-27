import FueterPolya.Reduction
import FueterPolya.Odd.Main

/-!
# Summary: the Fueter–Pólya classification outside even degrees at least four

Combining the quadratic classification with the exclusion of odd degrees: a pairing polynomial
over `ℝ` is one of the two Cantor polynomials, or has even total degree at least four.
-/

namespace FueterPolya

open MvPolynomial

/-- A pairing polynomial over `ℝ` is one of the two Cantor polynomials, or its total degree is
even and at least four. -/
theorem eq_cantor_or_even_totalDegree_of_pairing (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    P = cantorX ∨ P = cantorY ∨ (Even P.totalDegree ∧ 4 ≤ P.totalDegree) := by
  by_cases h2 : P.totalDegree ≤ 2
  · rcases fueterPolya_quadratic P h h2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · have hodd := not_odd_totalDegree_of_pairing P h
    rw [Nat.not_odd_iff_even] at hodd
    refine Or.inr (Or.inr ⟨hodd, ?_⟩)
    obtain ⟨k, hk⟩ := hodd
    omega

/-- The Fueter–Pólya classification follows from the exclusion of even total degrees at least
four. -/
theorem fueterPolyaConjecture_of_even
    (H : ∀ P : MvPolynomial (Fin 2) ℝ, Pairing P → Even P.totalDegree → P.totalDegree ≤ 2) :
    FueterPolyaConjecture := by
  refine fueterPolyaConjecture_of_degree_le_two fun P h => ?_
  rcases eq_cantor_or_even_totalDegree_of_pairing P h with h' | h' | ⟨he, _⟩
  · exact H P h (by
      by_contra hne
      exact not_odd_totalDegree_of_pairing P h (Nat.not_even_iff_odd.1 hne))
  · exact H P h (by
      by_contra hne
      exact not_odd_totalDegree_of_pairing P h (Nat.not_even_iff_odd.1 hne))
  · exact H P h he

end FueterPolya

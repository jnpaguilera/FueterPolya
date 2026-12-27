import FueterPolya.Cantor
import FueterPolya.RationalDescent
import FueterPolya.LowDegree
import FueterPolya.Quadratic.Main

/-!
# The quadratic classification over `ℝ` and the reduction to a degree bound
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- The quadratic Fueter–Pólya theorem: a pairing polynomial over `ℝ` of total degree at most
two is one of the two Cantor polynomials. -/
theorem fueterPolya_quadratic (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P)
    (hdeg : P.totalDegree ≤ 2) : P = cantorX ∨ P = cantorY := by
  obtain ⟨Q, rfl⟩ := exists_rat_of_natValued P ((pairing_iff P).1 h).1
  exact fueterPolya_quadratic_rat Q ((pairing_map_iff Q).1 h) (by rwa [totalDegree_map_rat] at hdeg)

/-- The Fueter–Pólya classification follows from the assertion that every pairing polynomial
has total degree at most two. -/
theorem fueterPolyaConjecture_of_degree_le_two
    (H : ∀ P : MvPolynomial (Fin 2) ℝ, Pairing P → P.totalDegree ≤ 2) :
    FueterPolyaConjecture := by
  intro P
  constructor
  · intro h
    exact fueterPolya_quadratic P h (H P h)
  · rintro (rfl | rfl)
    · exact pairing_cantorX
    · exact pairing_cantorY

/-- A pairing polynomial does not have total degree one (or zero). -/
theorem totalDegree_ne_one_of_pairing (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    P.totalDegree ≠ 1 := by
  have := two_le_totalDegree_of_pairing P h
  omega

end FueterPolya

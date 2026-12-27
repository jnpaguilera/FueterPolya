import Mathlib

/-!
# Pairing polynomials: basic definitions

A *pairing polynomial* is a bivariate polynomial whose evaluation restricts to a bijection
from pairs of natural numbers onto the natural numbers.  The definitions are stated over an
arbitrary commutative semiring so that they can be used both over `ℝ` and over `ℚ`.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The point `(x, y)` of the plane with natural-number coordinates. -/
def pt (R : Type*) [CommSemiring R] (x y : ℕ) : Fin 2 → R := ![(x : R), (y : R)]

/-- The set of points of the plane with natural-number coordinates. -/
def quadrant (R : Type*) [CommSemiring R] : Set (Fin 2 → R) :=
  {v | ∃ x y : ℕ, v = pt R x y}

/-- `P` takes natural-number values at all lattice points of the quadrant. -/
def NatValued (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ x y : ℕ, ∃ n : ℕ, eval (pt R x y) P = (n : R)

/-- `P` takes distinct values at distinct lattice points of the quadrant. -/
def InjOnQuadrant (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ x y x' y' : ℕ, eval (pt R x y) P = eval (pt R x' y') P → x = x' ∧ y = y'

/-- Every natural number is a value of `P` at a lattice point of the quadrant. -/
def SurjOnQuadrant (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ n : ℕ, ∃ x y : ℕ, eval (pt R x y) P = (n : R)

/-- A pairing polynomial: evaluation is a bijection from the quadrant lattice onto the
natural numbers (embedded in `R`). -/
def Pairing (P : MvPolynomial (Fin 2) R) : Prop :=
  Set.BijOn (fun v => eval v P) (quadrant R) (Set.range ((↑) : ℕ → R))

end FueterPolya

namespace FueterPolya

open MvPolynomial

/-- The Cantor polynomial `s (s + 1) / 2 + x`, where `s = x + y`. -/
def cantorX : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2) * ((X 0 + X 1) * (X 0 + X 1 + 1)) + X 0

/-- The Cantor polynomial `s (s + 1) / 2 + y`, where `s = x + y`. -/
def cantorY : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2) * ((X 0 + X 1) * (X 0 + X 1 + 1)) + X 1

/-- The Fueter–Pólya classification: the pairing polynomials over `ℝ` are exactly the two
Cantor polynomials. -/
def FueterPolyaConjecture : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℝ, Pairing P ↔ P = cantorX ∨ P = cantorY

end FueterPolya

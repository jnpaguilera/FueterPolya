import FueterPolya.Basic

/-!
# Polynomial coordinate charts and power-saving counts

A chart is an automorphism of the rational polynomial ring in two variables, viewed as a
polynomial change of coordinates of the plane with polynomial inverse.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- Bivariate rational polynomials. -/
abbrev Poly2 := MvPolynomial (Fin 2) ℚ

/-- A polynomial coordinate change of the plane with polynomial inverse.  For a chart `e` and a
polynomial `P` in the original coordinates, `e P` is `P` written in the chart coordinates. -/
abbrev Chart := Poly2 ≃ₐ[ℚ] Poly2

/-- The point of the original plane with chart coordinates `a`. -/
def Chart.toPt (e : Chart) (a : Fin 2 → ℚ) : Fin 2 → ℚ := fun i => eval a (e (X i))

/-- The chart coordinates of the point `b` of the original plane. -/
def Chart.invPt (e : Chart) (b : Fin 2 → ℚ) : Fin 2 → ℚ := fun i => eval b (e.symm (X i))

theorem Chart.eval_apply (e : Chart) (a : Fin 2 → ℚ) (P : Poly2) :
    eval a (e P) = eval (e.toPt a) P := by
  have h : (eval a : Poly2 →+* ℚ).comp (e : Poly2 →+* Poly2) = eval (e.toPt a) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have : e (C r) = C r := by
        rw [← MvPolynomial.algebraMap_eq]
        exact e.commutes r
      simp [this]
    · intro i
      simp [Chart.toPt]
  exact congrArg (fun f : Poly2 →+* ℚ => f P) h

theorem Chart.eval_symm_apply (e : Chart) (b : Fin 2 → ℚ) (P : Poly2) :
    eval b (e.symm P) = eval (e.invPt b) P :=
  Chart.eval_apply e.symm b P

theorem Chart.toPt_invPt (e : Chart) (b : Fin 2 → ℚ) : e.toPt (e.invPt b) = b := by
  funext i
  simp [Chart.toPt, ← Chart.eval_symm_apply]

theorem Chart.invPt_toPt (e : Chart) (a : Fin 2 → ℚ) : e.invPt (e.toPt a) = a := by
  funext i
  simp [Chart.invPt, ← Chart.eval_apply]

/-- Chart coordinates of the lattice point `(x, y)` of the quadrant. -/
def Chart.coord (e : Chart) (z : ℕ × ℕ) : Fin 2 → ℚ := e.invPt (pt ℚ z.1 z.2)

theorem Chart.eval_coord (e : Chart) (z : ℕ × ℕ) (P : Poly2) :
    eval (e.coord z) (e P) = eval (pt ℚ z.1 z.2) P := by
  rw [Chart.eval_apply, Chart.coord, Chart.toPt_invPt]

/-- The number of lattice points of the region `Reg` with `P ≤ N` is `O(N ^ (1 - κ))` for some
`κ > 0`. -/
def PowerSaving (P : Poly2) (Reg : Set (ℕ × ℕ)) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
    (∀ z ∈ T, z ∈ Reg ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ)) →
    (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ)

/-- The weighted degree of `F` for weights `(q, p)` on the two variables. -/
def wdeg (q p : ℕ) (F : Poly2) : ℕ := F.support.sup fun m => q * m 0 + p * m 1

/-- The face polynomial of `F` for weights `(q, p)`: the sum of `b_ij z ^ i` over the monomials
`b_ij v ^ i w ^ j` of maximal weight `q i + p j`. -/
def facePoly (q p : ℕ) (F : Poly2) : Polynomial ℚ :=
  ∑ m ∈ F.support.filter (fun m => q * m 0 + p * m 1 = wdeg q p F),
    Polynomial.monomial (m 0) (F.coeff m)

end FueterPolya

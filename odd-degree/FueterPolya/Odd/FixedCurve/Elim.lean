import FueterPolya.Branches.Sign
import FueterPolya.Odd.Chart

/-!
# Elimination along a plane curve

Along the zero set of a nonzero bivariate polynomial `G`, the value of a second polynomial `P`
and either coordinate satisfy a nontrivial polynomial relation.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- A rational bivariate polynomial as a real polynomial in the second variable with
coefficients polynomial in the first variable. -/
def toBiv : Poly2 →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom ((C.comp C).comp (algebraMap ℚ ℝ)) ![C X, X]

/-- A rational bivariate polynomial as a real polynomial in the first variable with
coefficients polynomial in the second variable. -/
def toBivSwap : Poly2 →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom ((C.comp C).comp (algebraMap ℚ ℝ)) ![X, C X]

theorem toBiv_C (q : ℚ) : toBiv (MvPolynomial.C q) = C (C (q : ℝ)) := by
  simp [toBiv]

theorem toBiv_X0 : toBiv (MvPolynomial.X 0) = C X := by
  rw [toBiv, MvPolynomial.eval₂Hom_X']
  rfl

theorem toBiv_X1 : toBiv (MvPolynomial.X 1) = X := by
  rw [toBiv, MvPolynomial.eval₂Hom_X']
  rfl

theorem toBivSwap_C (q : ℚ) : toBivSwap (MvPolynomial.C q) = C (C (q : ℝ)) := by
  simp [toBivSwap]

theorem toBivSwap_X0 : toBivSwap (MvPolynomial.X 0) = X := by
  rw [toBivSwap, MvPolynomial.eval₂Hom_X']
  rfl

theorem toBivSwap_X1 : toBivSwap (MvPolynomial.X 1) = C X := by
  rw [toBivSwap, MvPolynomial.eval₂Hom_X']
  rfl

theorem evalEval_toBiv (G : Poly2) (a b : ℝ) :
    (toBiv G).evalEval a b = MvPolynomial.aeval ![a, b] G := by
  have hX : ∀ i : Fin 2, (toBiv (MvPolynomial.X i)).evalEval a b = ![a, b] i := by
    rw [Fin.forall_fin_two]
    exact ⟨by rw [toBiv_X0, evalEval_C, eval_X]; rfl, by rw [toBiv_X1, evalEval_X]; rfl⟩
  induction G using MvPolynomial.induction_on with
  | C q => rw [toBiv_C, evalEval_CC, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [RingHom.map_add, evalEval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [RingHom.map_mul, evalEval_mul, hp, hX, map_mul, MvPolynomial.aeval_X]

theorem evalEval_toBivSwap (G : Poly2) (a b : ℝ) :
    (toBivSwap G).evalEval b a = MvPolynomial.aeval ![a, b] G := by
  have hX : ∀ i : Fin 2, (toBivSwap (MvPolynomial.X i)).evalEval b a = ![a, b] i := by
    rw [Fin.forall_fin_two]
    exact ⟨by rw [toBivSwap_X0, evalEval_X]; rfl, by rw [toBivSwap_X1, evalEval_C, eval_X]; rfl⟩
  induction G using MvPolynomial.induction_on with
  | C q => rw [toBivSwap_C, evalEval_CC, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [RingHom.map_add, evalEval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [RingHom.map_mul, evalEval_mul, hp, hX, map_mul, MvPolynomial.aeval_X]

theorem aeval_ratCast (G : Poly2) (a b : ℚ) :
    MvPolynomial.aeval ![(a : ℝ), (b : ℝ)] G = ((MvPolynomial.eval ![a, b] G : ℚ) : ℝ) := by
  induction G using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Rat.cast_mul]
    congr 1
    fin_cases i <;> simp

theorem eq_zero_of_aeval_eq_zero {G : Poly2}
    (h : ∀ a b : ℚ, MvPolynomial.aeval ![(a : ℝ), (b : ℝ)] G = 0) : G = 0 := by
  apply MvPolynomial.funext
  intro x
  have h1 := h (x 0) (x 1)
  rw [aeval_ratCast] at h1
  have h2 : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h2, map_zero]
  exact_mod_cast h1

theorem toBiv_ne_zero {G : Poly2} (hG : G ≠ 0) : toBiv G ≠ 0 := by
  intro h
  apply hG
  apply eq_zero_of_aeval_eq_zero
  intro a b
  rw [← evalEval_toBiv, h, evalEval_zero]

theorem toBivSwap_ne_zero {G : Poly2} (hG : G ≠ 0) : toBivSwap G ≠ 0 := by
  intro h
  apply hG
  apply eq_zero_of_aeval_eq_zero
  intro a b
  rw [← evalEval_toBivSwap, h, evalEval_zero]

theorem evalEval_swap (p : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    (Bivariate.swap p).evalEval x y = p.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y p
  rw [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h
  exact h

/-- **Elimination.**  On the real zero set of `G`, each coordinate is a zero of a fixed nonzero
polynomial whose coefficients are polynomials in the value of `P`. -/
theorem exists_elimination (P : Poly2) {G : Poly2} (hG : G ≠ 0) :
    ∃ Φx Φy : Polynomial (Polynomial ℝ), Φx ≠ 0 ∧ Φy ≠ 0 ∧
      ∀ a b : ℝ, MvPolynomial.aeval ![a, b] G = 0 →
        Φx.evalEval (MvPolynomial.aeval ![a, b] P) a = 0 ∧
        Φy.evalEval (MvPolynomial.aeval ![a, b] P) b = 0 := by
  obtain ⟨ax, hax, hx⟩ := exists_relation (toBiv_ne_zero hG) (toBiv P)
  obtain ⟨ay, hay, hy⟩ := exists_relation (toBivSwap_ne_zero hG) (toBivSwap P)
  refine ⟨Bivariate.swap ax, Bivariate.swap ay, ?_, ?_, fun a b h => ⟨?_, ?_⟩⟩
  · exact fun h => hax (by simpa using h)
  · exact fun h => hay (by simpa using h)
  · rw [evalEval_swap, ← evalEval_toBiv]
    exact hx a b (by rw [evalEval_toBiv]; exact h)
  · rw [evalEval_swap, ← evalEval_toBivSwap]
    exact hy b a (by rw [evalEval_toBivSwap]; exact h)

end

end FueterPolya

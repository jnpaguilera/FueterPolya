import FueterPolya.Quadratic.Mixed
import FueterPolya.Quadratic.NormalForm
import FueterPolya.Cantor

/-!
# The quadratic Fueter–Pólya theorem over `ℚ`

A rational pairing polynomial of total degree at most two is one of the two Cantor
polynomials.
-/

namespace FueterPolya

open MvPolynomial

namespace Quadratic

theorem eval_pt_map_rat (Q : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    eval (pt ℝ x y) (map (algebraMap ℚ ℝ) Q) = ((eval (pt ℚ x y) Q : ℚ) : ℝ) := by
  have h := eval₂_comp_left (algebraMap ℚ ℝ) (RingHom.id ℚ) (pt ℚ x y) Q
  have hpt : (algebraMap ℚ ℝ) ∘ pt ℚ x y = pt ℝ x y := by
    funext i
    fin_cases i <;> simp [pt]
  rw [eval_map, ← hpt, RingHom.comp_id] at *
  exact h.symm

/-- Two real bivariate polynomials agreeing on the quadrant lattice are equal. -/
theorem eq_of_eval_pt_eq (P P' : MvPolynomial (Fin 2) ℝ)
    (h : ∀ x y : ℕ, eval (pt ℝ x y) P = eval (pt ℝ x y) P') : P = P' := by
  apply funext_set (fun _ => Set.range ((↑) : ℕ → ℝ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro v hv
  obtain ⟨x, hx⟩ := hv 0 (Set.mem_univ _)
  obtain ⟨y, hy⟩ := hv 1 (Set.mem_univ _)
  have : v = pt ℝ x y := by
    funext i
    fin_cases i
    · exact hx.symm
    · exact hy.symm
  rw [this]
  exact h x y

end Quadratic

open Quadratic in
/-- The quadratic Fueter–Pólya theorem for rational polynomials. -/
theorem fueterPolya_quadratic_rat (Q : MvPolynomial (Fin 2) ℚ)
    (h : Pairing Q) (hdeg : Q.totalDegree ≤ 2) :
    MvPolynomial.map (algebraMap ℚ ℝ) Q = cantorX ∨
      MvPolynomial.map (algebraMap ℚ ℝ) Q = cantorY := by
  obtain ⟨a, b, c, d, e, f, F, hQP, hF⟩ := exists_quadPairing Q h hdeg
  rcases hQP.classify with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · left
    apply eq_of_eval_pt_eq
    intro x y
    rw [eval_pt_map_rat, hF, eval_cantorX]
    have h1 := hQP.eq x y
    have h2 : (2 * tri (x + y) : ℤ) = ((x : ℤ) + y) * ((x : ℤ) + y + 1) := by
      exact_mod_cast two_mul_tri (x + y)
    have h3 : (F x y : ℤ) = (cantorFun x y : ℤ) := by
      unfold cantorFun
      push_cast
      linarith
    have h4 : F x y = cantorFun x y := by exact_mod_cast h3
    rw [h4]
    norm_cast
  · right
    apply eq_of_eval_pt_eq
    intro x y
    rw [eval_pt_map_rat, hF, eval_cantorY]
    have h1 := hQP.eq x y
    have h2 : (2 * tri (y + x) : ℤ) = ((y : ℤ) + x) * ((y : ℤ) + x + 1) := by
      exact_mod_cast two_mul_tri (y + x)
    have h3 : (F x y : ℤ) = (cantorFun y x : ℤ) := by
      unfold cantorFun
      push_cast
      linarith
    have h4 : F x y = cantorFun y x := by exact_mod_cast h3
    rw [h4]
    norm_cast

end FueterPolya

import FueterPolya.Affine

/-!
# Arithmetic progressions on rational polynomial curves

Integrality along arithmetic progressions and eventual nonnegativity for rational polynomials,
and compatibility of restriction to a curve with reparametrisation.
-/

noncomputable section

namespace FueterPolya

open Polynomial

/-- A positive integer multiple of a rational polynomial has integer coefficients. -/
theorem exists_int_multiple_poly (f : ℚ[X]) :
    ∃ (D : ℕ) (fz : ℤ[X]), 0 < D ∧ fz.map (Int.castRingHom ℚ) = C (D : ℚ) * f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D1, P1, h1, e1⟩ := hp
    obtain ⟨D2, P2, h2, e2⟩ := hq
    refine ⟨D1 * D2, C (D2 : ℤ) * P1 + C (D1 : ℤ) * P2, Nat.mul_pos h1 h2, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, e1, e2, Nat.cast_mul,
      Polynomial.map_natCast, C_mul, map_natCast]
    ring
  | monomial n q =>
    refine ⟨q.den, monomial n q.num, q.den_pos, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]

/-- Along a suitable arithmetic progression of integers the values of a rational polynomial
differ by integers. -/
theorem exists_progression_int (f : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ T j : ℕ, ∃ k : ℤ,
      f.eval ((T : ℚ) + D * j) = f.eval (T : ℚ) + k := by
  obtain ⟨D, fz, hD, hfz⟩ := exists_int_multiple_poly f
  refine ⟨D, hD, fun T j => ?_⟩
  have key : ∀ z : ℤ, (D : ℚ) * f.eval (z : ℚ) = ((fz.eval z : ℤ) : ℚ) := by
    intro z
    have h1 := congrArg (Polynomial.eval (z : ℚ)) hfz
    rw [eval_mul, eval_C] at h1
    rw [← h1, ← eq_intCast (Int.castRingHom ℚ) z, eval_map, eval₂_at_apply]
    simp
  obtain ⟨k, hk⟩ : (D : ℤ) ∣ fz.eval ((T : ℤ) + D * j) - fz.eval (T : ℤ) :=
    Dvd.dvd.trans ⟨(j : ℤ), by ring⟩ (sub_dvd_eval_sub _ _ fz)
  refine ⟨k, ?_⟩
  have e1 := key ((T : ℤ) + D * j)
  have e0 := key (T : ℤ)
  have hk' : ((fz.eval ((T : ℤ) + D * j) : ℤ) : ℚ) = ((fz.eval (T : ℤ) : ℤ) : ℚ) + D * k := by
    have : fz.eval ((T : ℤ) + D * j) = fz.eval (T : ℤ) + D * k := by linarith
    rw [this]; push_cast; ring
  rw [← e1, ← e0] at hk'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply mul_left_cancel₀ hD'
  push_cast at hk'
  linarith

/-- A rational polynomial that is nonnegative at arbitrarily large arguments is eventually
nonnegative. -/
theorem eventually_nonneg_of_frequently (f : ℚ[X])
    (h : ∀ K : ℕ, ∃ T : ℚ, (K : ℚ) ≤ T ∧ 0 ≤ f.eval T) :
    ∃ M : ℕ, ∀ x : ℚ, (M : ℚ) ≤ x → 0 ≤ f.eval x := by
  by_cases hdeg : 0 < f.degree
  · rcases le_total 0 f.leadingCoeff with hl | hl
    · have ht := f.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
      exact ⟨⌈M⌉₊, fun x hx => hM x ((Nat.le_ceil M).trans hx)⟩
    · exfalso
      have ht := f.tendsto_atBot_of_leadingCoeff_nonpos hdeg hl
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_atBot 0)
      obtain ⟨T, hT, hT0⟩ := h ⌈M⌉₊
      exact absurd (hM T ((Nat.le_ceil M).trans hT)) (not_lt.2 hT0)
  · have hc := eq_C_of_degree_le_zero (not_lt.1 hdeg)
    obtain ⟨T, -, hT0⟩ := h 0
    rw [hc, eval_C] at hT0
    exact ⟨0, fun x _ => by rw [hc, eval_C]; exact hT0⟩

/-- Restriction to a curve commutes with reparametrisation of the curve. -/
theorem aeval_comp_pair (P : MvPolynomial (Fin 2) ℚ) (A B L : ℚ[X]) :
    MvPolynomial.aeval ![A.comp L, B.comp L] P = (MvPolynomial.aeval ![A, B] P).comp L := by
  apply Polynomial.funext
  intro q
  simp only [eval_aeval_pair, eval_comp]

end FueterPolya

import FueterPolya.Defs

/-!
# The two Cantor polynomials are pairing polynomials

On each antidiagonal `x + y = s` the Cantor polynomials enumerate the interval between two
consecutive triangular numbers.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- The triangular number `s (s + 1) / 2`. -/
def tri (s : ℕ) : ℕ := s * (s + 1) / 2

theorem two_mul_tri (s : ℕ) : 2 * tri s = s * (s + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self s)

theorem tri_succ (s : ℕ) : tri (s + 1) = tri s + s + 1 := by
  have h1 := two_mul_tri s
  have h2 := two_mul_tri (s + 1)
  have h3 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * s + 2 := by ring
  linarith

theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun s => by rw [tri_succ]; omega

/-- The Cantor pairing function `(x, y) ↦ s (s + 1) / 2 + x` with `s = x + y`. -/
def cantorFun (x y : ℕ) : ℕ := tri (x + y) + x

theorem cantorFun_injective {x y x' y' : ℕ} (h : cantorFun x y = cantorFun x' y') :
    x = x' ∧ y = y' := by
  unfold cantorFun at h
  have key : ∀ a b a' b' : ℕ, tri (a + b) + a = tri (a' + b') + a' → ¬ a + b < a' + b' := by
    intro a b a' b' hab hlt
    have h1 : tri (a + b + 1) ≤ tri (a' + b') := tri_mono hlt
    rw [tri_succ] at h1
    omega
  have hs : x + y = x' + y' := by
    have h1 := key x y x' y' h
    have h2 := key x' y' x y h.symm
    omega
  rw [hs] at h
  omega

theorem cantorFun_surjective (n : ℕ) : ∃ x y : ℕ, cantorFun x y = n := by
  induction n with
  | zero => exact ⟨0, 0, by simp [cantorFun, tri]⟩
  | succ n ih =>
    obtain ⟨x, y, h⟩ := ih
    unfold cantorFun at h ⊢
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      refine ⟨0, x + 1, ?_⟩
      have := tri_succ x
      simp only [Nat.zero_add, Nat.add_zero] at *
      omega
    · refine ⟨x + 1, y - 1, ?_⟩
      have : x + 1 + (y - 1) = x + y := by omega
      rw [this]
      omega

/-- A polynomial whose values on the quadrant lattice are given by a bijection
`ℕ × ℕ → ℕ` is a pairing polynomial. -/
theorem pairing_of_fun {R : Type*} [CommSemiring R] [CharZero R] (P : MvPolynomial (Fin 2) R)
    (f : ℕ → ℕ → ℕ) (hf : ∀ x y : ℕ, eval (pt R x y) P = (f x y : R))
    (hinj : ∀ x y x' y' : ℕ, f x y = f x' y' → x = x' ∧ y = y')
    (hsurj : ∀ n : ℕ, ∃ x y : ℕ, f x y = n) : Pairing P := by
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨x, y, rfl⟩
    exact ⟨f x y, (hf x y).symm⟩
  · rintro v ⟨x, y, rfl⟩ w ⟨x', y', rfl⟩ h
    simp only [hf] at h
    obtain ⟨rfl, rfl⟩ := hinj x y x' y' (Nat.cast_injective h)
    rfl
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, y, h⟩ := hsurj n
    exact ⟨pt R x y, ⟨x, y, rfl⟩, by simp [hf, h]⟩

theorem eval_cantorX (x y : ℕ) : eval (pt ℝ x y) cantorX = (cantorFun x y : ℝ) := by
  have h : (2 : ℝ) * (tri (x + y) : ℝ) = ((x : ℝ) + y) * ((x : ℝ) + y + 1) := by
    exact_mod_cast two_mul_tri (x + y)
  simp only [cantorX, pt, cantorFun, map_add, map_mul, eval_C, eval_X, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
  linarith

theorem eval_cantorY (x y : ℕ) : eval (pt ℝ x y) cantorY = (cantorFun y x : ℝ) := by
  have h : (2 : ℝ) * (tri (y + x) : ℝ) = ((x : ℝ) + y) * ((x : ℝ) + y + 1) := by
    rw [add_comm y x]; exact_mod_cast two_mul_tri (x + y)
  simp only [cantorY, pt, cantorFun, map_add, map_mul, eval_C, eval_X, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
  linarith

/-- The Cantor polynomial `s (s + 1) / 2 + x` is a pairing polynomial. -/
theorem pairing_cantorX : Pairing cantorX :=
  pairing_of_fun cantorX cantorFun eval_cantorX
    (fun _ _ _ _ h => cantorFun_injective h) cantorFun_surjective

/-- The Cantor polynomial `s (s + 1) / 2 + y` is a pairing polynomial. -/
theorem pairing_cantorY : Pairing cantorY :=
  pairing_of_fun cantorY (fun x y => cantorFun y x) eval_cantorY
    (fun _ _ _ _ h => (cantorFun_injective h).symm)
    (fun n => let ⟨x, y, h⟩ := cantorFun_surjective n; ⟨y, x, h⟩)

end FueterPolya

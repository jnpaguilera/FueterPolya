import FueterPolya.Quadratic.Setup

/-!
# Quadratic pairing functions with quadratic part `(x + y)²`

Once the quadratic part is known to be `(x + y)²`, collisions between adjacent antidiagonals
and a missed value determine the linear part.
-/

namespace FueterPolya.Quadratic

variable {d e f : ℤ} {F : ℕ → ℕ → ℕ}

theorem QuadPairing.odd_coeffs (h : QuadPairing 1 1 1 d e f F) :
    (∃ k : ℤ, d = 2 * k - 1) ∧ (∃ k : ℤ, e = 2 * k - 1) := by
  have h00 := h.eq 0 0
  have h10 := h.eq 1 0
  have h01 := h.eq 0 1
  simp at h00 h10 h01
  exact ⟨⟨(F 1 0 : ℤ) - F 0 0, by linarith⟩, ⟨(F 0 1 : ℤ) - F 0 0, by linarith⟩⟩

theorem QuadPairing.diff_lt_four (h : QuadPairing 1 1 1 d e f F) : d - e < 4 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨kd, hkd⟩, ⟨k0, hk0⟩⟩ := h.odd_coeffs
  obtain ⟨j, hj', hj0⟩ : ∃ j : ℕ, k0 + 1 ≤ (j : ℤ) ∧ (1 : ℤ) ≤ (j : ℤ) :=
    ⟨k0.toNat + 1, by omega, by omega⟩
  have hδ : 2 ≤ kd - k0 := by omega
  have hk : 0 ≤ (kd - k0 - 1) * (j : ℤ) - k0 := by nlinarith
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le hk
  have h1 := h.eq j K
  have h2 := h.eq 0 (j + K + 1)
  have h3 : F j K = F 0 (j + K + 1) := by
    zify
    have : 2 * (F j K : ℤ) = 2 * (F 0 (j + K + 1) : ℤ) := by
      rw [h1, h2]
      push_cast
      rw [← hK, hkd, hk0]
      ring
    linarith
  have := (h.inj _ _ _ _ h3).1
  omega

/-- If `d = e + 2` then `F` is the Cantor function. -/
theorem QuadPairing.coeffs_of_diff_two (h : QuadPairing 1 1 1 (e + 2) e f F) :
    e = 1 ∧ f = 0 := by
  obtain ⟨-, ⟨k0, hk0⟩⟩ := h.odd_coeffs
  have he1 : 1 ≤ e := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k0 by omega)
    have h1 := h.eq 0 m
    have h2 := h.eq 0 (m + 1)
    have h3 : F 0 (m + 1) = F 0 m := by
      zify
      have : 2 * (F 0 (m + 1) : ℤ) = 2 * (F 0 m : ℤ) := by
        rw [h1, h2]
        push_cast
        rw [hk0, ← hm]
        ring
      linarith
    have := (h.inj _ _ _ _ h3).2
    omega
  have he2 : e ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have he3 : 3 ≤ e := by omega
    obtain ⟨x, y, hxy⟩ := h.surj (F 0 0 + 1)
    have h1 := h.eq x y
    have h2 := h.f_eq
    rw [hxy] at h1
    push_cast at h1
    have hx : (0 : ℤ) ≤ x := by positivity
    have hy : (0 : ℤ) ≤ y := by positivity
    have h3 : ((x : ℤ) + y) ^ 2 + (e + 2) * x + e * y = 2 := by linarith
    rcases Nat.eq_zero_or_pos (x + y) with h0 | h0
    · have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0 hy0
      simp at h3
    · have h4 : (1 : ℤ) ≤ (x : ℤ) + y := by exact_mod_cast h0
      have h5 : 3 * ((x : ℤ) + y) ≤ (e + 2) * x + e * y := by nlinarith
      nlinarith
  have he : e = 1 := le_antisymm he2 he1
  refine ⟨he, ?_⟩
  subst he
  have h2 := h.f_eq
  obtain ⟨x, y, hxy⟩ := h.surj 0
  have h1 := h.eq x y
  rw [hxy] at h1
  push_cast at h1
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  have hF : (0 : ℤ) ≤ F 0 0 := by positivity
  nlinarith [sq_nonneg ((x : ℤ) + y)]

/-- The linear part of a quadratic pairing function with quadratic part `(x + y)²`. -/
theorem QuadPairing.coeffs (h : QuadPairing 1 1 1 d e f F) :
    (d = 3 ∧ e = 1 ∧ f = 0) ∨ (d = 1 ∧ e = 3 ∧ f = 0) := by
  obtain ⟨⟨kd, hkd⟩, ⟨ke, hke⟩⟩ := h.odd_coeffs
  have h1 := h.diff_lt_four
  have h2 := h.swap.diff_lt_four
  have hne : d ≠ e := by
    intro hde
    have h10 := h.eq 1 0
    have h01 := h.eq 0 1
    have : F 1 0 = F 0 1 := by
      zify
      have : 2 * (F 1 0 : ℤ) = 2 * (F 0 1 : ℤ) := by
        rw [h10, h01, hde]; push_cast; ring
      linarith
    have := (h.inj _ _ _ _ this).1
    omega
  have hcases : d = e + 2 ∨ e = d + 2 := by omega
  rcases hcases with hd | he
  · subst hd
    obtain ⟨h3, h4⟩ := h.coeffs_of_diff_two
    left; omega
  · subst he
    obtain ⟨h3, h4⟩ := h.swap.coeffs_of_diff_two
    right; omega

end FueterPolya.Quadratic

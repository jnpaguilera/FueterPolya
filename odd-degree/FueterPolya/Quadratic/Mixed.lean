import FueterPolya.Quadratic.Discriminant
import FueterPolya.Quadratic.Diagonals

/-!
# The quadratic part of a quadratic pairing function is `(x + y)²`

With vanishing discriminant the set `{F ≤ n}` lies in a triangle `a x + b y ≤ S`, and counting
the lattice points of that triangle forces `b = 1`.
-/

namespace FueterPolya.Quadratic

open Finset

theorem two_mul_sum_affine (K α : ℤ) (n : ℕ) :
    2 * ∑ x ∈ range n, (K - α * x) = 2 * n * K - α * (n : ℤ) ^ 2 + α * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- An upper bound for the number of lattice points in a triangle. -/
theorem card_le_triangle (α β S : ℕ) (hα : 0 < α) (hβ : 0 < β) (P : Finset (ℕ × ℕ))
    (hP : ∀ q ∈ P, α * q.1 + β * q.2 ≤ S) :
    8 * α * β * P.card ≤ (2 * S + 2 * β + α) ^ 2 := by
  set X := S / α with hX
  set Sg := (range (X + 1)).sigma (fun x => range ((S - α * x) / β + 1)) with hSg
  have h1 : P.card ≤ Sg.card := by
    apply Finset.card_le_card_of_injOn (fun q => (⟨q.1, q.2⟩ : Σ _ : ℕ, ℕ))
    · intro q hq
      have := hP q hq
      simp only [hSg, coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio]
      have hq1 : q.1 ≤ S / α := (Nat.le_div_iff_mul_le hα).2 (by nlinarith)
      have hq2 : q.2 ≤ (S - α * q.1) / β := (Nat.le_div_iff_mul_le hβ).2 (by
        have : q.2 * β = β * q.2 := mul_comm _ _
        omega)
      exact ⟨by omega, by omega⟩
    · intro q _ q' _ hqq
      simp only [Sigma.mk.injEq, heq_eq_eq] at hqq
      exact Prod.ext hqq.1 hqq.2
  have h2 : ((β * Sg.card : ℕ) : ℤ) ≤ ∑ x ∈ range (X + 1), (((S : ℤ) + β) - α * x) := by
    rw [hSg, card_sigma, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [card_range]
    have hx' : x ≤ S / α := by have := mem_range.1 hx; omega
    have hαx : α * x ≤ S := by
      have := (Nat.le_div_iff_mul_le hα).1 hx'
      linarith
    have h3 : β * ((S - α * x) / β) ≤ S - α * x := Nat.mul_div_le _ _
    have h4 : β * ((S - α * x) / β + 1) + α * x ≤ S + β := by
      have : β * ((S - α * x) / β + 1) = β * ((S - α * x) / β) + β := by ring
      omega
    obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (S - α * x) / β + 1 := ⟨_, rfl⟩
    rw [← hu] at h4 ⊢
    have h5 : ((β * u + α * x : ℕ) : ℤ) ≤ ((S + β : ℕ) : ℤ) := by
      exact_mod_cast h4
    push_cast at h5 ⊢
    linarith
  have h3 := two_mul_sum_affine ((S : ℤ) + β) α (X + 1)
  have h4 : ((8 * α * β * P.card : ℕ) : ℤ) ≤ ((2 * S + 2 * β + α : ℕ) : ℤ) ^ 2 := by
    have h5 : ((P.card : ℕ) : ℤ) ≤ (Sg.card : ℤ) := by exact_mod_cast h1
    have h6 : (β : ℤ) * P.card ≤ β * Sg.card :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    push_cast at h2 h3 ⊢
    set w : ℤ := α * ((X : ℤ) + 1) with hw
    have h7 : 4 * (α : ℤ) * (2 * ∑ x ∈ range (X + 1), (((S : ℤ) + β) - α * x))
        = 4 * w * ((2 * S + 2 * β + α) - w) := by
      rw [h3, hw]; ring
    have h8 : 4 * w * ((2 * (S : ℤ) + 2 * β + α) - w) ≤ (2 * (S : ℤ) + 2 * β + α) ^ 2 := by
      nlinarith [sq_nonneg ((2 * (S : ℤ) + 2 * β + α) - 2 * w)]
    have h9 : 4 * (α : ℤ) * (2 * ((β : ℤ) * P.card))
        ≤ 4 * (α : ℤ) * (2 * ∑ x ∈ range (X + 1), (((S : ℤ) + β) - α * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (8 : ℤ) * α * β * P.card = 4 * (α : ℤ) * (2 * ((β : ℤ) * P.card)) := by ring
      _ ≤ _ := h9
      _ = _ := h7
      _ ≤ _ := h8
  exact_mod_cast h4

variable {a b c d e f : ℤ} {F : ℕ → ℕ → ℕ}

theorem QuadPairing.b_pos (h : QuadPairing a b c d e f F) : 0 < b := by
  have ha := h.a_pos
  have hc := h.c_pos
  have hdisc := h.disc_zero
  have hac : 0 < a * c := mul_pos ha hc
  rcases h.b_cases with hb | hb
  · rcases hb.eq_or_lt with h0 | h0
    · rw [← h0] at hdisc
      simp at hdisc
      omega
    · exact h0
  · omega

theorem QuadPairing.b_eq_one (h : QuadPairing a b c d e f F) : b = 1 := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hdisc := h.disc_zero
  by_contra hne
  have hb2 : 2 ≤ b := by omega
  obtain ⟨α, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  obtain ⟨β, rfl⟩ := Int.eq_ofNat_of_zero_le hb.le
  have hα : 0 < α := by exact_mod_cast ha
  have hβ : 2 ≤ β := by exact_mod_cast hb2
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ |d| + |e| + |f| by positivity)
  have hbound : ∀ T : ℕ, ∀ q ∈ h.pts (2 * α * T ^ 2),
      α * q.1 + β * q.2 ≤ 2 * α * T + α * M + 1 := by
    intro T q hq
    rw [h.mem_pts] at hq
    have hF : (F q.1 q.2 : ℤ) ≤ 2 * α * (T : ℤ) ^ 2 := by exact_mod_cast hq
    have heq := h.eq q.1 q.2
    set x : ℤ := (q.1 : ℤ) with hx
    set y : ℤ := (q.2 : ℤ) with hy
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 ≤ y := by positivity
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = α * x + β * y := ⟨_, rfl⟩
    have hα1 : (1 : ℤ) ≤ α := by exact_mod_cast hα
    have hβ1 : (1 : ℤ) ≤ β := by linarith
    have hxs : x ≤ s := by
      have : 1 * x ≤ α * x := mul_le_mul_of_nonneg_right hα1 hx0
      have : 0 ≤ (β : ℤ) * y := by positivity
      linarith
    have hys : y ≤ s := by
      have : 1 * y ≤ β * y := mul_le_mul_of_nonneg_right hβ1 hy0
      have : 0 ≤ (α : ℤ) * x := by positivity
      linarith
    have hs0 : 0 ≤ s := by linarith
    have hsq : s ^ 2 = α * (α * x ^ 2 + 2 * β * x * y + c * y ^ 2) := by
      rw [hs]; linear_combination y ^ 2 * hdisc
    have h1 : -d * x ≤ |d| * s :=
      (mul_le_mul_of_nonneg_right (neg_le_abs d) hx0).trans
        (mul_le_mul_of_nonneg_left hxs (abs_nonneg d))
    have h2 : -e * y ≤ |e| * s :=
      (mul_le_mul_of_nonneg_right (neg_le_abs e) hy0).trans
        (mul_le_mul_of_nonneg_left hys (abs_nonneg e))
    have h3 : -f ≤ |f| := neg_le_abs f
    have h4 : 0 ≤ |f| * s := mul_nonneg (abs_nonneg f) hs0
    have hMs : (M : ℤ) * s = |d| * s + |e| * s + |f| * s := by rw [← hM]; ring
    have hd0 := abs_nonneg d
    have he0 := abs_nonneg e
    have hq1 : α * x ^ 2 + 2 * β * x * y + c * y ^ 2 ≤ 4 * α * (T : ℤ) ^ 2 + M * s + M := by
      linarith
    have hmain : s ^ 2 ≤ 4 * (α : ℤ) ^ 2 * (T : ℤ) ^ 2 + α * M * s + α * M := by
      rw [hsq]
      have := mul_le_mul_of_nonneg_left hq1 (show (0 : ℤ) ≤ α by positivity)
      linarith
    have hle : s ≤ 2 * α * T + α * M + 1 := by
      by_contra hcon
      push Not at hcon
      have hαT : (0 : ℤ) ≤ 2 * α * T := by positivity
      have hαM : (0 : ℤ) ≤ α * M := by positivity
      have h5 : (2 * α * T + α * M + 2) * s ≤ s * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs0
      have h6 : 2 * (α : ℤ) * T * (2 * α * T) ≤ 2 * α * T * s :=
        mul_le_mul_of_nonneg_left (by linarith) hαT
      nlinarith
    have : ((α * q.1 + β * q.2 : ℕ) : ℤ) ≤ ((2 * α * T + α * M + 1 : ℕ) : ℤ) := by
      push_cast
      rw [← hs]
      exact hle
    exact_mod_cast this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * α * M + 2 + 2 * β + α := ⟨_, rfl⟩
  have hcount := card_le_triangle α β _ hα (by omega) _ (hbound K)
  rw [h.card_pts] at hcount
  have h1 : 2 * (2 * α * K + α * M + 1) + 2 * β + α = 4 * α * K + K := by rw [hK]; ring
  rw [h1] at hcount
  have h2 : 8 * α * 2 * (2 * α * K ^ 2 + 1) ≤ 8 * α * β * (2 * α * K ^ 2 + 1) := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ hβ
  have h3 : α * K ^ 2 ≤ α ^ 2 * K ^ 2 := by
    apply Nat.mul_le_mul_right
    nlinarith
  have h4 : K ^ 2 ≤ α * K ^ 2 := by nlinarith
  have h5 : (4 * α * K + K) ^ 2 = 16 * (α ^ 2 * K ^ 2) + 8 * (α * K ^ 2) + K ^ 2 := by ring
  have h6 : 8 * α * 2 * (2 * α * K ^ 2 + 1) = 32 * (α ^ 2 * K ^ 2) + 16 * α := by ring
  omega

/-- The quadratic part of a quadratic pairing function is `(x + y)²`. -/
theorem QuadPairing.abc_eq_one (h : QuadPairing a b c d e f F) : a = 1 ∧ b = 1 ∧ c = 1 := by
  have ha := h.a_pos
  have hc := h.c_pos
  have hb := h.b_eq_one
  have hdisc := h.disc_zero
  rw [hb] at hdisc
  have ha1 : a ≤ 1 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  exact ⟨by omega, hb, by omega⟩

/-- Classification of quadratic pairing functions. -/
theorem QuadPairing.classify (h : QuadPairing a b c d e f F) :
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 3 ∧ e = 1 ∧ f = 0) ∨
      (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 3 ∧ f = 0) := by
  obtain ⟨rfl, rfl, rfl⟩ := h.abc_eq_one
  rcases h.coeffs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨rfl, rfl, rfl, h1, h2, h3⟩
  · exact Or.inr ⟨rfl, rfl, rfl, h1, h2, h3⟩

end FueterPolya.Quadratic

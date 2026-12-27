import FueterPolya.Defs

/-!
# Quadratic pairing functions: setup and positivity

A quadratic pairing function is a bijection `F : ℕ × ℕ → ℕ` such that `2 F` is given by a
quadratic polynomial with integer coefficients.  This file proves that the quadratic form of
such a function is positive on the quadrant.
-/

namespace FueterPolya.Quadratic

/-- `F` is a bijection `ℕ × ℕ → ℕ` with
`2 F x y = a x² + 2 b x y + c y² + d x + e y + f`. -/
structure QuadPairing (a b c d e f : ℤ) (F : ℕ → ℕ → ℕ) : Prop where
  eq : ∀ x y : ℕ,
    2 * (F x y : ℤ) = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 + d * x + e * y + f
  inj : ∀ x y x' y' : ℕ, F x y = F x' y' → x = x' ∧ y = y'
  surj : ∀ n : ℕ, ∃ x y : ℕ, F x y = n

variable {a b c d e f : ℤ} {F : ℕ → ℕ → ℕ}

theorem not_bounded_of_injective (g : ℕ → ℕ) (hg : Function.Injective g) (M : ℕ)
    (hb : ∀ i, g i ≤ M) : False :=
  Set.infinite_range_of_injective hg
    ((Set.finite_Iic M).subset (Set.range_subset_iff.2 hb))

theorem QuadPairing.swap (h : QuadPairing a b c d e f F) :
    QuadPairing c b a e d f (fun x y => F y x) where
  eq x y := by rw [h.eq y x]; ring
  inj x y x' y' hxy := (h.inj y x y' x' hxy).symm
  surj n := let ⟨x, y, hxy⟩ := h.surj n; ⟨y, x, hxy⟩

theorem QuadPairing.f_eq (h : QuadPairing a b c d e f F) : f = 2 * (F 0 0 : ℤ) := by
  have := h.eq 0 0
  simp at this
  linarith

/-- A quadratic pairing function is not affine along a lattice ray through the origin. -/
theorem QuadPairing.ray_false (h : QuadPairing a b c d e f F) (u v : ℕ) (huv : u ≠ 0 ∨ v ≠ 0)
    (l : ℤ) (hl : ∀ t : ℕ, 2 * (F (u * t) (v * t) : ℤ) = l * t + f) : False := by
  have hf := h.f_eq
  have hinj : Function.Injective (fun t : ℕ => F (u * t) (v * t)) := by
    intro t t' htt
    obtain ⟨h1, h2⟩ := h.inj _ _ _ _ htt
    rcases huv with hu | hv
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu) h1
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hv) h2
  have hlpos : 0 < l := by
    by_contra hneg
    push Not at hneg
    apply not_bounded_of_injective _ hinj (F 0 0)
    intro t
    have h1 := hl t
    have h2 : l * (t : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    show F (u * t) (v * t) ≤ F 0 0
    zify
    linarith
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hlpos.le
  have hLpos : 0 < L := by exact_mod_cast hlpos
  have hray : ∀ s : ℕ, F (u * (2 * s)) (v * (2 * s)) = L * s + F 0 0 := by
    intro s
    have := hl (2 * s)
    push_cast at this
    zify
    linarith
  have key : ∀ p q : ℕ, (p ≠ 0 ∨ q ≠ 0) →
      (∀ m w : ℕ, 0 < m → 2 * L * m * p = u * (2 * w) → 2 * L * m * q = v * (2 * w) → False) →
      False := by
    intro p q hpq hno
    apply not_bounded_of_injective (fun i : ℕ => F (2 * L * (i + 1) * p) (2 * L * (i + 1) * q))
      _ (F 0 0)
    · intro i
      show F (2 * L * (i + 1) * p) (2 * L * (i + 1) * q) ≤ F 0 0
      by_contra hgt
      push Not at hgt
      have h1 := h.eq (2 * L * (i + 1) * p) (2 * L * (i + 1) * q)
      push_cast at h1
      set m : ℤ := (i : ℤ) + 1 with hm
      set w : ℤ := 2 * L * a * m ^ 2 * p ^ 2 + 4 * L * b * m ^ 2 * p * q
        + 2 * L * c * m ^ 2 * q ^ 2 + d * m * p + e * m * q with hw
      have h2 : (F (2 * L * (i + 1) * p) (2 * L * (i + 1) * q) : ℤ) = L * w + F 0 0 := by
        rw [hw]; linarith
      have hwpos : 0 ≤ w := by
        by_contra hwneg
        push Not at hwneg
        have : (L : ℤ) * w ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hwneg.le
        have : (F 0 0 : ℤ) < F (2 * L * (i + 1) * p) (2 * L * (i + 1) * q) := by
          exact_mod_cast hgt
        linarith
      obtain ⟨W, hW⟩ := Int.eq_ofNat_of_zero_le hwpos
      have h3 : F (2 * L * (i + 1) * p) (2 * L * (i + 1) * q) = F (u * (2 * W)) (v * (2 * W)) := by
        rw [hray W]
        zify
        rw [h2, hW]
      obtain ⟨h4, h5⟩ := h.inj _ _ _ _ h3
      exact hno (i + 1) W (Nat.succ_pos i) h4 h5
    · intro i i' hii
      obtain ⟨h1, h2⟩ := h.inj _ _ _ _ hii
      rcases hpq with hp | hq
      · have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) h1
        have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * L) this
        omega
      · have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq) h2
        have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * L) this
        omega
  by_cases hv : v = 0
  · have hu : u ≠ 0 := by tauto
    apply key 0 1 (Or.inr one_ne_zero)
    intro m w hm h1 h2
    have hw : w = 0 := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · exact h0
      · have : 0 < u * (2 * w) := by positivity
        omega
    subst hw
    have : 0 < 2 * L * m * 1 := by positivity
    omega
  · apply key 1 0 (Or.inl one_ne_zero)
    intro m w hm h1 h2
    have hw : w = 0 := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · exact h0
      · have : 0 < v * (2 * w) := Nat.mul_pos (Nat.pos_of_ne_zero hv) (by positivity)
        omega
    subst hw
    have : 0 < 2 * L * m * 1 := by positivity
    omega

theorem exists_neg_quadratic (A l f : ℤ) (hA : A ≤ -1) :
    ∃ t : ℕ, A * (t : ℤ) ^ 2 + l * t + f < 0 := by
  refine ⟨l.natAbs + f.natAbs + 1, ?_⟩
  push_cast
  have h1 : l ≤ |l| := le_abs_self l
  have h2 : f ≤ |f| := le_abs_self f
  set L : ℤ := |l|
  set M : ℤ := |f|
  have hL : 0 ≤ L := by positivity
  have hM : 0 ≤ M := by positivity
  have h3 : A * (L + M + 1) ^ 2 ≤ -(L + M + 1) ^ 2 := by nlinarith [sq_nonneg (L + M + 1)]
  have h4 : l * (L + M + 1) ≤ L * (L + M + 1) := by nlinarith
  nlinarith

theorem QuadPairing.a_pos (h : QuadPairing a b c d e f F) : 0 < a := by
  by_contra hneg
  push Not at hneg
  rcases hneg.eq_or_lt with h0 | hlt
  · apply h.ray_false 1 0 (Or.inl one_ne_zero) d
    intro t
    have := h.eq (1 * t) (0 * t)
    rw [this, h0]
    push_cast
    ring
  · obtain ⟨t, ht⟩ := exists_neg_quadratic a d f (by omega)
    have := h.eq t 0
    simp at this
    have h2 : (0 : ℤ) ≤ 2 * (F t 0 : ℤ) := by positivity
    linarith

theorem QuadPairing.c_pos (h : QuadPairing a b c d e f F) : 0 < c := h.swap.a_pos

theorem QuadPairing.b_cases (h : QuadPairing a b c d e f F) : 0 ≤ b ∨ b ^ 2 < a * c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hb, hac⟩ := hcon
  have ha := h.a_pos
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le ha.le
  have hval : ∀ t : ℕ, 2 * (F (u * t) (v * t) : ℤ)
      = a * (a * c - b ^ 2) * (t : ℤ) ^ 2 + (-d * b + e * a) * t + f := by
    intro t
    rw [h.eq]
    push_cast
    rw [← hu, ← hv]
    ring
  rcases hac.eq_or_lt with heq | hlt
  · apply h.ray_false u v (Or.inr (by omega)) (-d * b + e * a)
    intro t
    rw [hval t, heq]
    ring
  · have hA : a * (a * c - b ^ 2) ≤ -1 := by nlinarith
    obtain ⟨t, ht⟩ := exists_neg_quadratic _ (-d * b + e * a) f hA
    have h2 : (0 : ℤ) ≤ 2 * (F (u * t) (v * t) : ℤ) := by positivity
    have := hval t
    linarith

/-- The quadratic form of a quadratic pairing function is bounded below on the quadrant. -/
theorem QuadPairing.form_lower (h : QuadPairing a b c d e f F) (x y : ℕ) :
    (x : ℤ) ^ 2 + (y : ℤ) ^ 2 ≤ (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
  have ha := h.a_pos
  have hc := h.c_pos
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  rcases h.b_cases with hb | hb
  · have h1 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
      have := mul_nonneg (mul_nonneg hb hx) hy
      nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
    have h0 : (0 : ℤ) ≤ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by positivity
    nlinarith
  · have key : (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) - ((x : ℤ) ^ 2 + (y : ℤ) ^ 2)
        = (a * x + b * y) ^ 2 + (b * x + c * y) ^ 2
          + (a * c - b ^ 2 - 1) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by ring
    have h1 : (0 : ℤ) ≤ (a * c - b ^ 2 - 1) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) :=
      mul_nonneg (by omega) (by positivity)
    nlinarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + c * y)]

end FueterPolya.Quadratic

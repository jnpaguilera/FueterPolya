import Mathlib

/-!
# Counting with a power saving

A real-valued function `F` on an index type has a *power saving* on a set `S` when the number of
points of `S` with `F ≤ N` is `O(N ^ (1 - κ))` for some `κ > 0`.  A surjection from pairs of
natural numbers onto the natural numbers cannot have a power saving on the whole quadrant, so a
power saving is an obstruction to being a pairing function.

This file contains the definition, its closure properties, and two counting principles for
lattice points of `ℤ × ℤ`:

* `powerSaving_of_rows`: two one-variable polynomial lower bounds whose exponents `a`, `b`
  satisfy `1 / a + 1 / b < 1`;
* `powerSaving_of_hyperbolic`: lower bounds of the shape `c f ^ 2` and `c |f| ^ p w ^ 2`.

Both are also provided with the two coordinates exchanged.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Finset

/-- `F` has a power saving on `S`: every finite subset of `S` on which `F ≤ N` has at most
`C * (N + 1) ^ (1 - κ)` elements, for constants `C` and `κ > 0` independent of `N`. -/
def PowerSaving {ι : Type*} (F : ι → ℝ) (S : Set ι) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (A : Finset ι), (∀ z ∈ A, z ∈ S ∧ F z ≤ N) →
    (A.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ)

section Closure

variable {ι ι' : Type*} {F : ι → ℝ} {F' : ι' → ℝ} {S T : Set ι} {S' : Set ι'}

/-- A power saving passes to subsets. -/
theorem PowerSaving.mono (h : PowerSaving F T) (hST : S ⊆ T) : PowerSaving F S := by
  obtain ⟨C, κ, hκ, h⟩ := h
  exact ⟨C, κ, hκ, fun N A hA => h N A fun z hz => ⟨hST (hA z hz).1, (hA z hz).2⟩⟩

/-- A power saving on two sets gives one on their union, with the smaller exponent. -/
theorem PowerSaving.union (hS : PowerSaving F S) (hT : PowerSaving F T) :
    PowerSaving F (S ∪ T) := by
  classical
  obtain ⟨C₁, κ₁, hκ₁, h₁⟩ := hS
  obtain ⟨C₂, κ₂, hκ₂, h₂⟩ := hT
  have hC₁ : 0 ≤ C₁ := by simpa using h₁ 0 ∅ (by simp)
  have hC₂ : 0 ≤ C₂ := by simpa using h₂ 0 ∅ (by simp)
  refine ⟨C₁ + C₂, min κ₁ κ₂, lt_min hκ₁ hκ₂, fun N A hA => ?_⟩
  have hL : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have e₁ := h₁ N (A.filter (· ∈ S)) (fun z hz => by
    rw [Finset.mem_filter] at hz
    exact ⟨hz.2, (hA z hz.1).2⟩)
  have e₂ := h₂ N (A.filter (¬ · ∈ S)) (fun z hz => by
    rw [Finset.mem_filter] at hz
    exact ⟨(hA z hz.1).1.resolve_left hz.2, (hA z hz.1).2⟩)
  have hcard : (A.card : ℝ) = ((A.filter (· ∈ S)).card : ℝ) + ((A.filter (¬ · ∈ S)).card : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have m₁ : ((N : ℝ) + 1) ^ (1 - κ₁) ≤ ((N : ℝ) + 1) ^ (1 - min κ₁ κ₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith [min_le_left κ₁ κ₂])
  have m₂ : ((N : ℝ) + 1) ^ (1 - κ₂) ≤ ((N : ℝ) + 1) ^ (1 - min κ₁ κ₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith [min_le_right κ₁ κ₂])
  have n₁ := mul_le_mul_of_nonneg_left m₁ hC₁
  have n₂ := mul_le_mul_of_nonneg_left m₂ hC₂
  rw [hcard, add_mul]
  linarith

/-- The empty set has a power saving. -/
theorem PowerSaving.empty : PowerSaving F (∅ : Set ι) := by
  refine ⟨0, 1, one_pos, fun N A hA => ?_⟩
  have : A = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => (hA z hz).1
  simp [this]

/-- A finite set has a power saving. -/
theorem PowerSaving.of_finite (hS : S.Finite) : PowerSaving F S := by
  refine ⟨hS.toFinset.card, 1, one_pos, fun N A hA => ?_⟩
  have hsub : A ⊆ hS.toFinset := fun z hz => hS.mem_toFinset.2 (hA z hz).1
  have := Finset.card_le_card hsub
  simpa using (Nat.cast_le (α := ℝ)).2 this

/-- Transport of a power saving along a map which is injective on the set and does not
increase the counted function. -/
theorem PowerSaving.comap (φ : ι → ι') (hφ : Set.InjOn φ S) (hmap : Set.MapsTo φ S S')
    (hF : ∀ z ∈ S, F' (φ z) ≤ F z) (h : PowerSaving F' S') : PowerSaving F S := by
  classical
  obtain ⟨C, κ, hκ, h⟩ := h
  refine ⟨C, κ, hκ, fun N A hA => ?_⟩
  have := h N (A.image φ) (fun w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨hmap (hA z hz).1, (hF z (hA z hz).1).trans (hA z hz).2⟩)
  rwa [Finset.card_image_of_injOn (fun x hx y hy hxy => hφ (hA x hx).1 (hA y hy).1 hxy)] at this

end Closure

/-- A surjection from pairs of natural numbers onto the natural numbers has no power saving on
the whole domain: the values `0, …, N` already need `N + 1` points. -/
theorem not_surjective_of_powerSaving (f : ℕ × ℕ → ℕ) (hsurj : Function.Surjective f)
    (h : PowerSaving (fun q => (f q : ℝ)) Set.univ) : False := by
  classical
  obtain ⟨C, κ, hκ, h⟩ := h
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  have key : ∀ N : ℕ, ((N : ℝ) + 1) ^ κ ≤ C := by
    intro N
    have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hb := h N ((Finset.range (N + 1)).image g) (fun z hz => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨Set.mem_univ _, ?_⟩
      have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      simpa [hg m] using hm')
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_range] at hb
    push_cast at hb
    have e : ((N : ℝ) + 1) ^ κ * ((N : ℝ) + 1) ^ (1 - κ) = (N : ℝ) + 1 := by
      rw [← Real.rpow_add hL]
      simp
    have hpos := Real.rpow_pos_of_pos hL (1 - κ)
    by_contra hlt
    have := mul_lt_mul_of_pos_right (not_le.1 hlt) hpos
    linarith
  have ht := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop C).exists
  have h1 := key N
  have h2 : (N : ℝ) ^ κ ≤ ((N : ℝ) + 1) ^ κ :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) hκ.le
  simp only [Function.comp_apply] at hN
  linarith

/-- Lattice points whose first coordinate is at most `X` in absolute value and whose second
coordinate lies within `Y` of a centre depending on the first: at most `(2X + 1)(2Y + 3)`. -/
theorem card_le_of_box (A : Finset (ℤ × ℤ)) (ρ : ℤ → ℝ) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ z ∈ A, |(z.1 : ℝ)| ≤ X ∧ |(z.2 : ℝ) - ρ z.1| ≤ Y) :
    (A.card : ℝ) ≤ (2 * X + 1) * (2 * Y + 3) := by
  have hmaps : ∀ z ∈ A, (fun z : ℤ × ℤ => (z.1, z.2 - ⌊ρ z.1⌋)) z ∈
      Finset.Icc (-⌊X⌋) ⌊X⌋ ×ˢ Finset.Icc (-⌊Y⌋ - 1) (⌊Y⌋ + 1) := by
    intro z hz
    obtain ⟨h1, h2⟩ := h z hz
    rw [abs_le] at h1 h2
    have f1 := Int.floor_le (ρ z.1)
    have f2 := Int.lt_floor_add_one (ρ z.1)
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : -z.1 ≤ ⌊X⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    · exact Int.le_floor.2 h1.2
    · have : -(z.2 - ⌊ρ z.1⌋) ≤ ⌊Y⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    · have : z.2 - ⌊ρ z.1⌋ - 1 ≤ ⌊Y⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
  have hinj : Set.InjOn (fun z : ℤ × ℤ => (z.1, z.2 - ⌊ρ z.1⌋)) (A : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, hy⟩ := hxy
    have : y = y' := by omega
    rw [this]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have hX0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have hY0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.2 hY
  have e1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) = 2 * (⌊X⌋ : ℝ) + 1 := by
    have : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℤ) = 2 * ⌊X⌋ + 1 := by omega
    exact_mod_cast this
  have e2 : ((⌊Y⌋ + 1 + 1 - (-⌊Y⌋ - 1)).toNat : ℝ) = 2 * (⌊Y⌋ : ℝ) + 3 := by
    have : ((⌊Y⌋ + 1 + 1 - (-⌊Y⌋ - 1)).toNat : ℤ) = 2 * ⌊Y⌋ + 3 := by omega
    exact_mod_cast this
  have hcard' : (A.card : ℝ) ≤ (2 * (⌊X⌋ : ℝ) + 1) * (2 * (⌊Y⌋ : ℝ) + 3) := by
    rw [← e1, ← e2, ← Nat.cast_mul]
    exact_mod_cast hcard
  have gX := Int.floor_le X
  have gY := Int.floor_le Y
  have hX0' : (0 : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hX0
  have hY0' : (0 : ℝ) ≤ ⌊Y⌋ := by exact_mod_cast hY0
  refine hcard'.trans ?_
  gcongr

/-- Extraction of a `k`-th root from a polynomial lower bound: `c * t ^ k - K ≤ N` forces
`t = O((N + 1) ^ (1 / k))`. -/
theorem le_rpow_of_pow_le (c K : ℝ) (hc : 0 < c) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (N : ℕ), 0 ≤ t → c * t ^ k - K ≤ N →
      t ≤ B * ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) := by
  have hM : 0 ≤ (1 + |K|) / c := by positivity
  refine ⟨((1 + |K|) / c) ^ ((k : ℝ)⁻¹), Real.rpow_nonneg hM _, fun t N ht h => ?_⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have h1 : t ^ k ≤ (1 + |K|) / c * ((N : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [le_abs_self K, abs_nonneg K]
  have h2 := Real.rpow_le_rpow (pow_nonneg ht k) h1 (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast ht hk.ne', Real.mul_rpow hM hL] at h2

/-- Bookkeeping for a box of half-widths `x * L ^ α` and `y * L ^ β`. -/
private theorem box_rpow_le (L x y α β γ : ℝ) (hL : 1 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : α + β ≤ γ) :
    (2 * (x * L ^ α) + 1) * (2 * (y * L ^ β) + 3) ≤ (2 * x + 1) * (2 * y + 3) * L ^ γ := by
  have hL0 : 0 < L := by linarith
  have a1 : 1 ≤ L ^ α := Real.one_le_rpow hL hα
  have b1 : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hg : L ^ α * L ^ β ≤ L ^ γ := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL hγ
  have s1 : 2 * (x * L ^ α) + 1 ≤ (2 * x + 1) * L ^ α := by nlinarith
  have s2 : 2 * (y * L ^ β) + 3 ≤ (2 * y + 3) * L ^ β := by nlinarith
  calc (2 * (x * L ^ α) + 1) * (2 * (y * L ^ β) + 3)
      ≤ ((2 * x + 1) * L ^ α) * ((2 * y + 3) * L ^ β) := by gcongr
    _ = (2 * x + 1) * (2 * y + 3) * (L ^ α * L ^ β) := by ring
    _ ≤ (2 * x + 1) * (2 * y + 3) * L ^ γ := by gcongr

/-- Counting by rows: if `F` dominates `c |z.1| ^ a - K` and `c |z.2 - ρ z.1| ^ b - K` on `S`
with `1 / a + 1 / b < 1`, then `F` has a power saving on `S`. -/
theorem powerSaving_of_rows {F : ℤ × ℤ → ℝ} {S : Set (ℤ × ℤ)} (ρ : ℤ → ℝ) (c K : ℝ) (hc : 0 < c)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : (a : ℝ)⁻¹ + (b : ℝ)⁻¹ < 1)
    (h : ∀ z ∈ S, c * |(z.1 : ℝ)| ^ a - K ≤ F z ∧ c * |(z.2 : ℝ) - ρ z.1| ^ b - K ≤ F z) :
    PowerSaving F S := by
  obtain ⟨B₁, hB₁, r₁⟩ := le_rpow_of_pow_le c K hc a ha
  obtain ⟨B₂, hB₂, r₂⟩ := le_rpow_of_pow_le c K hc b hb
  refine ⟨(2 * B₁ + 1) * (2 * B₂ + 3), 1 - ((a : ℝ)⁻¹ + (b : ℝ)⁻¹), by linarith,
    fun N A hA => ?_⟩
  have hL : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have hbox := card_le_of_box A ρ (B₁ * ((N : ℝ) + 1) ^ ((a : ℝ)⁻¹))
    (B₂ * ((N : ℝ) + 1) ^ ((b : ℝ)⁻¹)) (by positivity) (by positivity) (fun z hz => by
      obtain ⟨hzS, hzN⟩ := hA z hz
      obtain ⟨g1, g2⟩ := h z hzS
      exact ⟨r₁ _ N (abs_nonneg _) (g1.trans hzN), r₂ _ N (abs_nonneg _) (g2.trans hzN)⟩)
  refine hbox.trans ?_
  exact box_rpow_le _ _ _ _ _ _ hL hB₁ hB₂ (by positivity) (by positivity) (by linarith)

/-- Counting in the hyperbolic regime: if `z.1 ≠ 0` and `F` dominates `c |z.1| ^ 2 - K` and
`c |z.1| ^ p (z.2 - ρ z.1) ^ 2 - K` on `S` with `p ≥ 1`, then `F` has a power saving on `S`. -/
theorem powerSaving_of_hyperbolic {F : ℤ × ℤ → ℝ} {S : Set (ℤ × ℤ)} (ρ : ℤ → ℝ) (c K : ℝ)
    (hc : 0 < c) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ z ∈ S, z.1 ≠ 0 ∧ c * |(z.1 : ℝ)| ^ 2 - K ≤ F z ∧
      c * |(z.1 : ℝ)| ^ p * ((z.2 : ℝ) - ρ z.1) ^ 2 - K ≤ F z) :
    PowerSaving F S := by
  classical
  obtain ⟨B, hB, r⟩ := le_rpow_of_pow_le c K hc 2 two_pos
  set M : ℝ := (1 + |K|) / c with hMdef
  have hM : 0 ≤ M := by positivity
  refine ⟨(2 * 1 + 1) * (2 * B + 3) + (2 * B + 1) * (2 * √M + 3), 1 / 8, by norm_num,
    fun N A hA => ?_⟩
  set L : ℝ := (N : ℝ) + 1 with hLdef
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hone : ∀ z ∈ S, (1 : ℝ) ≤ |(z.1 : ℝ)| := by
    intro z hz
    have : (1 : ℤ) ≤ |z.1| := Int.one_le_abs (h z hz).1
    exact_mod_cast this
  -- small first coordinate
  have hbox₁ := card_le_of_box (A.filter (fun z => |(z.1 : ℝ)| ≤ L ^ ((1 : ℝ) / 4))) ρ
    (1 * L ^ ((1 : ℝ) / 4)) (B * L ^ ((2 : ℝ)⁻¹)) (by positivity) (by positivity)
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      obtain ⟨hzS, hzN⟩ := hA z hz.1
      obtain ⟨-, -, g⟩ := h z hzS
      refine ⟨by simpa using hz.2, ?_⟩
      have h1 := hone z hzS
      have h2 : (1 : ℝ) ≤ |(z.1 : ℝ)| ^ p := one_le_pow₀ h1
      have h3 : c * |(z.2 : ℝ) - ρ z.1| ^ 2 - K ≤ N := by
        rw [sq_abs]
        have : c * ((z.2 : ℝ) - ρ z.1) ^ 2 ≤ c * |(z.1 : ℝ)| ^ p * ((z.2 : ℝ) - ρ z.1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h2
            (mul_nonneg hc.le (sq_nonneg ((z.2 : ℝ) - ρ z.1)))
          nlinarith
        linarith
      have := r _ N (abs_nonneg _) h3
      simpa using this)
  have hb₁ := hbox₁.trans (box_rpow_le L 1 B (1 / 4) (2 : ℝ)⁻¹ (1 - 1 / 8) hL zero_le_one hB
    (by norm_num) (by norm_num) (by norm_num))
  -- large first coordinate
  have hbox₂ := card_le_of_box (A.filter (fun z => ¬ |(z.1 : ℝ)| ≤ L ^ ((1 : ℝ) / 4))) ρ
    (B * L ^ ((2 : ℝ)⁻¹)) (√M * L ^ ((3 : ℝ) / 8)) (by positivity) (by positivity)
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      obtain ⟨hzS, hzN⟩ := hA z hz.1
      obtain ⟨-, g1, g2⟩ := h z hzS
      refine ⟨by simpa using r _ N (abs_nonneg _) (g1.trans hzN), ?_⟩
      have h1 := hone z hzS
      have hlt : L ^ ((1 : ℝ) / 4) < |(z.1 : ℝ)| := not_le.1 hz.2
      have h2 : |(z.1 : ℝ)| ≤ |(z.1 : ℝ)| ^ p := le_self_pow₀ h1 (by omega)
      have hq : L ^ ((1 : ℝ) / 4) * (L ^ ((3 : ℝ) / 8)) ^ 2 = L := by
        rw [sq, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        norm_num
      have hw := sq_nonneg ((z.2 : ℝ) - ρ z.1)
      have hq0 : (0 : ℝ) < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL0 _
      have h3 : c * (L ^ ((1 : ℝ) / 4) * ((z.2 : ℝ) - ρ z.1) ^ 2) ≤ (1 + |K|) * L := by
        have e1 : L ^ ((1 : ℝ) / 4) * ((z.2 : ℝ) - ρ z.1) ^ 2
            ≤ |(z.1 : ℝ)| ^ p * ((z.2 : ℝ) - ρ z.1) ^ 2 :=
          mul_le_mul_of_nonneg_right (hlt.le.trans h2) hw
        have e2 := mul_le_mul_of_nonneg_left e1 hc.le
        have e3 : (N : ℝ) + K ≤ (1 + |K|) * L := by
          rw [hLdef]
          nlinarith [le_abs_self K, abs_nonneg K]
        nlinarith
      have h4 : L ^ ((1 : ℝ) / 4) * ((z.2 : ℝ) - ρ z.1) ^ 2 ≤ M * L := by
        rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hM]
      have h5 : L ^ ((1 : ℝ) / 4) * ((z.2 : ℝ) - ρ z.1) ^ 2
          ≤ L ^ ((1 : ℝ) / 4) * (M * (L ^ ((3 : ℝ) / 8)) ^ 2) := by
        calc L ^ ((1 : ℝ) / 4) * ((z.2 : ℝ) - ρ z.1) ^ 2 ≤ M * L := h4
          _ = L ^ ((1 : ℝ) / 4) * (M * (L ^ ((3 : ℝ) / 8)) ^ 2) := by
            conv_lhs => rw [← hq]
            ring
      exact le_of_mul_le_mul_left h5 hq0)
  have hb₂ := hbox₂.trans (box_rpow_le L B √M (2 : ℝ)⁻¹ (3 / 8) (1 - 1 / 8) hL hB
    (Real.sqrt_nonneg M) (by norm_num) (by norm_num) (by norm_num))
  have hcard : (A.card : ℝ) = ((A.filter (fun z => |(z.1 : ℝ)| ≤ L ^ ((1 : ℝ) / 4))).card : ℝ)
      + ((A.filter (fun z => ¬ |(z.1 : ℝ)| ≤ L ^ ((1 : ℝ) / 4))).card : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  rw [hcard, add_mul]
  exact add_le_add hb₁ hb₂

/-- `powerSaving_of_rows` with the roles of the two coordinates exchanged. -/
theorem powerSaving_of_rows_swap {F : ℤ × ℤ → ℝ} {S : Set (ℤ × ℤ)} (ρ : ℤ → ℝ) (c K : ℝ)
    (hc : 0 < c) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : (a : ℝ)⁻¹ + (b : ℝ)⁻¹ < 1)
    (h : ∀ z ∈ S, c * |(z.2 : ℝ)| ^ a - K ≤ F z ∧ c * |(z.1 : ℝ) - ρ z.2| ^ b - K ≤ F z) :
    PowerSaving F S := by
  have h' : PowerSaving (fun z => F z.swap) (Prod.swap ⁻¹' S) :=
    powerSaving_of_rows ρ c K hc a b ha hb hab fun z hz => h z.swap hz
  exact h'.comap Prod.swap Prod.swap_injective.injOn (fun z hz => by simpa using hz)
    (fun z _ => by simp)

/-- `powerSaving_of_hyperbolic` with the roles of the two coordinates exchanged. -/
theorem powerSaving_of_hyperbolic_swap {F : ℤ × ℤ → ℝ} {S : Set (ℤ × ℤ)} (ρ : ℤ → ℝ) (c K : ℝ)
    (hc : 0 < c) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ z ∈ S, z.2 ≠ 0 ∧ c * |(z.2 : ℝ)| ^ 2 - K ≤ F z ∧
      c * |(z.2 : ℝ)| ^ p * ((z.1 : ℝ) - ρ z.2) ^ 2 - K ≤ F z) :
    PowerSaving F S := by
  have h' : PowerSaving (fun z => F z.swap) (Prod.swap ⁻¹' S) :=
    powerSaving_of_hyperbolic ρ c K hc p hp fun z hz => h z.swap hz
  exact h'.comap Prod.swap Prod.swap_injective.injOn (fun z hz => by simpa using hz)
    (fun z _ => by simp)

end FueterPolya.DegreeFive

import Mathlib

/-!
# A lattice-point comparison for the auxiliary polynomial

The number of vanishing conditions imposed on the auxiliary polynomial is compared with the
number of its coefficients.  Conditions are indexed by triples `(b, a, h)` and coefficients by
pairs `(i, j)`; for a suitable explicit cutoff there are strictly fewer conditions.
-/

namespace FueterPolya

namespace AuxCount

/-- Index set of the conditions: triples `(b, a, h)` with `b < a0` and
`N p a + (N q a0 + 1) h ≤ N M`. -/
def condSet (p q a0 N M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range a0 ×ˢ Finset.range (M + 1) ×ˢ Finset.range (N * M + 1)).filter
    fun σ => N * p * σ.2.1 + (N * q * a0 + 1) * σ.2.2 ≤ N * M

/-- Index set of the unknown coefficients: pairs `(i, j)` with `q i + p j ≤ M`. -/
def unkSet (p q M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun x => q * x.1 + p * x.2 ≤ M

/-- The side of the square of spare unknowns. -/
def bigL (p q a0 N : ℕ) : ℕ :=
  a0 * (N * q * a0) * ((N * q * a0 + 1) * (p + q)) +
    a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) + 1

/-- The cutoff. -/
def bigM (p q a0 N : ℕ) : ℕ :=
  (N * q * a0 + 1) * ((p + q) * bigL p q a0 N + q * a0)

theorem mem_condSet {p q a0 N M : ℕ} (hp : 0 < p) (hN : 0 < N) {b a h : ℕ} :
    (b, a, h) ∈ condSet p q a0 N M ↔
      b < a0 ∧ N * p * a + (N * q * a0 + 1) * h ≤ N * M := by
  simp only [condSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hb, -, -⟩, h2⟩
    exact ⟨hb, h2⟩
  · rintro ⟨hb, h2⟩
    refine ⟨⟨hb, ?_, ?_⟩, h2⟩
    · have h3 : N * a ≤ N * M := by
        have : N * a ≤ N * p * a := by
          calc N * a = N * 1 * a := by ring
            _ ≤ N * p * a := by gcongr; exact hp
        omega
      have := Nat.le_of_mul_le_mul_left h3 hN
      omega
    · have : h ≤ (N * q * a0 + 1) * h := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega

theorem mem_unkSet {p q M : ℕ} (hp : 0 < p) (hq : 0 < q) {i j : ℕ} :
    (i, j) ∈ unkSet p q M ↔ q * i + p * j ≤ M := by
  simp only [unkSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    have h1 : i ≤ q * i := Nat.le_mul_of_pos_left _ hq
    have h2 : j ≤ p * j := Nat.le_mul_of_pos_left _ hp
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem card_condSet_lt (p q a0 N : ℕ) (hp : 0 < p) (hq : 0 < q) (hN : 0 < N) :
    (condSet p q a0 N (bigM p q a0 N)).card < (unkSet p q (bigM p q a0 N)).card := by
  classical
  set L := bigL p q a0 N with hL
  set m := (p + q) * L + q * a0 with hm
  set M := bigM p q a0 N with hM
  have hMm : M = (N * q * a0 + 1) * m := rfl
  set h0 := N * q * a0 with hh0
  set i1 := a0 * (N * m + 1) with hi1
  set S := condSet p q a0 N M with hS
  set J := unkSet p q M with hJ
  -- low conditions
  have hlo : (S.filter fun σ => σ.2.2 < h0).card ≤ a0 * ((M + 1) * h0) := by
    have hsub : (S.filter fun σ => σ.2.2 < h0) ⊆
        Finset.range a0 ×ˢ Finset.range (M + 1) ×ˢ Finset.range h0 := by
      rintro ⟨b, a, h⟩ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨hσ, hlt⟩ := hσ
      simp only [hS, condSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hσ
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hσ.1.1, hσ.1.2.1, hlt⟩
    have := Finset.card_le_card hsub
    simpa [Finset.card_product] using this
  -- high conditions inject into low unknowns
  have hhi : (S.filter fun σ => ¬ σ.2.2 < h0).card ≤ (J.filter fun x => x.1 < i1).card := by
    refine Finset.card_le_card_of_injOn (fun σ => (a0 * σ.2.2 + σ.1, σ.2.1)) ?_ ?_
    · rintro ⟨b, a, h⟩ hσ
      rw [Finset.mem_coe, Finset.mem_filter, hS, mem_condSet hp hN] at hσ
      obtain ⟨⟨hb, hle⟩, hge⟩ := hσ
      simp only [not_lt] at hge
      rw [Finset.mem_coe, Finset.mem_filter, hJ, mem_unkSet hp hq]
      have hqb : N * q * b ≤ h := by
        calc N * q * b ≤ N * q * a0 := Nat.mul_le_mul_left _ hb.le
          _ ≤ h := hge
      constructor
      · have key : N * (q * (a0 * h + b) + p * a) ≤ N * M := by
          have e1 : N * (q * (a0 * h + b) + p * a) = N * q * a0 * h + N * q * b + N * p * a := by
            ring
          have e2 : (N * q * a0 + 1) * h = N * q * a0 * h + h := by ring
          omega
        exact Nat.le_of_mul_le_mul_left key hN
      · have hh : h ≤ N * m := by
          have : (N * q * a0 + 1) * h ≤ (N * q * a0 + 1) * (N * m) := by
            have e3 : (N * q * a0 + 1) * (N * m) = N * M := by rw [hMm]; ring
            have : 0 ≤ N * p * a := Nat.zero_le _
            omega
          exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos _)
        have : a0 * h ≤ a0 * (N * m) := Nat.mul_le_mul_left _ hh
        show a0 * h + b < a0 * (N * m + 1)
        rw [Nat.mul_add, Nat.mul_one]
        omega
    · rintro ⟨b, a, h⟩ hσ ⟨b', a', h'⟩ hσ' heq
      rw [Finset.mem_coe, Finset.mem_filter, hS, mem_condSet hp hN] at hσ hσ'
      have hb := hσ.1.1
      have hb' := hσ'.1.1
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have e1 : b = b' := by
        have := congrArg (· % a0) h1
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this
        exact this
      have e2 : h = h' := by
        subst e1
        have : a0 * h = a0 * h' := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      rw [e1, e2, h2]
  -- spare unknowns
  have hsp : L * L ≤ (J.filter fun x => ¬ x.1 < i1).card := by
    have : (Finset.range L ×ˢ Finset.range L).card ≤ (J.filter fun x => ¬ x.1 < i1).card := by
      refine Finset.card_le_card_of_injOn (fun x => (i1 + x.1, x.2)) ?_ ?_
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hxy
        rw [Finset.mem_coe, Finset.mem_filter, hJ, mem_unkSet hp hq]
        refine ⟨?_, by simp⟩
        have e1 : q * (i1 + x) + p * y ≤ q * i1 + q * L + p * L := by
          have := Nat.mul_le_mul_left q hxy.1.le
          have := Nat.mul_le_mul_left p hxy.2.le
          rw [Nat.mul_add]
          omega
        have e2 : q * i1 + q * L + p * L + q * a0 * 0 = M := by
          rw [hMm, hi1, hm]; ring
        show q * (i1 + x) + p * y ≤ M
        omega
      · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, h2⟩ := heq
        rw [Prod.mk.injEq]
        exact ⟨by omega, h2⟩
    simpa [Finset.card_product] using this
  have hScard := Finset.card_filter_add_card_filter_not (s := S) (fun σ => σ.2.2 < h0)
  have hJcard := Finset.card_filter_add_card_filter_not (s := J) (fun x => x.1 < i1)
  have harith : a0 * ((M + 1) * h0) < L * L := by
    have e1 : a0 * ((M + 1) * h0) =
        a0 * (N * q * a0) * ((N * q * a0 + 1) * (p + q)) * L +
          a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) := by
      rw [hMm, hm, hh0]; ring
    have hL1 : 1 ≤ L := by rw [hL, bigL]; omega
    have hLdef : L = a0 * (N * q * a0) * ((N * q * a0 + 1) * (p + q)) +
        a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) + 1 := rfl
    have e2 : L * L = a0 * (N * q * a0) * ((N * q * a0 + 1) * (p + q)) * L +
        a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) * L + L := by
      calc L * L = (a0 * (N * q * a0) * ((N * q * a0 + 1) * (p + q)) +
            a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) + 1) * L :=
            congrArg (· * L) hLdef
        _ = _ := by ring
    have e3 : a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) ≤
        a0 * (N * q * a0) * ((N * q * a0 + 1) * (q * a0) + 1) * L :=
      Nat.le_mul_of_pos_right _ hL1
    omega
  omega

theorem bigM_pos (p q a0 N : ℕ) (hp : 0 < p) : 0 < bigM p q a0 N := by
  unfold bigM bigL
  positivity

end AuxCount

end FueterPolya

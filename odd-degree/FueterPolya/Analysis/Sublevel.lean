import FueterPolya.Analysis.DividedDiff

/-!
# Sublevel sets of functions with a large higher derivative

If the `r`-th level of a derivative tower is bounded below by `A` on an interval, then the
set where the bottom function is at most `N` in absolute value is small: separated subsets
have few points and subintervals are short.
-/

namespace FueterPolya

open Finset

/-- `r + 1` points of the sublevel set which are pairwise `g` apart force `g` to be small. -/
theorem mul_gap_pow_le {r : ℕ} (F : ℕ → ℝ → ℝ) (a b A N g : ℝ) (hg : 0 < g)
    (hF : ∀ i < r, ∀ t ∈ Set.Icc a b, HasDerivAt (F i) (F (i + 1) t) t)
    (hA : ∀ t ∈ Set.Icc a b, A ≤ |F r t|)
    (t : Fin (r + 1) → ℝ) (ht : StrictMono t) (htm : ∀ i, t i ∈ Set.Icc a b)
    (htN : ∀ i, |F 0 (t i)| ≤ N) (hsep : ∀ i j, i ≠ j → g ≤ |t i - t j|) :
    A * g ^ r ≤ ((r + 1).factorial : ℝ) * N := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_eq_factorial_mul_dividedDiff F a b t ht htm hF
  have h1 := hA ξ hξ
  have h2 := abs_dividedDiff_sub_le t (fun i => F 0 (t i)) (fun _ => 0) (1 / g) N
    (by positivity) (fun i => by simpa using htN i)
    (fun i j hij => by simpa using hsep i j hij)
  rw [dividedDiff_zero, sub_zero] at h2
  rw [hξe, abs_mul, Nat.abs_cast] at h1
  have h3 : A ≤ (r.factorial : ℝ) * (((r : ℝ) + 1) * N * (1 / g) ^ r) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hgr : 0 < g ^ r := by positivity
  calc A * g ^ r ≤ (r.factorial : ℝ) * (((r : ℝ) + 1) * N * (1 / g) ^ r) * g ^ r :=
        mul_le_mul_of_nonneg_right h3 hgr.le
    _ = ((r + 1).factorial : ℝ) * N := by
        rw [Nat.factorial_succ]
        have e : (1 / g) ^ r * g ^ r = 1 := by
          rw [← mul_pow, one_div, inv_mul_cancel₀ hg.ne', one_pow]
        push_cast
        linear_combination ((r.factorial : ℝ) * ((r : ℝ) + 1) * N) * e

theorem le_of_mul_pow_le (r : ℕ) (hr : 1 ≤ r) (A N g : ℝ) (hA : 0 < A) (hN : 0 ≤ N)
    (h : A * g ^ r ≤ ((r + 1).factorial : ℝ) * N) :
    g ≤ ((r + 1).factorial : ℝ) ^ ((1 : ℝ) / r) * (N / A) ^ ((1 : ℝ) / r) := by
  have hr0 : r ≠ 0 := by omega
  have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
  have hNA : 0 ≤ N / A := div_nonneg hN hA.le
  set g0 := ((r + 1).factorial : ℝ) ^ ((1 : ℝ) / r) * (N / A) ^ ((1 : ℝ) / r) with hg0
  have hg0nn : 0 ≤ g0 := by positivity
  have hg0r : g0 ^ r = ((r + 1).factorial : ℝ) * (N / A) := by
    rw [hg0, mul_pow, one_div, Real.rpow_inv_natCast_pow hfac.le hr0,
      Real.rpow_inv_natCast_pow hNA hr0]
  by_contra hcon
  rw [not_le] at hcon
  have h1 : g0 ^ r < g ^ r := pow_lt_pow_left₀ hcon hg0nn hr0
  have h2 : A * g0 ^ r < A * g ^ r := mul_lt_mul_of_pos_left h1 hA
  rw [hg0r] at h2
  have h3 : A * (((r + 1).factorial : ℝ) * (N / A)) = ((r + 1).factorial : ℝ) * N := by
    field_simp
  linarith

/-- Telescoping of gaps for an increasing separated sequence. -/
theorem gap_mul_le {n : ℕ} (s : Fin n → ℝ) (hs : StrictMono s) (δ : ℝ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |s i - s j|) :
    ∀ i j : Fin n, i ≤ j → (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * δ ≤ s j - s i := by
  have aux : ∀ (d i : ℕ) (h : i + d < n),
      (d : ℝ) * δ ≤ s ⟨i + d, h⟩ - s ⟨i, by omega⟩ := by
    intro d
    induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have hlt : (⟨i + d, by omega⟩ : Fin n) < ⟨i + (d + 1), h⟩ := by
        rw [Fin.mk_lt_mk]; omega
      have h2 := hsep ⟨i + (d + 1), h⟩ ⟨i + d, by omega⟩ hlt.ne'
      rw [abs_of_pos (sub_pos.mpr (hs hlt))] at h2
      push_cast
      linarith
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  have h1 := aux d i.val (by omega)
  have e : (⟨i.val + d, by omega⟩ : Fin n) = j := Fin.ext hd.symm
  rw [e] at h1
  have e2 : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) = d := by rw [hd]; push_cast; ring
  rw [e2]
  exact h1

/-- A separated subset of the sublevel set has few points. -/
theorem card_sublevel_le (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → ℝ → ℝ) (a b A N : ℝ) (D : ℕ), 0 < A → 0 ≤ N → 0 < D →
      (∀ i < r, ∀ t ∈ Set.Icc a b, HasDerivAt (F i) (F (i + 1) t) t) →
      (∀ t ∈ Set.Icc a b, A ≤ |F r t|) →
      ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Icc a b ∧ |F 0 t| ≤ N) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (1 : ℝ) / D ≤ |s - t|) →
        (S.card : ℝ) ≤ C * (1 + D * (N / A) ^ ((1 : ℝ) / r)) := by
  set c : ℝ := ((r + 1).factorial : ℝ) ^ ((1 : ℝ) / r) with hc
  have hc0 : 0 < c := by positivity
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r * (c + 2), by positivity, ?_⟩
  intro F a b A N D hA hN hD hF hFA S hS hsep
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set ρ : ℝ := (N / A) ^ ((1 : ℝ) / r) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set g : ℝ := c * ρ + 1 / D with hgdef
  have hg : 0 < g := by positivity
  set m : ℕ := ⌈(D : ℝ) * g⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmle : (D : ℝ) * g ≤ m := Nat.le_ceil _
  have hmlt : (m : ℝ) < (D : ℝ) * g + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcard : S.card ≤ r * m := by
    by_contra hcon
    rw [not_le] at hcon
    set s := S.orderEmbOfFin rfl with hs
    have hsmono : StrictMono s := s.strictMono
    have hsmem : ∀ i, s i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
    have hssep : ∀ i j, i ≠ j → (1 : ℝ) / D ≤ |s i - s j| := fun i j hij =>
      hsep _ (hsmem i) _ (hsmem j) (fun e => hij (hsmono.injective e))
    have hgap := gap_mul_le s hsmono _ hssep
    have hidx : ∀ i : Fin (r + 1), i.val * m < S.card := fun i =>
      lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp i.isLt)) hcon
    set t : Fin (r + 1) → ℝ := fun i => s ⟨i.val * m, hidx i⟩ with ht
    have htmono : StrictMono t := fun i j hij =>
      hsmono (Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hij) hm0))
    have key : ∀ i j : Fin (r + 1), i < j → g ≤ t j - t i := by
      intro i j hij
      have h1 := hgap ⟨i.val * m, hidx i⟩ ⟨j.val * m, hidx j⟩
        (Fin.mk_le_mk.mpr (Nat.mul_le_mul_right m (Fin.le_def.mp hij.le)))
      simp only [Nat.cast_mul] at h1
      have h2 : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast Fin.lt_def.mp hij
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      have h3 : (m : ℝ) ≤ (j.val : ℝ) * m - (i.val : ℝ) * m := by nlinarith
      have h4 : g ≤ (m : ℝ) * (1 / D) := by
        rw [mul_one_div, le_div_iff₀ hD0]; linarith
      have h5 : (m : ℝ) * (1 / D) ≤ ((j.val : ℝ) * m - (i.val : ℝ) * m) * (1 / D) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have htsep : ∀ i j, i ≠ j → g ≤ |t i - t j| := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [abs_sub_comm]; exact (key i j h).trans (le_abs_self _)
      · exact (key j i h).trans (le_abs_self _)
    have h1 := mul_gap_pow_le F a b A N g hg hF hFA t htmono
      (fun i => (hS _ (hsmem _)).1) (fun i => (hS _ (hsmem _)).2) htsep
    have h2 := le_of_mul_pow_le r hr A N g hA hN h1
    have : (0 : ℝ) < 1 / D := by positivity
    linarith
  have h1 : (S.card : ℝ) ≤ (r : ℝ) * m := by exact_mod_cast hcard
  have h2 : (r : ℝ) * m ≤ r * ((D : ℝ) * g + 1) :=
    mul_le_mul_of_nonneg_left hmlt.le (by positivity)
  have h3 : (D : ℝ) * g = D * (c * ρ) + 1 := by
    rw [hgdef]; field_simp
  have h4 : 0 ≤ (r : ℝ) * (c + 2 * (D * ρ)) := by positivity
  rw [h3] at h2
  nlinarith

/-- An interval contained in the sublevel set is short. -/
theorem length_sublevel_le (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → ℝ → ℝ) (a b A N α β : ℝ), 0 < A → 0 ≤ N →
      (∀ i < r, ∀ t ∈ Set.Icc a b, HasDerivAt (F i) (F (i + 1) t) t) →
      (∀ t ∈ Set.Icc a b, A ≤ |F r t|) →
      a ≤ α → α ≤ β → β ≤ b → (∀ t ∈ Set.Icc α β, |F 0 t| ≤ N) →
      β - α ≤ C * (N / A) ^ ((1 : ℝ) / r) := by
  set c : ℝ := ((r + 1).factorial : ℝ) ^ ((1 : ℝ) / r) with hc
  have hc0 : 0 < c := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨r * c, by positivity, ?_⟩
  intro F a b A N α β hA hN hF hFA haα hαβ hβb hFN
  set ρ : ℝ := (N / A) ^ ((1 : ℝ) / r) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  rcases hαβ.eq_or_lt with heq | hlt
  · rw [heq, sub_self]; positivity
  set g : ℝ := (β - α) / r with hgdef
  have hg : 0 < g := div_pos (sub_pos.mpr hlt) hr'
  have hrg : (r : ℝ) * g = β - α := by rw [hgdef]; field_simp
  set t : Fin (r + 1) → ℝ := fun i => α + (i.val : ℝ) * g with ht
  have htmono : StrictMono t := by
    intro i j hij
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast Fin.lt_def.mp hij
    have := mul_lt_mul_of_pos_right this hg
    simp only [ht]; linarith
  have htαβ : ∀ i, t i ∈ Set.Icc α β := by
    intro i
    have h1 : (i.val : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have h2 := mul_le_mul_of_nonneg_right h1 hg.le
    have h3 : (0 : ℝ) ≤ (i.val : ℝ) * g := by positivity
    simp only [ht, Set.mem_Icc]
    constructor <;> linarith
  have htsep : ∀ i j, i ≠ j → g ≤ |t i - t j| := by
    intro i j hij
    have h1 : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      have hne : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
        intro e
        exact hij (Fin.ext (by omega))
      have := Int.one_le_abs hne
      have h' : (1 : ℝ) ≤ ((|(i.val : ℤ) - (j.val : ℤ)| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h'
    have h2 : t i - t j = ((i.val : ℝ) - (j.val : ℝ)) * g := by simp only [ht]; ring
    rw [h2, abs_mul, abs_of_pos hg]
    exact le_mul_of_one_le_left hg.le h1
  have h1 := mul_gap_pow_le F a b A N g hg hF hFA t htmono
    (fun i => ⟨haα.trans (htαβ i).1, (htαβ i).2.trans hβb⟩) (fun i => hFN _ (htαβ i)) htsep
  have h2 := le_of_mul_pow_le r hr A N g hA hN h1
  have h3 := mul_le_mul_of_nonneg_left h2 hr'.le
  rw [hrg] at h3
  linarith

end FueterPolya

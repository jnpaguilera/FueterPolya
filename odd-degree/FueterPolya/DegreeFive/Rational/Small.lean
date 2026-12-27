import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# Rational zero directions of low multiplicity

Power savings on a thin cone around a rational zero direction of the top form when the first
nonvanishing coefficient of the top form at the axis sits in position one, two or three, and when
the multiplicity is at least four but the coefficient of `n ^ 3 * u` is positive.

In every case a single monomial `n ^ J * |u| ^ I` dominates all the monomials below it once the
cone is thin and finitely many rows are removed; the removed rows are handled separately, and the
dominating monomial is fed to the row counting primitive.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-- Every monomial lying weakly below `n ^ J * |u| ^ I` (smaller power of `n`, no larger total
degree) is an arbitrarily small multiple of it on a thin cone away from finitely many rows. -/
theorem dom_bound (a : Coeffs) (J I : ℕ) (ε δ₁ : ℝ) (hε : 0 < ε) (hδ₁ : 0 < δ₁) :
    ∃ δ > 0, δ ≤ 1 ∧ δ ≤ δ₁ ∧ ∃ U : ℝ, 1 ≤ U ∧ ∀ n u : ℝ, 0 < n → U ≤ |u| → |u| ≤ δ * n →
      ∀ j i : ℕ, (j < 6 ∧ i < 6 ∧ j ≤ J ∧ j + i ≤ J + I ∧ (j, i) ≠ (J, I)) →
        -(ε * (n ^ J * |u| ^ I)) ≤ (a j i : ℝ) * n ^ j * u ^ i := by
  set S : ℝ := ∑ j ∈ range 6, ∑ i ∈ range 6, |(a j i : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hSle : ∀ j i : ℕ, j < 6 → i < 6 → |(a j i : ℝ)| ≤ S := by
    intro j i hj hi
    have h1 : |(a j i : ℝ)| ≤ ∑ i ∈ range 6, |(a j i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(a j i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
    have h2 : (∑ i ∈ range 6, |(a j i : ℝ)|) ≤ S :=
      Finset.single_le_sum (f := fun j => ∑ i ∈ range 6, |(a j i : ℝ)|)
        (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_range.2 hj)
    exact h1.trans h2
  have hq : 0 < ε / (S + 1) := by positivity
  have hU0 : 0 < (S + 1) / ε := by positivity
  refine ⟨min (min 1 δ₁) (ε / (S + 1)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (S + 1) / ε + 1, by linarith, ?_⟩
  intro n u hn hu hc j i ⟨hj6, hi6, hj, hji, hne⟩
  set δ := min (min 1 δ₁) (ε / (S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hM : max δ ((S + 1) / ε + 1)⁻¹ ≤ ε / (S + 1) := by
    refine max_le (min_le_right _ _) ?_
    have : ((S + 1) / ε + 1)⁻¹ ≤ ((S + 1) / ε)⁻¹ := inv_anti₀ hU0 (by linarith)
    rwa [inv_div] at this
  have hT : 0 ≤ n ^ J * |u| ^ I := by positivity
  have hmd := mono_dom J I j i hj hji hne δ ((S + 1) / ε + 1) n u hδ0 hδ1 (by linarith) hn hu hc
  have h1 : n ^ j * |u| ^ i ≤ ε / (S + 1) * (n ^ J * |u| ^ I) :=
    hmd.trans (mul_le_mul_of_nonneg_right hM hT)
  have h2 : |(a j i : ℝ) * n ^ j * u ^ i| = |(a j i : ℝ)| * (n ^ j * |u| ^ i) := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hn, mul_assoc]
  have h3 : |(a j i : ℝ)| * (n ^ j * |u| ^ i) ≤ S * (ε / (S + 1) * (n ^ J * |u| ^ I)) :=
    mul_le_mul (hSle j i hj6 hi6) h1 (by positivity) hS0
  have h4 : S * (ε / (S + 1) * (n ^ J * |u| ^ I)) ≤ ε * (n ^ J * |u| ^ I) := by
    have : S * (ε / (S + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    calc S * (ε / (S + 1) * (n ^ J * |u| ^ I)) = S * (ε / (S + 1)) * (n ^ J * |u| ^ I) := by ring
      _ ≤ ε * (n ^ J * |u| ^ I) := mul_le_mul_of_nonneg_right this hT
  have h5 := neg_abs_le ((a j i : ℝ) * n ^ j * u ^ i)
  linarith

/-- A lower bound by a dominating monomial on the part of a thin cone away from finitely many
rows gives a power saving on the whole thin cone. -/
theorem saving_of_monomial (h : Adm a 0 δ₀ os) (J I : ℕ) (hJ : 2 ≤ J) (hI : 1 ≤ I) (c δ U : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ₀ : δ ≤ δ₀) (hU : 1 ≤ U)
    (hb : ∀ z ∈ cone 0 δ os, U ≤ |(z.2 : ℝ)| → c * ((z.1 : ℝ) ^ J * |(z.2 : ℝ)| ^ I) ≤ pv a z) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨Un, hUn⟩ := exists_nat_ge U
  have hsub : cone 0 δ os ⊆ cone 0 δ₀ os := by
    rintro z ⟨hz1, hz2, hz3⟩
    have : (0 : ℝ) < z.1 := by exact_mod_cast hz1
    exact ⟨hz1, hz2.trans (mul_le_mul_of_nonneg_right hδ₀ this.le), hz3⟩
  have h1 : PowerSaving (pv a) {z | z ∈ cone 0 δ₀ os ∧ |z.2| ≤ Un} := h.powerSaving_rows Un
  have hab : ((J : ℕ) : ℝ)⁻¹ + ((J + I : ℕ) : ℝ)⁻¹ < 1 := by
    have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJI' : (3 : ℝ) ≤ (J + I : ℕ) := by exact_mod_cast (by omega : 3 ≤ J + I)
    have e1 : ((J : ℕ) : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hJ'
    have e2 : ((J + I : ℕ) : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hJI'
    norm_num at e1 e2 ⊢
    linarith
  have h2 : PowerSaving (pv a) {z | z ∈ cone 0 δ os ∧ U ≤ |(z.2 : ℝ)|} := by
    refine powerSaving_of_rows (fun _ => 0) c 0 hc J (J + I) (by omega) (by omega) hab ?_
    rintro z ⟨hz, hzU⟩
    have hbz := hb z hz hzU
    obtain ⟨hz1, hz2, -⟩ := hz
    have hn : (0 : ℝ) < z.1 := by exact_mod_cast hz1
    rw [zero_mul, sub_zero] at hz2
    have hun : |(z.2 : ℝ)| ≤ z.1 := hz2.trans (by nlinarith)
    have hu1 : 1 ≤ |(z.2 : ℝ)| := hU.trans hzU
    have hnJ : 0 ≤ (z.1 : ℝ) ^ J := by positivity
    constructor
    · rw [abs_of_pos hn, sub_zero]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hbz
      calc (z.1 : ℝ) ^ J = (z.1 : ℝ) ^ J * 1 := (mul_one _).symm
        _ ≤ (z.1 : ℝ) ^ J * |(z.2 : ℝ)| ^ I :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hu1) hnJ
    · rw [sub_zero, sub_zero]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hbz
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hun J) (by positivity)
  refine (h1.union h2).mono ?_
  intro z hz
  by_cases hzu : |z.2| ≤ (Un : ℤ)
  · exact Or.inl ⟨hsub hz, hzu⟩
  · refine Or.inr ⟨hz, ?_⟩
    have h3 : ((Un : ℤ) : ℝ) ≤ ((|z.2| : ℤ) : ℝ) := by exact_mod_cast (not_le.1 hzu).le
    rw [Int.cast_abs] at h3
    exact hUn.trans (by simpa using h3)

/-- Multiplicity one: the monomial `n ^ 4 * u` dominates. -/
theorem saving_m1 (h : Adm a 0 δ₀ true) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0) (h41 : 0 < a 4 1) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  have hc : (0 : ℝ) < a 4 1 := by exact_mod_cast h41
  have e50 : (a 5 0 : ℝ) = 0 := by exact_mod_cast h50
  have e40 : (a 4 0 : ℝ) = 0 := by exact_mod_cast h40
  obtain ⟨δ, hδ, hδ1, hδ₀, U, hU, hdom⟩ :=
    dom_bound a 4 1 ((a 4 1 : ℝ) / 42) δ₀ (by positivity) h.pos
  refine saving_of_monomial h 4 1 (by norm_num) le_rfl ((a 4 1 : ℝ) / 2) δ U (by positivity)
    hδ hδ1 hδ₀ hU ?_
  rintro ⟨n, u⟩ ⟨hz1, hz2, hz3⟩ hzU
  have hn : (0 : ℝ) < n := by exact_mod_cast hz1
  have hu : (0 : ℝ) ≤ u := by exact_mod_cast hz3 rfl
  simp only [zero_mul, sub_zero] at hz2 hzU ⊢
  have key := hdom n u hn hzU hz2
  rw [abs_of_nonneg hu] at key ⊢
  have hT : 0 ≤ (n : ℝ) ^ 4 * (u : ℝ) ^ 1 := by positivity
  rw [pv, pval_explicit, e50, e40]
  linarith [key 0 0 (by decide), key 0 1 (by decide), key 0 2 (by decide), key 0 3 (by decide),
    key 0 4 (by decide), key 0 5 (by decide), key 1 0 (by decide), key 1 1 (by decide),
    key 1 2 (by decide), key 1 3 (by decide), key 1 4 (by decide), key 2 0 (by decide),
    key 2 1 (by decide), key 2 2 (by decide), key 2 3 (by decide), key 3 0 (by decide),
    key 3 1 (by decide), key 3 2 (by decide), mul_nonneg hc.le hT]

/-- Multiplicity two: the monomial `n ^ 3 * u ^ 2` dominates, on both sides of the axis. -/
theorem saving_m2 (h : Adm a 0 δ₀ os) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0) (h41 : a 4 1 = 0)
    (h32 : 0 < a 3 2) : ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  have hc : (0 : ℝ) < a 3 2 := by exact_mod_cast h32
  have e50 : (a 5 0 : ℝ) = 0 := by exact_mod_cast h50
  have e40 : (a 4 0 : ℝ) = 0 := by exact_mod_cast h40
  have e41 : (a 4 1 : ℝ) = 0 := by exact_mod_cast h41
  obtain ⟨δ, hδ, hδ1, hδ₀, U, hU, hdom⟩ :=
    dom_bound a 3 2 ((a 3 2 : ℝ) / 42) δ₀ (by positivity) h.pos
  refine saving_of_monomial h 3 2 (by norm_num) (by norm_num) ((a 3 2 : ℝ) / 2) δ U
    (by positivity) hδ hδ1 hδ₀ hU ?_
  rintro ⟨n, u⟩ ⟨hz1, hz2, -⟩ hzU
  have hn : (0 : ℝ) < n := by exact_mod_cast hz1
  simp only [zero_mul, sub_zero] at hz2 hzU ⊢
  have key := hdom n u hn hzU hz2
  rw [sq_abs] at key ⊢
  have hT : 0 ≤ (n : ℝ) ^ 3 * (u : ℝ) ^ 2 := by positivity
  rw [pv, pval_explicit, e50, e40, e41]
  linarith [key 0 0 (by decide), key 0 1 (by decide), key 0 2 (by decide), key 0 3 (by decide),
    key 0 4 (by decide), key 0 5 (by decide), key 1 0 (by decide), key 1 1 (by decide),
    key 1 2 (by decide), key 1 3 (by decide), key 1 4 (by decide), key 2 0 (by decide),
    key 2 1 (by decide), key 2 2 (by decide), key 2 3 (by decide), key 3 0 (by decide),
    key 3 1 (by decide), mul_nonneg hc.le hT]

/-- Multiplicity three: the coefficient of `n ^ 3` is nonnegative on the allowed rows and the
monomial `n ^ 2 * u ^ 3` dominates everything below it. -/
theorem saving_m3 (h : Adm a 0 δ₀ true) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0) (h41 : a 4 1 = 0)
    (h32 : a 3 2 = 0) (h23 : 0 < a 2 3) : ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  have hc : (0 : ℝ) < a 2 3 := by exact_mod_cast h23
  have e50 : (a 5 0 : ℝ) = 0 := by exact_mod_cast h50
  have e40 : (a 4 0 : ℝ) = 0 := by exact_mod_cast h40
  have e41 : (a 4 1 : ℝ) = 0 := by exact_mod_cast h41
  have e32 : (a 3 2 : ℝ) = 0 := by exact_mod_cast h32
  have hlin := h.n3_coeff_nonneg h50 h40 h41 h32
  have h30 : (0 : ℝ) ≤ a 3 0 := by
    have := hlin 0 (fun _ => le_rfl)
    have h' : 0 ≤ a 3 0 := by simpa using this
    exact_mod_cast h'
  have h31 : (0 : ℝ) ≤ a 3 1 := by
    have h' : 0 ≤ a 3 1 := by
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨k, hk⟩ := exists_nat_gt (a 3 0 / -(a 3 1))
      have := hlin (k : ℤ) (fun _ => by positivity)
      rw [div_lt_iff₀ (by linarith)] at hk
      simp only [Int.cast_natCast] at this
      nlinarith
    exact_mod_cast h'
  obtain ⟨δ, hδ, hδ1, hδ₀, U, hU, hdom⟩ :=
    dom_bound a 2 3 ((a 2 3 : ℝ) / 42) δ₀ (by positivity) h.pos
  refine saving_of_monomial h 2 3 le_rfl (by norm_num) ((a 2 3 : ℝ) / 2) δ U
    (by positivity) hδ hδ1 hδ₀ hU ?_
  rintro ⟨n, u⟩ ⟨hz1, hz2, hz3⟩ hzU
  have hn : (0 : ℝ) < n := by exact_mod_cast hz1
  have hu : (0 : ℝ) ≤ u := by exact_mod_cast hz3 rfl
  simp only [zero_mul, sub_zero] at hz2 hzU ⊢
  have key := hdom n u hn hzU hz2
  rw [abs_of_nonneg hu] at key ⊢
  have hT : 0 ≤ (n : ℝ) ^ 2 * (u : ℝ) ^ 3 := by positivity
  have p30 : 0 ≤ (a 3 0 : ℝ) * (n : ℝ) ^ 3 * (u : ℝ) ^ 0 := by positivity
  have p31 : 0 ≤ (a 3 1 : ℝ) * (n : ℝ) ^ 3 * (u : ℝ) ^ 1 := by positivity
  rw [pv, pval_explicit, e50, e40, e41, e32]
  linarith [key 0 0 (by decide), key 0 1 (by decide), key 0 2 (by decide), key 0 3 (by decide),
    key 0 4 (by decide), key 0 5 (by decide), key 1 0 (by decide), key 1 1 (by decide),
    key 1 2 (by decide), key 1 3 (by decide), key 1 4 (by decide), key 2 0 (by decide),
    key 2 1 (by decide), key 2 2 (by decide), mul_nonneg hc.le hT]

/-- Multiplicity at least four with a positive coefficient of `n ^ 3 * u`: that monomial
dominates, the two monomials of the top form that it does not control being jointly
nonnegative on a thin cone. -/
theorem saving_d (h : Adm a 0 δ₀ true) (hm : HighMult a)
    (htop : 0 < a 1 4 ∨ (a 1 4 = 0 ∧ 0 < a 0 5)) (hd : 0 < a 3 1) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  have hc : (0 : ℝ) < a 3 1 := by exact_mod_cast hd
  have e50 : (a 5 0 : ℝ) = 0 := by exact_mod_cast hm.h50
  have e40 : (a 4 0 : ℝ) = 0 := by exact_mod_cast hm.h40
  have e41 : (a 4 1 : ℝ) = 0 := by exact_mod_cast hm.h41
  have e32 : (a 3 2 : ℝ) = 0 := by exact_mod_cast hm.h32
  have e23 : (a 2 3 : ℝ) = 0 := by exact_mod_cast hm.h23
  have h30 : (0 : ℝ) ≤ a 3 0 := by
    have := h.n3_coeff_nonneg hm.h50 hm.h40 hm.h41 hm.h32 0 (fun _ => le_rfl)
    have h' : 0 ≤ a 3 0 := by simpa using this
    exact_mod_cast h'
  -- a thinness threshold making the two uncontrolled top monomials jointly nonnegative
  obtain ⟨δ₁, hδ₁, hδ₁le, htail⟩ : ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∀ n u : ℝ, 0 < n → 0 ≤ u → u ≤ δ₁ * n →
      0 ≤ (a 1 4 : ℝ) * n ^ 1 * u ^ 4 + (a 0 5 : ℝ) * n ^ 0 * u ^ 5 := by
    rcases htop with h14 | ⟨h14, h05⟩
    · have c14 : (0 : ℝ) < a 1 4 := by exact_mod_cast h14
      have hq : 0 < (a 1 4 : ℝ) / (|(a 0 5 : ℝ)| + 1) := by positivity
      refine ⟨min δ₀ ((a 1 4 : ℝ) / (|(a 0 5 : ℝ)| + 1)), lt_min h.pos hq, min_le_left _ _, ?_⟩
      intro n u hn hu hun
      set δ₁ := min δ₀ ((a 1 4 : ℝ) / (|(a 0 5 : ℝ)| + 1)) with hδ₁def
      have hδ₁0 : 0 < δ₁ := lt_min h.pos hq
      have e1 : δ₁ * (|(a 0 5 : ℝ)| + 1) ≤ a 1 4 :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have e2 : |(a 0 5 : ℝ)| * δ₁ ≤ a 1 4 := by nlinarith [abs_nonneg (a 0 5 : ℝ)]
      have e3 : -(|(a 0 5 : ℝ)| * u ^ 5) ≤ (a 0 5 : ℝ) * u ^ 5 := by
        have := neg_abs_le (a 0 5 : ℝ)
        have hu5 : 0 ≤ u ^ 5 := by positivity
        nlinarith
      have e4 : u ^ 5 ≤ u ^ 4 * (δ₁ * n) := by
        have : u ^ 5 = u ^ 4 * u := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hun (by positivity)
      have e5 : |(a 0 5 : ℝ)| * u ^ 5 ≤ |(a 0 5 : ℝ)| * (u ^ 4 * (δ₁ * n)) :=
        mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
      have e6 : |(a 0 5 : ℝ)| * δ₁ * (n * u ^ 4) ≤ (a 1 4 : ℝ) * (n * u ^ 4) :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
      have e7 : (a 1 4 : ℝ) * n ^ 1 * u ^ 4 + (a 0 5 : ℝ) * n ^ 0 * u ^ 5
          = (a 1 4 : ℝ) * (n * u ^ 4) + (a 0 5 : ℝ) * u ^ 5 := by ring
      have e8 : |(a 0 5 : ℝ)| * (u ^ 4 * (δ₁ * n)) = |(a 0 5 : ℝ)| * δ₁ * (n * u ^ 4) := by ring
      rw [e7]
      linarith
    · have c14 : (a 1 4 : ℝ) = 0 := by exact_mod_cast h14
      have c05 : (0 : ℝ) < a 0 5 := by exact_mod_cast h05
      refine ⟨δ₀, h.pos, le_rfl, ?_⟩
      intro n u hn hu _
      rw [c14]
      positivity
  obtain ⟨δ, hδ, hδ1, hδle, U, hU, hdom⟩ :=
    dom_bound a 3 1 ((a 3 1 : ℝ) / 42) δ₁ (by positivity) hδ₁
  refine saving_of_monomial h 3 1 (by norm_num) le_rfl ((a 3 1 : ℝ) / 2) δ U
    (by positivity) hδ hδ1 (hδle.trans hδ₁le) hU ?_
  rintro ⟨n, u⟩ ⟨hz1, hz2, hz3⟩ hzU
  have hn : (0 : ℝ) < n := by exact_mod_cast hz1
  have hu : (0 : ℝ) ≤ u := by exact_mod_cast hz3 rfl
  simp only [zero_mul, sub_zero] at hz2 hzU ⊢
  have key := hdom n u hn hzU hz2
  rw [abs_of_nonneg hu] at key hz2 ⊢
  have hT : 0 ≤ (n : ℝ) ^ 3 * (u : ℝ) ^ 1 := by positivity
  have p30 : 0 ≤ (a 3 0 : ℝ) * (n : ℝ) ^ 3 * (u : ℝ) ^ 0 := by positivity
  have ptail := htail n u hn hu (hz2.trans (mul_le_mul_of_nonneg_right hδle hn.le))
  rw [pv, pval_explicit, e50, e40, e41, e32, e23]
  linarith [key 0 0 (by decide), key 0 1 (by decide), key 0 2 (by decide), key 0 3 (by decide),
    key 0 4 (by decide), key 1 0 (by decide), key 1 1 (by decide), key 1 2 (by decide),
    key 1 3 (by decide), key 2 0 (by decide), key 2 1 (by decide), key 2 2 (by decide),
    mul_nonneg hc.le hT]

end FueterPolya.DegreeFive

import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs
import FueterPolya.DegreeFive.FormPos
import FueterPolya.DegreeFive.Rational.Small
import FueterPolya.DegreeFive.Rational.Four
import FueterPolya.DegreeFive.Rational.Parabolic
import FueterPolya.DegreeFive.Rational.FiveEPos
import FueterPolya.DegreeFive.Rational.FiveBalanced
import FueterPolya.DegreeFive.Rational.FiveE0

/-!
# Rational zero directions: assembling the cases

A coefficient table whose top form vanishes at the axis of its chart, but is not identically zero,
admits a power saving on a thin cone around that axis. This file only dispatches: it reads off the
order of vanishing of the top form and the signs of a few lower coefficients, and hands each
resulting situation to the module that treats it.

The order of the tests is

* the coefficient of `n ^ 4` is positive: the quartic form is positive at the axis;
* the top form vanishes to order one, two or three;
* the top form vanishes to order four or five and the coefficient of `n ^ 3 * u` is positive;
* order four with the coefficient of `n ^ 3` zero, or positive with the weighted quadratic either
  definite or a perfect square;
* order five with the coefficient of `n ^ 3` positive or zero.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-- A positive coefficient of `n ^ 4` makes the quartic form positive at the axis, and the top form
is nonnegative on the whole cone, so the generic positive-form count applies. -/
theorem saving_n4_pos (h : Adm a 0 δ₀ os) (h40 : 0 < a 4 0) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  refine powerSaving_of_form_pos a 0 δ₀ os h.pos 4 (by norm_num) (by norm_num) ?_ ?_
  · rintro ⟨n, u⟩ ⟨hn, hu, hos⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hI : Finset.Ioc 4 5 = {5} := by decide
    simp only [hI, Finset.sum_singleton]
    refine mul_nonneg (by positivity) (h.form5_nonneg _ ?_ fun ho => ?_)
    · simp only [zero_mul, sub_zero] at hu ⊢
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      exact hu
    · have : (0 : ℝ) ≤ u := by exact_mod_cast hos ho
      positivity
  · rw [aeval_form]
    simp [Finset.sum_range_succ]
    exact_mod_cast h40

/-- If every coefficient of the top form vanishes then the top form is zero. -/
theorem form5_eq_zero_of_coeffs (a : Coeffs) (h50 : a 5 0 = 0) (h41 : a 4 1 = 0)
    (h32 : a 3 2 = 0) (h23 : a 2 3 = 0) (h14 : a 1 4 = 0) (h05 : a 0 5 = 0) : form a 5 = 0 := by
  simp [form, Finset.sum_range_succ, h50, h41, h32, h23, h14, h05]

/-- The coefficient of `n ^ 3 * u` is nonnegative once the top form vanishes to
order three and the coefficient of `n ^ 4` is zero. -/
theorem Adm.n3_slope_nonneg (h : Adm a 0 δ₀ os) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0)
    (h41 : a 4 1 = 0) (h32 : a 3 2 = 0) : 0 ≤ a 3 1 := by
  by_contra hneg
  rw [not_le] at hneg
  have hp : 0 < -a 3 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a 3 0 / -a 3 1)
  rw [div_lt_iff₀ hp] at hk
  have h1 := h.n3_coeff_nonneg h50 h40 h41 h32 (k : ℤ) (fun _ => by positivity)
  push_cast at h1
  nlinarith

/-- Order of vanishing four or five with a positive coefficient of `n ^ 3 * u` excluded: the
remaining cases, split by the coefficient of `n ^ 3`. -/
theorem saving_high (h : Adm a 0 δ₀ os) (hm : HighMult a)
    (htop : 0 < a 1 4 ∨ (a 1 4 = 0 ∧ 0 < a 0 5 ∧ os = true)) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  have hlin := h.n3_coeff_nonneg hm.h50 hm.h40 hm.h41 hm.h32
  have he0 : 0 ≤ a 3 0 := by
    have := hlin 0 (fun _ => le_rfl)
    simpa using this
  have hd0 : 0 ≤ a 3 1 := h.n3_slope_nonneg hm.h50 hm.h40 hm.h41 hm.h32
  rcases hd0.lt_or_eq with hd | hd
  · -- positive coefficient of `n ^ 3 * u`: only possible on a boundary ray
    cases os with
    | false => exact absurd (h.n3_lin_eq_zero hm.h50 hm.h40 hm.h41 hm.h32) hd.ne'
    | true =>
      refine saving_d h hm ?_ hd
      rcases htop with h14 | ⟨h14, h05, -⟩
      · exact Or.inl h14
      · exact Or.inr ⟨h14, h05⟩
  have hd := hd.symm
  rcases htop with h14 | ⟨h14, h05, rfl⟩
  · rcases he0.lt_or_eq with he | he
    · rcases m4_dichotomy h hm h14 hd he with hs | ⟨hf, hbal⟩
      · exact saving_m4_strict h hm h14 hd he hs
      · exact saving_m4_parabolic h hm h14 hd he hf hbal
    · exact saving_m4_e0 h hm h14 hd he.symm
  · rcases he0.lt_or_eq with he | he
    · exact saving_m5_epos h hm h14 h05 hd he
    · exact saving_m5_e0 h hm h14 h05 hd he.symm

/-- **Rational zero directions.** If the top form of an admissible table vanishes at the axis but
is not identically zero, then the table has a power saving on some thin cone around the axis. -/
theorem saving_rational (h : Adm a 0 δ₀ os) (h0 : a 5 0 = 0) (hne : form a 5 ≠ 0) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  have h40 : 0 ≤ a 4 0 := h.n4_coeff_nonneg h0
  rcases h40.lt_or_eq with h40 | h40
  · exact saving_n4_pos h h40
  have h40 := h40.symm
  by_cases h41 : a 4 1 = 0
  swap
  · obtain ⟨hp, hev⟩ := h.top_sign 1 (by norm_num)
      (fun i hi => by interval_cases i; exact h0) h41
    cases os with
    | false => exact absurd (hev rfl) (by decide)
    | true => exact saving_m1 h h0 h40 hp
  by_cases h32 : a 3 2 = 0
  swap
  · obtain ⟨hp, -⟩ := h.top_sign 2 (by norm_num)
      (fun i hi => by interval_cases i <;> assumption) h32
    exact saving_m2 h h0 h40 h41 hp
  by_cases h23 : a 2 3 = 0
  swap
  · obtain ⟨hp, hev⟩ := h.top_sign 3 (by norm_num)
      (fun i hi => by interval_cases i <;> assumption) h23
    cases os with
    | false => exact absurd (hev rfl) (by decide)
    | true => exact saving_m3 h h0 h40 h41 h32 hp
  have hm : HighMult a := ⟨h0, h41, h32, h23, h40⟩
  by_cases h14 : a 1 4 = 0
  swap
  · obtain ⟨hp, -⟩ := h.top_sign 4 (by norm_num)
      (fun i hi => by interval_cases i <;> assumption) h14
    exact saving_high h hm (Or.inl hp)
  have h05 : a 0 5 ≠ 0 := fun h05 => hne (form5_eq_zero_of_coeffs a h0 h41 h32 h23 h14 h05)
  obtain ⟨hp, hev⟩ := h.top_sign 5 le_rfl
    (fun i hi => by interval_cases i <;> assumption) h05
  cases os with
  | false => exact absurd (hev rfl) (by decide)
  | true => exact saving_high h hm (Or.inr ⟨h14, hp, rfl⟩)

end FueterPolya.DegreeFive

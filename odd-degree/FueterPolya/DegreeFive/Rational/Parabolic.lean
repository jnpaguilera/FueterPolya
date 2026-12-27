import FueterPolya.DegreeFive.Rational.Parabolic.Normal
import FueterPolya.DegreeFive.Rational.Parabolic.Tube
import FueterPolya.DegreeFive.Rational.Parabolic.Outside

/-!
# Multiplicity four: the degenerate case of a double positive root

The weighted-leading quadratic `e + f * w + A * w ^ 2` has a double root `c > 0`, so the top
weight part of the table is `A * n * (u ^ 2 - c * n) ^ 2` and vanishes along a parabola.  The cone
is split into three parts: finitely many rows near the axis, a tube around the parabola in which
the shifted coordinate is small compared with `u ^ 2`, and the rest.  The tube width is fixed by
the tube estimate first; the cone width and the row cutoff for the complement are chosen
afterwards, for that width.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-- **Multiplicity four, positive coefficient of `n ^ 3`, double root.**  A power saving on a
smaller cone around the axis. -/
theorem saving_m4_parabolic (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4)
    (hd : a 3 1 = 0) (he : 0 < a 3 0) (hf : a 2 2 < 0) (hbal : a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  have _ := he
  obtain ⟨ε, hε, hε4, U₁, htube⟩ := saving_tube h hm h14 hd hf hbal
  obtain ⟨κ, hκ, δ₁, hδ₁, U₂, hU₂, hout⟩ := outside_bound hm h14 hd hf hbal ε hε hε4
  set U : ℕ := max U₁ ⌈U₂⌉₊ with hU
  have hrows := h.powerSaving_rows U
  have houtS : PowerSaving (pv a) {z : ℤ × ℤ | z ∈ cone 0 (min δ₀ δ₁) os ∧ (U : ℤ) < |z.2|
      ∧ ε * (z.2 : ℝ) ^ 2 < |tcoR a z.1 z.2|} := by
    refine powerSaving_of_rows (fun _ => 0) κ 0 hκ 3 4 (by norm_num) (by norm_num)
      (by norm_num) ?_
    rintro ⟨n, u⟩ ⟨⟨hn, hcone, -⟩, hUu, hfar⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    have hUu' : U₂ ≤ |(u : ℝ)| := by
      have h1 : ((U : ℤ) : ℝ) ≤ ((|u| : ℤ) : ℝ) := by exact_mod_cast hUu.le
      have h2 : ((|u| : ℤ) : ℝ) = |(u : ℝ)| := by simp
      have h3 : ((⌈U₂⌉₊ : ℕ) : ℝ) ≤ ((U : ℕ) : ℝ) := by exact_mod_cast le_max_right U₁ ⌈U₂⌉₊
      rw [h2] at h1
      exact (Nat.le_ceil _).trans (h3.trans (by simpa using h1))
    have hcone' : |(u : ℝ)| ≤ δ₁ * n := by
      have h1 : |(u : ℝ)| ≤ min δ₀ δ₁ * n := by simpa using hcone
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
    have hb := hout n u hUu' hcone' hfar
    have hu4 : (0 : ℝ) ≤ (u : ℝ) ^ 4 := by positivity
    have hT3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 + n * (u : ℝ) ^ 4 := by
      have : 0 ≤ (n : ℝ) * (u : ℝ) ^ 4 := by positivity
      linarith
    have hT4 : (u : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 + n * (u : ℝ) ^ 4 := by
      have : (u : ℝ) ^ 4 ≤ n * (u : ℝ) ^ 4 := le_mul_of_one_le_left hu4 hn1
      have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      linarith
    constructor
    · show κ * |(n : ℝ)| ^ 3 - 0 ≤ pval a n u
      rw [abs_of_pos hn', sub_zero]
      exact (mul_le_mul_of_nonneg_left hT3 hκ.le).trans hb
    · show κ * |(u : ℝ) - 0| ^ 4 - 0 ≤ pval a n u
      rw [sub_zero, sub_zero, (by decide : Even 4).pow_abs]
      exact (mul_le_mul_of_nonneg_left hT4 hκ.le).trans hb
  refine ⟨min δ₀ δ₁, lt_min h.pos hδ₁, ((hrows.union htube).union houtS).mono ?_⟩
  intro z hz
  have hz0 : z ∈ cone 0 δ₀ os := by
    obtain ⟨h1, h2, h3⟩ := hz
    have hz1 : (0 : ℝ) < z.1 := by exact_mod_cast h1
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hz1.le), h3⟩
  rcases le_or_gt |z.2| (U : ℤ) with h1 | h1
  · exact Or.inl (Or.inl ⟨hz0, h1⟩)
  · rcases le_or_gt |tcoR a z.1 z.2| (ε * (z.2 : ℝ) ^ 2) with h2 | h2
    · refine Or.inl (Or.inr ⟨hz0, lt_of_le_of_lt ?_ h1, h2⟩)
      exact_mod_cast le_max_left U₁ ⌈U₂⌉₊
    · exact Or.inr ⟨hz, h1, h2⟩

end FueterPolya.DegreeFive

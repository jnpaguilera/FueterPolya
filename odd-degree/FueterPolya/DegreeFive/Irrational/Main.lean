import FueterPolya.DegreeFive.Irrational.Approx
import FueterPolya.DegreeFive.Irrational.Reduce

/-!
# Power saving at an irrational zero direction

Two statements finish the irrational case.

* `strip_of_Fq`: a shifted quadratic form `F` vanishing along the direction of slope `α` confines
  lattice points of a cone to a narrow strip.  A point `(y, x)` of large height lies within
  `C (|F| + 1) / y` of a fixed translate of the line `x = α y`.
* `saving_irrational`: when the top form of a coefficient table vanishes at an irrational slope,
  some cone around that slope has a power saving.  Either the case analysis of `Reduce.lean`
  gives this at once, or the table dominates `y (1 + F ^ 2)`, and the strip count applies above
  some height while the points below it are finite in number.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial

variable {a : Coeffs} {δ₀ : ℝ}

/-- On a narrow cone around an irrational root `α` of the integer quadratic, and above some
height, the transverse offset `x - α y - θ` of a lattice point `(y, x)` is at most a constant
times `(|F| + 1) / y`, where `F` is the shifted quadratic form and `θ` a fixed real number. -/
theorem strip_of_Fq (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (m₁ m₀ : ℚ) :
    ∃ θ C δ Y : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z : ℤ × ℤ, Y ≤ z.1 → |(z.2 : ℝ) - α * z.1| ≤ δ * z.1 →
      |(z.2 : ℝ) - α * z.1 - θ| ≤ C * (|(Fq qa qb qc m₁ m₀ z : ℝ)| + 1) / z.1 := by
  have hqaR : (0 : ℝ) < qa := by exact_mod_cast hqa
  set d : ℝ := 2 * qa * α + qb with hd
  have hd0 : d ≠ 0 := by
    intro h0
    refine hirr.ne_rat (-(qb : ℚ) / (2 * qa)) ?_
    push_cast
    rw [eq_div_iff (by positivity)]
    linarith
  have hdpos : 0 < |d| := abs_pos.2 hd0
  set θ : ℝ := -((m₁ : ℝ) * α + m₀) / d with hθ
  set B : ℝ := qa * |θ| + |(m₁ : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨θ, 2 / |d| * (1 + B * |θ|), |d| / (4 * qa), max 1 (4 * B / |d|), by positivity,
    by positivity, fun z hY hcone => ?_⟩
  obtain ⟨y, x⟩ := z
  simp only at hY hcone ⊢
  have hy1 : (1 : ℝ) ≤ y := (le_max_left _ _).trans hY
  have hy0 : (0 : ℝ) < y := by linarith
  have hyB : B ≤ |d| / 4 * y := by
    have h1 : 4 * B / |d| ≤ y := (le_max_right _ _).trans hY
    rw [div_le_iff₀ hdpos] at h1
    linarith
  set e : ℝ := (x : ℝ) - α * y with he
  set r : ℝ := e - θ with hr
  set F : ℝ := (Fq qa qb qc m₁ m₀ (y, x) : ℝ) with hF
  have hθd : θ * d = -((m₁ : ℝ) * α + m₀) := by
    rw [hθ, div_mul_cancel₀ _ hd0]
  have key : d * y * r = F - qa * e ^ 2 - m₁ * e := by
    have hFx : F = qa * (x : ℝ) ^ 2 + qb * x * y + qc * (y : ℝ) ^ 2 + m₁ * x + m₀ * y := by
      rw [hF]
      simp only [Fq]
      push_cast
      ring
    rw [hFx, hr, he, hd]
    linear_combination (-(y : ℝ)) * hθd - (y : ℝ) ^ 2 * hroot
  have he_le : |e| ≤ |r| + |θ| := by
    have : e = r + θ := by rw [hr]; ring
    rw [this]
    exact abs_add_le _ _
  have h1 : |d| * y * |r| ≤ |F| + qa * |e| ^ 2 + |(m₁ : ℝ)| * |e| := by
    have : |d * y * r| = |d| * y * |r| := by
      rw [abs_mul, abs_mul, abs_of_pos hy0]
    rw [← this, key]
    calc |F - qa * e ^ 2 - m₁ * e| ≤ |F| + |qa * e ^ 2| + |(m₁ : ℝ) * e| := by
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |F| + qa * |e| ^ 2 + |(m₁ : ℝ)| * |e| := by
          rw [abs_mul, abs_mul, abs_of_pos hqaR, abs_pow]
  have h2 : (qa : ℝ) * |e| ^ 2 ≤ |d| / 4 * y * |r| + qa * |θ| * |e| := by
    have h3 : (qa : ℝ) * |e| ≤ |d| / 4 * y := by
      have := mul_le_mul_of_nonneg_left hcone hqaR.le
      calc (qa : ℝ) * |e| ≤ qa * (|d| / (4 * qa) * y) := this
        _ = |d| / 4 * y := by field_simp
    calc (qa : ℝ) * |e| ^ 2 = qa * |e| * |e| := by ring
      _ ≤ qa * |e| * (|r| + |θ|) := mul_le_mul_of_nonneg_left he_le (by positivity)
      _ = qa * |e| * |r| + qa * |θ| * |e| := by ring
      _ ≤ |d| / 4 * y * |r| + qa * |θ| * |e| := by
          have := mul_le_mul_of_nonneg_right h3 (abs_nonneg r)
          linarith
  have h4 : B * |e| ≤ |d| / 4 * y * |r| + B * |θ| := by
    calc B * |e| ≤ B * (|r| + |θ|) := mul_le_mul_of_nonneg_left he_le hB0
      _ = B * |r| + B * |θ| := by ring
      _ ≤ |d| / 4 * y * |r| + B * |θ| := by
          have := mul_le_mul_of_nonneg_right hyB (abs_nonneg r)
          linarith
  have h5 : |d| / 2 * y * |r| ≤ |F| + B * |θ| := by
    have : B * |e| = qa * |θ| * |e| + |(m₁ : ℝ)| * |e| := by rw [hB]; ring
    linarith
  have h6 : |F| + B * |θ| ≤ (1 + B * |θ|) * (|F| + 1) := by
    have : 0 ≤ B * |θ| * |F| := by positivity
    nlinarith
  rw [le_div_iff₀ hy0]
  have h7 : |r| * y = 2 / |d| * (|d| / 2 * y * |r|) := by
    field_simp
  rw [h7, mul_assoc (2 / |d|) (1 + B * |θ|)]
  exact mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)

/-- If the top form of an admissible table vanishes at an irrational positive slope `α` without
vanishing identically, then some cone around `α` has a power saving. -/
theorem saving_irrational {α : ℝ} (h : Adm a α δ₀ false) (hirr : Irrational α) (hα : 0 < α)
    (hz : aeval α (form a 5) = 0) (hne : form a 5 ≠ 0) :
    ∃ δ > 0, PowerSaving (pv a) (cone α δ false) := by
  obtain ⟨D⟩ := exists_quadData h hirr hz hne
  rcases irrational_cases h hirr hα D with hsav | ⟨m₁, m₀, c, K, δ, hc, hδ, hlow⟩
  · exact hsav
  obtain ⟨θ, C, δ', Y, hδ', hC, hstrip⟩ := strip_of_Fq D.qa D.qb D.qc D.qa_pos α D.root hirr m₁ m₀
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  have hhigh : PowerSaving (pv a) {z ∈ cone α (min δ δ') false | Y ≤ (z.1 : ℝ)} := by
    refine powerSaving_of_strip α θ D.qa D.qb D.qc D.qa_pos D.root hirr c K C (min δ δ') hc hC
      (lt_min hδ hδ') ?_
    rintro z ⟨⟨hz1, hz2, hz3⟩, hzY⟩
    have hy0 : (0 : ℝ) < z.1 := by exact_mod_cast hz1
    have hzδ : z ∈ cone α δ false :=
      ⟨hz1, hz2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0.le), hz3⟩
    have hb := hlow z hzδ
    have hF2 : 0 ≤ c * z.1 * (Fq D.qa D.qb D.qc m₁ m₀ z : ℝ) ^ 2 := by positivity
    have hcy : 0 ≤ c * z.1 := by positivity
    rw [mul_add, mul_one] at hb
    refine ⟨hz1, hz2, by linarith, (Fq D.qa D.qb D.qc m₁ m₀ z : ℝ), by linarith, ?_⟩
    exact hstrip z hzY (hz2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0.le))
  refine (hhigh.union (PowerSaving.of_finite (cone_low_finite α (min δ δ') false Y))).mono ?_
  intro z hzc
  rcases le_total Y (z.1 : ℝ) with hY | hY
  · exact Or.inl ⟨hzc, hY⟩
  · exact Or.inr ⟨hzc, hY⟩

end FueterPolya.DegreeFive

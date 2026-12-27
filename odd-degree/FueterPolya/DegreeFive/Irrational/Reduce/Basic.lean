import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs
import FueterPolya.DegreeFive.FormPos
import FueterPolya.DegreeFive.Irrational.Pell
import FueterPolya.DegreeFive.Irrational.Factor

/-!
# Signs along integer orbits

This file collects the elementary tools for the reductions at an irrational zero direction and
proves the sign lemma `orbit_sign`: if, on high points of a cone around the slope `α`, the table
is bounded above by a multiple of `y * (1 + F ^ 2)` (with `F` a shifted quadratic form vanishing
in the direction `α`) plus `y ^ j * w (x / y)` plus lower order terms, then `w α ≥ 0`.  The proof
evaluates along an orbit on which `F` is constant and whose heights tend to infinity.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

namespace Reduce

/-! ## Cones without orientation -/

theorem mem_cone {α δ : ℝ} {z : ℤ × ℤ} (h0 : 0 < z.1)
    (h1 : |(z.2 : ℝ) - α * z.1| ≤ δ * z.1) : z ∈ cone α δ false :=
  ⟨h0, h1, fun h => by cases h⟩

theorem cone_mono {α δ δ' : ℝ} (hδ : δ ≤ δ') {z : ℤ × ℤ} (hz : z ∈ cone α δ false) :
    z ∈ cone α δ' false := by
  have hy : (0 : ℝ) < z.1 := by exact_mod_cast hz.1
  exact mem_cone hz.1 (hz.2.1.trans (mul_le_mul_of_nonneg_right hδ hy.le))

theorem one_le_height {α δ : ℝ} {z : ℤ × ℤ} (hz : z ∈ cone α δ false) : (1 : ℝ) ≤ z.1 := by
  have := hz.1
  exact_mod_cast this

/-- In a cone the slope of a point is close to the slope of the axis. -/
theorem slope_le {α δ : ℝ} {z : ℤ × ℤ} (hz : z ∈ cone α δ false) :
    |(z.2 : ℝ) / z.1 - α| ≤ δ := by
  obtain ⟨h0, h1, -⟩ := hz
  have hy : (0 : ℝ) < z.1 := by exact_mod_cast h0
  have : (z.2 : ℝ) / z.1 - α = ((z.2 : ℝ) - α * z.1) / z.1 := by field_simp
  rw [this, abs_div, abs_of_pos hy, div_le_iff₀ hy]
  exact h1

/-- A lower bound valid on the high points of a cone holds on the whole cone up to an additive
constant. -/
theorem absorb (α δ Y : ℝ) (f g : ℤ × ℤ → ℝ)
    (h : ∀ z ∈ cone α δ false, Y ≤ z.1 → g z ≤ f z) :
    ∃ K : ℝ, ∀ z ∈ cone α δ false, g z - K ≤ f z := by
  obtain ⟨K, hK⟩ := ((cone_low_finite α δ false Y).image fun z => g z - f z).bddAbove
  refine ⟨max K 0, fun z hz => ?_⟩
  rcases le_total Y z.1 with hY | hY
  · linarith [h z hz hY, le_max_right K 0]
  · have := hK (Set.mem_image_of_mem (fun z => g z - f z) (show z ∈ {z ∈ cone α δ false |
      (z.1 : ℝ) ≤ Y} from ⟨hz, hY⟩))
    linarith [le_max_left K 0]

/-! ## One-variable bounds near a slope -/

theorem exists_bound (p : ℚ[X]) (α : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s : ℝ, |s - α| ≤ 1 → |aeval s p| ≤ G := by
  obtain ⟨C, hC⟩ := abs_aeval_sub_le p α
  refine ⟨|C| + |aeval α p|, by positivity, fun s hs => ?_⟩
  have h1 := hC s hs
  have h2 : C * |s - α| ≤ |C| * 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg C))
  have h3 : |aeval s p| ≤ |aeval s p - aeval α p| + |aeval α p| := by
    simpa using abs_add_le (aeval s p - aeval α p) (aeval α p)
  linarith

theorem exists_pos_near (p : ℚ[X]) (α : ℝ) (hp : 0 < aeval α p) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ s : ℝ, |s - α| ≤ δ → aeval α p / 2 ≤ aeval s p := by
  obtain ⟨C, hC⟩ := abs_aeval_sub_le p α
  have hC1 : 0 < |C| + 1 := by positivity
  refine ⟨min 1 (aeval α p / (2 * (|C| + 1))), lt_min one_pos (by positivity),
    min_le_left _ _, fun s hs => ?_⟩
  have h1 := hC s (hs.trans (min_le_left _ _))
  have h2 : |s - α| ≤ aeval α p / (2 * (|C| + 1)) := hs.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : C * |s - α| ≤ |C| * |s - α| :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  have h4 : 0 ≤ |s - α| := abs_nonneg _
  have h5 := (abs_le.mp h1).1
  nlinarith

/-- A polynomial of degree at most one is affine. -/
theorem affine_lin (p : ℚ[X]) (hp : p.natDegree ≤ 1) (α s : ℝ) :
    aeval s p = aeval α p + (p.coeff 1 : ℝ) * (s - α) := by
  rw [aeval_eq_sum p 1 hp, aeval_eq_sum p 1 hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem quad_abs_le (A B C k : ℝ) :
    |A * k ^ 2 + B * k + C| ≤ (|A| + |B| + |C|) * (1 + k ^ 2) := by
  have hk : |k| ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg (|k| - 1), sq_abs k]
  have h1 : |A * k ^ 2 + B * k + C| ≤ |A| * k ^ 2 + |B| * |k| + |C| := by
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
    rw [abs_mul, abs_mul, abs_pow, sq_abs]
  have h2 : |B| * |k| ≤ |B| * (1 + k ^ 2) := mul_le_mul_of_nonneg_left hk (abs_nonneg B)
  nlinarith [abs_nonneg A, abs_nonneg C, sq_nonneg k]

/-! ## The shifted quadratic form in slope coordinates -/

/-- The shifted form at a lattice point, through the quadratic and a polynomial of degree at most
one evaluated at the slope. -/
theorem Fq_eq (qa qb qc : ℤ) (m : ℚ[X]) (hm : m.natDegree ≤ 1) (z : ℤ × ℤ)
    (hz : (z.1 : ℝ) ≠ 0) :
    ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ)
      = (z.1 : ℝ) ^ 2 * aeval ((z.2 : ℝ) / z.1) (quad qa qb qc)
        + (z.1 : ℝ) * aeval ((z.2 : ℝ) / z.1) m := by
  rw [aeval_quad, aeval_eq_sum m 1 hm]
  simp only [Fq, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  field_simp
  ring

theorem Fq_zero_eq (qa qb qc : ℤ) (z : ℤ × ℤ) (hz : (z.1 : ℝ) ≠ 0) :
    ((Fq qa qb qc 0 0 z : ℚ) : ℝ)
      = (z.1 : ℝ) ^ 2 * aeval ((z.2 : ℝ) / z.1) (quad qa qb qc) := by
  rw [aeval_quad]
  simp only [Fq]
  push_cast
  field_simp
  ring

/-- Values of the shifted form lie in a lattice `D⁻¹ ℤ`. -/
theorem Fq_lattice (qa qb qc : ℤ) (m₁ m₀ : ℚ) (z : ℤ × ℤ) :
    ∃ n : ℤ, ((Fq qa qb qc m₁ m₀ z : ℚ) : ℝ) = (n : ℝ) / ((m₁.den * m₀.den : ℕ) : ℝ) := by
  refine ⟨(qa * z.2 ^ 2 + qb * z.2 * z.1 + qc * z.1 ^ 2) * (m₁.den * m₀.den)
    + m₁.num * m₀.den * z.2 + m₀.num * m₁.den * z.1, ?_⟩
  have h1 : m₁ * m₁.den = m₁.num := Rat.mul_den_eq_num m₁
  have h0 : m₀ * m₀.den = m₀.num := Rat.mul_den_eq_num m₀
  have hd1 : (m₁.den : ℚ) ≠ 0 := by exact_mod_cast m₁.den_ne_zero
  have hd0 : (m₀.den : ℚ) ≠ 0 := by exact_mod_cast m₀.den_ne_zero
  have key : Fq qa qb qc m₁ m₀ z
      = (((qa * z.2 ^ 2 + qb * z.2 * z.1 + qc * z.1 ^ 2) * (m₁.den * m₀.den)
        + m₁.num * m₀.den * z.2 + m₀.num * m₁.den * z.1 : ℤ) : ℚ)
        / ((m₁.den * m₀.den : ℕ) : ℚ) := by
    rw [eq_div_iff (by push_cast; exact mul_ne_zero hd1 hd0)]
    simp only [Fq]
    push_cast
    linear_combination ((z.2 : ℚ) * m₀.den) * h1 + ((z.1 : ℚ) * m₁.den) * h0
  rw [key]
  push_cast
  ring

end Reduce

open Reduce

/-! ## The sign lemma -/

/-- Sign of the leading remaining coefficient at the slope `α`, read off along an orbit of the
shifted quadratic form. -/
theorem orbit_sign {α : ℝ} (h : Adm a α δ₀ false) (qa qb qc : ℤ) (hqa : 0 < qa)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) (_hα : 0 < α) (m₁ m₀ : ℚ)
    (w : ℚ[X]) (j : ℕ) (hj : 2 ≤ j) (C δ₁ Y : ℝ) (hδ₁ : 0 < δ₁)
    (hub : ∀ z ∈ cone α δ₁ false, Y ≤ z.1 →
      pv a z ≤ C * z.1 * (1 + (Fq qa qb qc m₁ m₀ z : ℝ) ^ 2)
        + (z.1 : ℝ) ^ j * aeval ((z.2 : ℝ) / z.1) w + C * (z.1 : ℝ) ^ (j - 1)) :
    0 ≤ aeval α w := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨δw, hδw, -, hw⟩ := exists_pos_near (-w) α (by simpa using hneg)
  obtain ⟨Y₀, δo, hδo, horb⟩ := exists_orbit qa qb qc hqa α hroot hirr m₁ m₀
  -- a starting point
  set n : ℤ := ⌈max Y₀ (1 / δo)⌉ with hn
  have hn1 : max Y₀ (1 / δo) ≤ (n : ℝ) := Int.le_ceil _
  have hnδ : 1 ≤ δo * (n : ℝ) := by
    have : 1 / δo ≤ (n : ℝ) := (le_max_right _ _).trans hn1
    rwa [div_le_iff₀ hδo, mul_comm] at this
  obtain ⟨ws, B, hmono, hB, hF⟩ := horb (n, round (α * n)) ((le_max_left _ _).trans hn1) (by
    have := abs_sub_round (α * (n : ℝ))
    rw [abs_sub_comm] at this
    simp only
    linarith)
  set k : ℝ := ((Fq qa qb qc m₁ m₀ (n, round (α * n)) : ℚ) : ℝ) with hk
  set c : ℝ := -aeval α w / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hδ₂ : 0 < min (min δ₀ δ₁) δw := lt_min (lt_min h.pos hδ₁) hδw
  obtain ⟨i, hY', hpos, hcone⟩ := (orbit_eventually_cone ws hmono hB hδ₂
    (max (max Y 1) (|C| * (2 + k ^ 2) / c + 1))).exists
  have hmem : ws i ∈ cone α (min (min δ₀ δ₁) δw) false := mem_cone hpos hcone
  have h0 := h.nonneg _ (cone_mono ((min_le_left _ _).trans (min_le_left _ _)) hmem)
  have h1 := hub _ (cone_mono ((min_le_left _ _).trans (min_le_right _ _)) hmem)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hY'))
  rw [hF i, ← hk] at h1
  have hs : aeval (((ws i).2 : ℝ) / (ws i).1) w ≤ -c := by
    have := hw _ (slope_le (cone_mono (min_le_right _ _) hmem))
    simp only [map_neg] at this
    rw [hc]; linarith
  set y : ℝ := ((ws i).1 : ℝ) with hy
  have hy1 : 1 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hY')
  have hcy : |C| * (2 + k ^ 2) < c * y := by
    have : |C| * (2 + k ^ 2) / c + 1 ≤ y := (le_max_right _ _).trans hY'
    have h2 : |C| * (2 + k ^ 2) / c ≤ y - 1 := by linarith
    rw [div_le_iff₀ hc0] at h2
    linarith
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have hP1 : 1 ≤ y ^ j' := one_le_pow₀ hy1
  have hyP : y ≤ y ^ j' := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ j' := pow_le_pow_right₀ hy1 (by omega)
  have hP0 : 0 < y ^ j' := by linarith
  have e1 : C * y * (1 + k ^ 2) ≤ |C| * y ^ j' * (1 + k ^ 2) := by
    have : C * y ≤ |C| * y ^ j' :=
      mul_le_mul (le_abs_self C) hyP (by linarith) (abs_nonneg C)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e2 : C * y ^ j' ≤ |C| * y ^ j' := mul_le_mul_of_nonneg_right (le_abs_self C) hP0.le
  have e3 : y ^ (j' + 1) * aeval (((ws i).2 : ℝ) / (ws i).1) w ≤ y ^ j' * y * (-c) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have e4 : 0 < y ^ j' * (c * y - |C| * (2 + k ^ 2)) := mul_pos hP0 (by linarith)
  linarith

end FueterPolya.DegreeFive

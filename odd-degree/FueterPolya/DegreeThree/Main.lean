import FueterPolya.RationalDescent
import FueterPolya.DegreeThree.Facts
import FueterPolya.DegreeThree.Count

/-!
# A pairing polynomial does not have total degree three

Along directions `τ ∈ [0, 1]` a cubic polynomial with a positive leading form grows cubically;
near a zero direction of the leading form, which is rational, the quadratic part is positive.
Compactness gives uniform lower bounds, and a count of lattice points with small values
contradicts surjectivity.
-/

noncomputable section

namespace FueterPolya.DegreeThree

open Set

/-- A rational number in `[0, 1]` is the direction of a lattice point of the quadrant. -/
theorem rat_dir (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ x y : ℕ, 0 < x + y ∧ (r : ℝ) = (y : ℝ) / ((x : ℝ) + y) := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.2 h0
  have hle : r.num ≤ r.den := by
    have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    rw [← Rat.num_div_den r, div_le_one hd] at h1
    exact_mod_cast h1
  refine ⟨r.den - r.num.toNat, r.num.toNat, ?_, ?_⟩
  · have := r.den_pos
    omega
  · have hy : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hn
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    have hs : ((r.den - r.num.toNat : ℕ) : ℝ) + (r.num.toNat : ℕ) = r.den := by
      have : r.den - r.num.toNat + r.num.toNat = r.den := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
    rw [hs, hy, Rat.cast_def]

/-- The leading form along the direction `τ`. -/
def g3 (a b c d : ℚ) (τ : ℝ) : ℝ :=
  (a : ℝ) + ((b - 3 * a : ℚ) : ℝ) * τ + ((3 * a - 2 * b + c : ℚ) : ℝ) * τ ^ 2
    + ((-a + b - c + d : ℚ) : ℝ) * τ ^ 3

/-- The quadratic form along the direction `τ`. -/
def g2 (e20 e11 e02 : ℚ) (τ : ℝ) : ℝ :=
  (e20 : ℝ) * (1 - τ) ^ 2 + e11 * (1 - τ) * τ + e02 * τ ^ 2

/-- The linear form along the direction `τ`. -/
def g1 (e10 e01 : ℚ) (τ : ℝ) : ℝ := (e10 : ℝ) * (1 - τ) + e01 * τ

variable {a b c d e20 e11 e02 e10 e01 e00 : ℚ}

theorem value_eq (x y : ℕ) (s τ : ℝ) (hx : (x : ℝ) = s * (1 - τ)) (hy : (y : ℝ) = s * τ) :
    ((MvPolynomial.eval (pt ℚ x y) (cubicPoly a b c d e20 e11 e02 e10 e01 e00) : ℚ) : ℝ)
      = s ^ 3 * g3 a b c d τ + s ^ 2 * g2 e20 e11 e02 τ + s * g1 e10 e01 τ + e00 := by
  rw [eval_cubicPoly]
  push_cast
  rw [hx, hy]
  simp only [g3, g2, g1]
  push_cast
  ring

theorem form_eq (x y : ℕ) (s τ : ℝ) (hx : (x : ℝ) = s * (1 - τ)) (hy : (y : ℝ) = s * τ) :
    ((a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 : ℚ) : ℝ) = s ^ 3 * g3 a b c d τ := by
  push_cast
  rw [hx, hy]
  simp only [g3]
  push_cast
  ring

theorem quad_eq (x y : ℕ) (s τ : ℝ) (hx : (x : ℝ) = s * (1 - τ)) (hy : (y : ℝ) = s * τ) :
    ((e20 * x ^ 2 + e11 * x * y + e02 * y ^ 2 : ℚ) : ℝ) = s ^ 2 * g2 e20 e11 e02 τ := by
  push_cast
  rw [hx, hy]
  simp only [g2]
  ring

/-- Coordinates `(s, τ)` of a lattice point. -/
theorem exists_coords (x y : ℕ) : ∃ s τ : ℝ, 0 ≤ s ∧ τ ∈ Icc (0 : ℝ) 1 ∧ s = (x : ℝ) + y
    ∧ τ = (y : ℝ) / ((x : ℝ) + y) ∧ (x : ℝ) = s * (1 - τ) ∧ (y : ℝ) = s * τ := by
  have hx : (0 : ℝ) ≤ x := by positivity
  have hy : (0 : ℝ) ≤ y := by positivity
  rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    exact ⟨0, 0, le_rfl, ⟨le_rfl, zero_le_one⟩, by simp, by simp, by simp, by simp⟩
  · have hs : (0 : ℝ) < (x : ℝ) + y := by exact_mod_cast hpos
    refine ⟨(x : ℝ) + y, (y : ℝ) / ((x : ℝ) + y), hs.le, ⟨by positivity, ?_⟩, rfl, rfl, ?_, ?_⟩
    · rw [div_le_one hs]
      linarith
    · field_simp
      ring
    · field_simp

theorem continuous_g3 : Continuous (g3 a b c d) := by
  unfold g3
  fun_prop

theorem continuous_g2 : Continuous (g2 e20 e11 e02) := by
  unfold g2
  fun_prop

theorem continuous_g1 : Continuous (g1 e10 e01) := by
  unfold g1
  fun_prop

/-- The leading form is nonnegative in every direction of the quadrant. -/
theorem g3_nonneg (hN : NatValued (cubicPoly a b c d e20 e11 e02 e10 e01 e00)) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 ≤ g3 a b c d τ := by
  have hrat : ∀ x y : ℕ, 0 < x + y → 0 ≤ g3 a b c d ((y : ℝ) / ((x : ℝ) + y)) := by
    intro x y hxy
    obtain ⟨s, τ', hs, -, hs', hτ', hx, hy⟩ := exists_coords x y
    rw [← hτ']
    have h1 : (0 : ℝ) ≤ ((a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 : ℚ) : ℝ) := by
      exact_mod_cast form_nonneg hN x y
    rw [form_eq x y s τ' hx hy] at h1
    have hspos : 0 < s := by rw [hs']; exact_mod_cast hxy
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ t in nhds τ, g3 a b c d t < 0 :=
    continuous_g3.continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · have := hrat 0 1 (by norm_num)
    rw [h1] at hneg
    norm_num at this
    linarith
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right τ hδ) h1)
    have hr0 : (0 : ℝ) ≤ r := hτ.1.trans hr1.le
    have hr1' : (r : ℝ) ≤ 1 := (hr2.trans_le (min_le_right _ _)).le
    obtain ⟨x, y, hxy, hry⟩ := rat_dir r (by exact_mod_cast hr0) (by exact_mod_cast hr1')
    have h2 := hrat x y hxy
    rw [← hry] at h2
    have h3 : g3 a b c d r < 0 := by
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [hr2.trans_le (min_le_left _ _)]
    linarith

/-- The local lower bound at every direction. -/
theorem local_bound (hN : NatValued (cubicPoly a b c d e20 e11 e02 e10 e01 e00))
    (hI : InjOnQuadrant (cubicPoly a b c d e20 e11 e02 e10 e01 e00))
    (hlead : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ c' > 0, ∃ C' : ℝ, ∀ s : ℝ, 0 ≤ s → ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < δ →
      c' * s ^ 2 - C' ≤ s ^ 3 * g3 a b c d τ + s ^ 2 * g2 e20 e11 e02 τ + s * g1 e10 e01 τ + e00 ∧
      c' * s ^ 3 * |τ - τ₀| ^ 3 - C'
        ≤ s ^ 3 * g3 a b c d τ + s ^ 2 * g2 e20 e11 e02 τ + s * g1 e10 e01 τ + e00 := by
  obtain ⟨G2, hG2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_g2 (e20 := e20) (e11 := e11) (e02 := e02)).continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨G1, hG1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_g1 (e10 := e10) (e01 := e01)).continuousOn (s := Icc (0 : ℝ) 1)
  have hG2' : ∀ τ ∈ Icc (0 : ℝ) 1, |g2 e20 e11 e02 τ| ≤ max G2 G1 := fun τ hτ =>
    (hG2 τ hτ).trans (le_max_left _ _)
  have hG1' : ∀ τ ∈ Icc (0 : ℝ) 1, |g1 e10 e01 τ| ≤ max G2 G1 := fun τ hτ =>
    (hG1 τ hτ).trans (le_max_right _ _)
  have hnn := g3_nonneg hN
  have hne : ¬(a = 0 ∧ b - 3 * a = 0 ∧ 3 * a - 2 * b + c = 0 ∧ -a + b - c + d = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    exact hlead ⟨h1, by linarith, by linarith, by linarith⟩
  rcases (hnn τ₀ hτ₀).lt_or_eq with hpos | hzero
  · exact local_pos _ _ _ e00 τ₀ (max G2 G1) hτ₀ continuous_g3.continuousAt hpos hG2' hG1'
  · -- the zero direction is rational
    have hrat : ∃ r : ℚ, τ₀ = r := by
      rcases eq_or_lt_of_le hτ₀.1 with h0 | h0
      · exact ⟨0, by rw [← h0]; simp⟩
      rcases eq_or_lt_of_le hτ₀.2 with h1 | h1
      · exact ⟨1, by rw [h1]; simp⟩
      have hd := deriv_zero_of_min (a : ℝ) ((b - 3 * a : ℚ) : ℝ) ((3 * a - 2 * b + c : ℚ) : ℝ)
        ((-a + b - c + d : ℚ) : ℝ) τ₀ h0 h1 hzero.symm hnn
      exact rational_of_double_root _ _ _ _ hne τ₀ hzero.symm hd
    obtain ⟨r, hr⟩ := hrat
    obtain ⟨x, y, hxy, hry⟩ := rat_dir r (by rw [hr] at hτ₀; exact_mod_cast hτ₀.1)
      (by rw [hr] at hτ₀; exact_mod_cast hτ₀.2)
    obtain ⟨s, τ', hs, -, hs', hτ', hx, hy⟩ := exists_coords x y
    have hττ : τ' = τ₀ := by rw [hτ', ← hry, hr]
    subst hττ
    have hspos : 0 < s := by rw [hs']; exact_mod_cast hxy
    have hH : a * (x : ℚ) ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 = 0 := by
      have := form_eq (a := a) (b := b) (c := c) (d := d) x y s τ' hx hy
      rw [← hzero, mul_zero] at this
      exact_mod_cast this
    have hQ := quad_pos hN hI x y hxy hH
    have hQ' : (0 : ℝ) < ((e20 * x ^ 2 + e11 * x * y + e02 * y ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hQ
    rw [quad_eq x y s τ' hx hy] at hQ'
    have hg2 : 0 < g2 e20 e11 e02 τ' := (mul_pos_iff_of_pos_left (by positivity)).1 hQ'
    -- the cubic lower bound for the leading form
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, p = Polynomial.C (a : ℝ)
        + Polynomial.C ((b - 3 * a : ℚ) : ℝ) * Polynomial.X
        + Polynomial.C ((3 * a - 2 * b + c : ℚ) : ℝ) * Polynomial.X ^ 2
        + Polynomial.C ((-a + b - c + d : ℚ) : ℝ) * Polynomial.X ^ 3 := ⟨_, rfl⟩
    have hpe : ∀ τ : ℝ, p.eval τ = g3 a b c d τ := by
      intro τ
      simp [hp, g3]
    have hp0 : p ≠ 0 := by
      intro h0
      have e : ∀ τ : ℝ, g3 a b c d τ = 0 := fun τ => by rw [← hpe, h0, Polynomial.eval_zero]
      have e0 := e 0
      have e1 := e 1
      have e2 := e (-1)
      have e3 := e 2
      simp only [g3] at e0 e1 e2 e3
      norm_num at e0 e1 e2 e3
      apply hne
      have hA : (a : ℝ) = 0 := by exact_mod_cast e0
      have hC : ((3 * a - 2 * b + c : ℚ) : ℝ) = 0 := by push_cast at *; linarith
      have hD : ((-a + b - c + d : ℚ) : ℝ) = 0 := by push_cast at *; linarith
      have hB : ((b - 3 * a : ℚ) : ℝ) = 0 := by push_cast at *; linarith
      exact ⟨by exact_mod_cast hA, by exact_mod_cast hB, by exact_mod_cast hC,
        by exact_mod_cast hD⟩
    have hdeg : p.natDegree ≤ 3 := by
      rw [hp]
      compute_degree
    obtain ⟨κ, hκ, δ₁, hδ₁, hb⟩ := factor_bound p hp0 hdeg τ' hτ₀
      (fun τ hτ => by rw [hpe]; exact hnn τ hτ)
    exact local_zero _ _ _ e00 τ' (max G2 G1) κ δ₁ hκ hδ₁
      (fun τ hτ hd => by rw [← hpe]; exact hb τ hτ hd) continuous_g2.continuousAt hg2 hG1'

/-- A rational polynomial of total degree three is not a pairing polynomial. -/
theorem cubic_not_pairing (h : Pairing (cubicPoly a b c d e20 e11 e02 e10 e01 e00))
    (hlead : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : False := by
  obtain ⟨hN, hI, hS⟩ := (pairing_iff _).1 h
  obtain ⟨R, c', C', hc', hgood⟩ := good_Icc
    (fun s τ => s ^ 3 * g3 a b c d τ + s ^ 2 * g2 e20 e11 e02 τ + s * g1 e10 e01 τ + e00)
    (local_bound hN hI hlead)
  choose val hval using hN
  refine no_bijection val (fun n => ?_) R c' C' hc' fun x y => ?_
  · obtain ⟨x, y, hxy⟩ := hS n
    refine ⟨x, y, ?_⟩
    rw [hval x y] at hxy
    exact_mod_cast hxy
  · obtain ⟨s, τ, hs, hτ, hs', -, hx, hy⟩ := exists_coords x y
    obtain ⟨b1, r, hr, b2⟩ := hgood s hs τ hτ
    simp only at b1 b2
    have hv : ((val x y : ℕ) : ℝ)
        = s ^ 3 * g3 a b c d τ + s ^ 2 * g2 e20 e11 e02 τ + s * g1 e10 e01 τ + e00 := by
      rw [← value_eq x y s τ hx hy, hval x y]
      norm_cast
    rw [← hv] at b1 b2
    rw [← hs']
    refine ⟨b1, r, hr, ?_⟩
    have habs : |(y : ℝ) - r * s| = s * |τ - r| := by
      rw [hy, show s * τ - r * s = s * (τ - r) by ring, abs_mul, abs_of_nonneg hs]
    rw [habs, mul_pow, ← mul_assoc]
    exact b2

end FueterPolya.DegreeThree

namespace FueterPolya

open DegreeThree

/-- A pairing polynomial over `ℝ` does not have total degree three. -/
theorem not_pairing_of_totalDegree_eq_three (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    P.totalDegree ≠ 3 := by
  intro h3
  obtain ⟨Q, rfl⟩ := exists_rat_of_natValued P ((pairing_iff P).1 h).1
  rw [totalDegree_map_rat] at h3
  rw [pairing_map_iff] at h
  have hl := lead_ne_zero Q h3
  rw [eq_cubicPoly Q h3.le] at h
  exact cubic_not_pairing h hl

end FueterPolya

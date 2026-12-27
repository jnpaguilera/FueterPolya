import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs

/-!
# Rational zero directions of multiplicity four

The top form vanishes to order four along the axis, the coefficient of `n ^ 4` is zero and the
coefficient of `n ^ 3` is a constant `e`.  The three weighted-leading monomials are
`e * n ^ 3`, `f * u ^ 2 * n ^ 2` and `A * u ^ 4 * n` with `A > 0`.  This file bounds the remaining
terms against the weight `n ^ 3 + n * u ^ 4`, treats the case `e = 0`, derives the sign condition
on the quadratic `e + f * w + A * w ^ 2` by restricting to parabolas, and treats the case in which
that quadratic is positive definite on `w ≥ 0`.  The degenerate case of a double positive root is
left to another file.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ} {os : Bool}

/-! ## The weighted remainder -/

/-- What is left of the polynomial after removing the three monomials of top weight, where
`n` has weight two and `u` has weight one. -/
def E4 (a : Coeffs) (n u : ℝ) : ℝ :=
  pval a n u - ((a 3 0 : ℝ) * n ^ 3 + a 2 2 * u ^ 2 * n ^ 2 + a 1 4 * u ^ 4 * n)

/-- Each monomial occurring in the remainder is dominated by the weight times the small factor. -/
private theorem mono_le_weight (n x : ℝ) (hn : 1 ≤ n) (hx : 1 ≤ x) (j i : ℕ)
    (hji : (j ≤ 2 ∧ i ≤ 1) ∨ (j ≤ 1 ∧ i ≤ 3) ∨ (j = 0 ∧ i ≤ 5)) :
    n ^ j * x ^ i ≤ (1 / x + 1 / n + x / n) * (n ^ 3 + n * x ^ 4) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have e : (1 / x + 1 / n + x / n) * (n ^ 3 + n * x ^ 4)
      = n ^ 3 / x + n * x ^ 3 + n ^ 2 + x ^ 4 + n ^ 2 * x + x ^ 5 := by
    field_simp
    ring
  have p1 : 0 ≤ n ^ 3 / x := by positivity
  have p2 : 0 ≤ n * x ^ 3 := by positivity
  have p3 : 0 ≤ n ^ 2 := by positivity
  have p4 : 0 ≤ x ^ 4 := by positivity
  have p5 : 0 ≤ n ^ 2 * x := by positivity
  have p6 : 0 ≤ x ^ 5 := by positivity
  have mono : ∀ J I : ℕ, j ≤ J → i ≤ I → n ^ j * x ^ i ≤ n ^ J * x ^ I := fun J I hJ hI =>
    mul_le_mul (pow_le_pow_right₀ hn hJ) (pow_le_pow_right₀ hx hI) (by positivity) (by positivity)
  rw [e]
  rcases hji with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mono 2 1 h1 h2
    linarith
  · have := mono 1 3 h1 h2
    linarith
  · have := mono 0 5 h1.le h2
    linarith

private theorem abs_term_le (c n u B : ℝ) (j i : ℕ) (hn : 0 ≤ n) (hB : n ^ j * |u| ^ i ≤ B) :
    |c * n ^ j * u ^ i| ≤ |c| * B := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hn, mul_assoc]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

/-- The remainder is small compared with the weight `n ^ 3 + n * u ^ 4` as soon as `|u|` and
`n / |u|` are large. -/
theorem weighted_remainder (a : Coeffs) (hm : HighMult a) (hd : a 3 1 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n u : ℝ, 1 ≤ n → 1 ≤ |u| →
      |E4 a n u| ≤ C * (1 / |u| + 1 / n + |u| / n) * (n ^ 3 + n * u ^ 4) := by
  refine ⟨|(a 0 0 : ℝ)| + |(a 0 1 : ℝ)| + |(a 0 2 : ℝ)| + |(a 0 3 : ℝ)| + |(a 0 4 : ℝ)|
    + |(a 0 5 : ℝ)| + |(a 1 0 : ℝ)| + |(a 1 1 : ℝ)| + |(a 1 2 : ℝ)| + |(a 1 3 : ℝ)|
    + |(a 2 0 : ℝ)| + |(a 2 1 : ℝ)|, by positivity, fun n u hn hu => ?_⟩
  have hn0 : 0 ≤ n := by linarith
  have hu4 : u ^ 4 = |u| ^ 4 := ((by decide : Even 4).pow_abs u).symm
  rw [hu4, mul_assoc]
  set M : ℝ := (1 / |u| + 1 / n + |u| / n) * (n ^ 3 + n * |u| ^ 4) with hM
  have hB : ∀ j i : ℕ, (j ≤ 2 ∧ i ≤ 1) ∨ (j ≤ 1 ∧ i ≤ 3) ∨ (j = 0 ∧ i ≤ 5) →
      n ^ j * |u| ^ i ≤ M := fun j i hji => mono_le_weight n |u| hn hu j i hji
  have key : E4 a n u =
      (a 0 0 : ℝ) * n ^ 0 * u ^ 0 + (a 0 1 : ℝ) * n ^ 0 * u ^ 1 + (a 0 2 : ℝ) * n ^ 0 * u ^ 2 +
      (a 0 3 : ℝ) * n ^ 0 * u ^ 3 + (a 0 4 : ℝ) * n ^ 0 * u ^ 4 + (a 0 5 : ℝ) * n ^ 0 * u ^ 5 +
      (a 1 0 : ℝ) * n ^ 1 * u ^ 0 + (a 1 1 : ℝ) * n ^ 1 * u ^ 1 + (a 1 2 : ℝ) * n ^ 1 * u ^ 2 +
      (a 1 3 : ℝ) * n ^ 1 * u ^ 3 + (a 2 0 : ℝ) * n ^ 2 * u ^ 0 + (a 2 1 : ℝ) * n ^ 2 * u ^ 1 := by
    unfold E4
    rw [pval_explicit]
    simp only [hm.h50, hm.h41, hm.h32, hm.h23, hm.h40, hd, Rat.cast_zero]
    ring
  have t00 := abs_term_le (a 0 0) n u M 0 0 hn0 (hB 0 0 (by omega))
  have t01 := abs_term_le (a 0 1) n u M 0 1 hn0 (hB 0 1 (by omega))
  have t02 := abs_term_le (a 0 2) n u M 0 2 hn0 (hB 0 2 (by omega))
  have t03 := abs_term_le (a 0 3) n u M 0 3 hn0 (hB 0 3 (by omega))
  have t04 := abs_term_le (a 0 4) n u M 0 4 hn0 (hB 0 4 (by omega))
  have t05 := abs_term_le (a 0 5) n u M 0 5 hn0 (hB 0 5 (by omega))
  have t10 := abs_term_le (a 1 0) n u M 1 0 hn0 (hB 1 0 (by omega))
  have t11 := abs_term_le (a 1 1) n u M 1 1 hn0 (hB 1 1 (by omega))
  have t12 := abs_term_le (a 1 2) n u M 1 2 hn0 (hB 1 2 (by omega))
  have t13 := abs_term_le (a 1 3) n u M 1 3 hn0 (hB 1 3 (by omega))
  have t20 := abs_term_le (a 2 0) n u M 2 0 hn0 (hB 2 0 (by omega))
  have t21 := abs_term_le (a 2 1) n u M 2 1 hn0 (hB 2 1 (by omega))
  rw [abs_le] at t00 t01 t02 t03 t04 t05 t10 t11 t12 t13 t20 t21
  rw [key, abs_le]
  simp only [add_mul]
  constructor <;> linarith

/-! ## Reduction to the far part of the cone -/

/-- If the polynomial dominates `c * n ^ k` and `c * u ^ 4` on the part of a cone away from the
axis, with `k` equal to two or three, then it has a power saving on that cone: the rows near the
axis are handled one at a time. -/
private theorem saving_of_far (h : Adm a 0 δ₀ os) (k : ℕ) (hk : 2 ≤ k) (c δ : ℝ) (hc : 0 < c)
    (hδ : δ ≤ δ₀) (U : ℕ)
    (hfar : ∀ n u : ℤ, 0 < n → (os = true → 0 ≤ u) → (U : ℝ) ≤ |(u : ℝ)| →
      |(u : ℝ)| ≤ δ * n → c * (n : ℝ) ^ k ≤ pval a n u ∧ c * (u : ℝ) ^ 4 ≤ pval a n u) :
    PowerSaving (pv a) (cone 0 δ os) := by
  have hsub : cone 0 δ os ⊆ cone 0 δ₀ os := by
    rintro z ⟨h1, h2, h3⟩
    have hz : (0 : ℝ) < z.1 := by exact_mod_cast h1
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hδ hz.le), h3⟩
  have hnear : PowerSaving (pv a) {z | z ∈ cone 0 δ₀ os ∧ |z.2| ≤ U} := h.powerSaving_rows U
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hinv : (k : ℝ)⁻¹ + ((4 : ℕ) : ℝ)⁻¹ < 1 := by
    have : (k : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hk2
    norm_num
    linarith
  have hfarS : PowerSaving (pv a) {z | z ∈ cone 0 δ os ∧ (U : ℤ) < |z.2|} := by
    refine powerSaving_of_rows (fun _ => 0) c 0 hc k 4 (by omega) (by norm_num) hinv ?_
    rintro ⟨n, u⟩ ⟨⟨hn, hcone, hos⟩, hU⟩
    have hU' : (U : ℝ) ≤ |(u : ℝ)| := by
      have : ((U : ℤ) : ℝ) ≤ ((|u| : ℤ) : ℝ) := by exact_mod_cast (le_of_lt hU)
      simpa using this
    have hcone' : |(u : ℝ)| ≤ δ * n := by simpa using hcone
    obtain ⟨g1, g2⟩ := hfar n u hn hos hU' hcone'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    constructor
    · show c * |(n : ℝ)| ^ k - 0 ≤ pval a n u
      rw [abs_of_pos hn', sub_zero]
      exact g1
    · show c * |(u : ℝ) - 0| ^ 4 - 0 ≤ pval a n u
      rw [sub_zero, sub_zero, (by decide : Even 4).pow_abs]
      exact g2
  refine ((hnear.mono (?_ : {z | z ∈ cone 0 δ os ∧ |z.2| ≤ U} ⊆ _)).union hfarS).mono ?_
  · exact fun z hz => ⟨hsub hz.1, hz.2⟩
  · intro z hz
    rcases le_or_gt |z.2| (U : ℤ) with h1 | h1
    · exact Or.inl ⟨hz, h1⟩
    · exact Or.inr ⟨hz, h1⟩

/-! ## Vanishing coefficient of `n ^ 3` -/

theorem natDegree_co_le (a : Coeffs) (j : ℕ) : (co a j).natDegree ≤ 5 - j := by
  unfold co
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have := Finset.mem_range.mp hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_co (a : Coeffs) (j i : ℕ) :
    (co a j).coeff i = if i < 6 - j then a j i else 0 := by
  unfold co
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- Multiplicity four with vanishing coefficient of `n ^ 3`. -/
theorem saving_m4_e0 (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (he : a 3 0 = 0) : ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  obtain ⟨D, hD, hco2⟩ := h.co2_ge hm hd he
  have hc14 : (co a 1).coeff 4 = a 1 4 := by rw [coeff_co]; simp
  obtain ⟨U₁, hU₁, hlead⟩ := aeval_ge_lead_abs (co a 1) 4 (natDegree_co_le a 1)
    (by rw [hc14]; exact h14) (by decide)
  obtain ⟨C₀, hC₀, hb⟩ := abs_aeval_le (co a 0) 5 (natDegree_co_le a 0)
  rw [hc14] at hlead
  have hA : (0 : ℝ) < a 1 4 := by exact_mod_cast h14
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set δ₁ : ℝ := (a 1 4 : ℝ) / (4 * (C₀ + 1)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hCδ : C₀ * δ₁ ≤ (a 1 4 : ℝ) / 4 := by
    rw [hδ₁, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  set c : ℝ := min (1 / (D : ℝ)) ((a 1 4 : ℝ) / 4) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨min δ₀ δ₁, lt_min h.pos hδ₁0, saving_of_far h 2 le_rfl c _ hc (min_le_left _ _)
    ⌈U₁⌉₊ fun n u hn hos hU hcone => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  have hU₁u : U₁ ≤ |(u : ℝ)| := (Nat.le_ceil U₁).trans hU
  have hu1 : 1 ≤ |(u : ℝ)| := hU₁.trans hU₁u
  have hcone' : |(u : ℝ)| ≤ δ₁ * n :=
    hcone.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  have z3 : co a 3 = 0 := by simp [co, Finset.sum_range_succ, he, hd, hm.h32]
  have z4 : co a 4 = 0 := by simp [co, Finset.sum_range_succ, hm.h40, hm.h41]
  have z5 : co a 5 = 0 := by simp [co, hm.h50]
  have hrows : pval a n u = (n : ℝ) ^ 2 * aeval (u : ℝ) (co a 2)
      + n * aeval (u : ℝ) (co a 1) + aeval (u : ℝ) (co a 0) := by
    rw [pval_eq_rows]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, z3, z4, z5, map_zero]
    ring
  have h2 : 1 / (D : ℝ) ≤ aeval (u : ℝ) (co a 2) := by
    have e : aeval (u : ℝ) (co a 2) = (((co a 2).eval (u : ℚ) : ℚ) : ℝ) := by
      rw [← aeval_ratCast_eq]; simp
    have h3 : (((1 : ℚ) / D : ℚ) : ℝ) ≤ (((co a 2).eval (u : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.2 (hco2 u hos)
    rw [e]
    simpa using h3
  have h1 := hlead u hU₁u
  have h0 := (abs_le.mp (hb u hu1)).1
  have hu4 : (0 : ℝ) ≤ (u : ℝ) ^ 4 := by positivity
  have h5 : C₀ * |(u : ℝ)| ^ 5 ≤ (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) := by
    have e5 : |(u : ℝ)| ^ 5 = |(u : ℝ)| * (u : ℝ) ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]; ring
    rw [e5]
    calc C₀ * (|(u : ℝ)| * (u : ℝ) ^ 4) ≤ C₀ * (δ₁ * n * (u : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcone' hu4) hC₀
      _ = C₀ * δ₁ * (n * (u : ℝ) ^ 4) := by ring
      _ ≤ (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hCδ (mul_nonneg hn'.le hu4)
  have g2 : (n : ℝ) ^ 2 * (1 / (D : ℝ)) ≤ (n : ℝ) ^ 2 * aeval (u : ℝ) (co a 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have g1 : (n : ℝ) * ((a 1 4 : ℝ) / 2 * (u : ℝ) ^ 4) ≤ n * aeval (u : ℝ) (co a 1) :=
    mul_le_mul_of_nonneg_left h1 hn'.le
  have hmain : 1 / (D : ℝ) * (n : ℝ) ^ 2 + (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) ≤ pval a n u := by
    rw [hrows]; linarith
  have q1 : c * (n : ℝ) ^ 2 ≤ 1 / (D : ℝ) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have q2 : c * (u : ℝ) ^ 4 ≤ (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) := by
    calc c * (u : ℝ) ^ 4 ≤ (a 1 4 : ℝ) / 4 * (u : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hu4
      _ ≤ (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu4 hn1) (by positivity)
  have p1 : (0 : ℝ) ≤ 1 / (D : ℝ) * (n : ℝ) ^ 2 := by positivity
  have p2 : (0 : ℝ) ≤ (a 1 4 : ℝ) / 4 * (n * (u : ℝ) ^ 4) := by positivity
  exact ⟨by linarith, by linarith⟩

/-! ## The sign condition along parabolas -/

/-- The weighted-leading quadratic is nonnegative at every positive rational point, written with
a common denominator. -/
theorem m4_quad_nonneg (h : Adm a 0 δ₀ os) (hm : HighMult a) (hd : a 3 1 = 0) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) :
    0 ≤ a 3 0 * (q : ℚ) ^ 2 + a 2 2 * p * q + a 1 4 * (p : ℚ) ^ 2 := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  set P : ℚ[X] := pcomp a (C ((p : ℚ) * q) * X ^ 2) (C (p : ℚ) * X ^ 1) with hP
  have hc : ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone 0 δ₀ os,
      (C ((p : ℚ) * q) * X ^ 2 : ℚ[X]).eval (t : ℚ) = (z.1 : ℚ) ∧
      (C (p : ℚ) * X ^ 1 : ℚ[X]).eval (t : ℚ) = (z.2 : ℚ) := by
    obtain ⟨T, hT⟩ := exists_nat_gt (1 / δ₀)
    refine Filter.eventually_atTop.2 ⟨T + 1, fun t ht =>
      ⟨((p : ℤ) * q * (t : ℤ) ^ 2, (p : ℤ) * t), ⟨?_, ?_, fun _ => ?_⟩, by simp, by simp⟩⟩
    · show (0 : ℤ) < (p : ℤ) * q * (t : ℤ) ^ 2
      have ht0 : 0 < t := by omega
      positivity
    · have h1 : 1 / δ₀ < t := hT.trans_le (by exact_mod_cast (by omega : T ≤ t))
      rw [div_lt_iff₀ h.pos] at h1
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
      show |(((p : ℤ) * (t : ℤ) : ℤ) : ℝ) - 0 * (((p : ℤ) * q * (t : ℤ) ^ 2 : ℤ) : ℝ)|
        ≤ δ₀ * (((p : ℤ) * q * (t : ℤ) ^ 2 : ℤ) : ℝ)
      push_cast
      rw [zero_mul, sub_zero, abs_of_pos (by positivity)]
      have h2 : (1 : ℝ) ≤ δ₀ * (q * t) := by
        have : (t : ℝ) * δ₀ ≤ δ₀ * (q * t) := by nlinarith [h.pos]
        linarith
      calc (p : ℝ) * t = (p * t) * 1 := by ring
        _ ≤ (p * t) * (δ₀ * (q * t)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = δ₀ * (p * q * t ^ 2) := by ring
    · show (0 : ℤ) ≤ (p : ℤ) * t
      positivity
  have hl := h.leadingCoeff_nonneg _ _ hc
  have hexp : P = ∑ j ∈ range 6, ∑ i ∈ range (6 - j),
      C (a j i * ((p : ℚ) * q) ^ j * (p : ℚ) ^ i) * X ^ (2 * j + 1 * i) := pcomp_monomial a _ _ 2 1
  have hcoeff : ∀ k : ℕ, P.coeff k = ∑ j ∈ range 6, ∑ i ∈ range (6 - j),
      if k = 2 * j + 1 * i then a j i * ((p : ℚ) * q) ^ j * (p : ℚ) ^ i else 0 := by
    intro k
    rw [hexp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul_X_pow]
  have hdeg : P.natDegree ≤ 6 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hm.h50, hm.h41, hm.h32, hm.h23,
      hm.h40, hd]
    have e1 : ∀ m : ℕ, m ≤ 6 → ¬ k = m := fun m hm' => by omega
    simp [e1]
  have h6 := coeff_nonneg_of_leadingCoeff_nonneg P 6 hdeg hl
  rw [hcoeff] at h6
  simp [Finset.sum_range_succ] at h6
  have hfac : (0 : ℚ) < (p : ℚ) ^ 3 * q := by positivity
  have hrew : a 1 4 * ((p : ℚ) * q) * (p : ℚ) ^ 4 + a 2 2 * ((p : ℚ) * q) ^ 2 * (p : ℚ) ^ 2
      + a 3 0 * ((p : ℚ) * q) ^ 3
      = (p : ℚ) ^ 3 * q * (a 3 0 * (q : ℚ) ^ 2 + a 2 2 * p * q + a 1 4 * (p : ℚ) ^ 2) := by ring
  rw [hrew] at h6
  exact (mul_nonneg_iff_of_pos_left hfac).mp h6

/-- Either the weighted-leading quadratic has no positive root, or it has a double one. -/
theorem m4_dichotomy (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (he : 0 < a 3 0) :
    (0 ≤ a 2 2 ∨ a 2 2 ^ 2 < 4 * a 1 4 * a 3 0) ∨
      (a 2 2 < 0 ∧ a 2 2 ^ 2 = 4 * a 1 4 * a 3 0) := by
  have _ := he
  rcases le_or_gt 0 (a 2 2) with hf | hf
  · exact Or.inl (Or.inl hf)
  set w : ℚ := -a 2 2 / (2 * a 1 4) with hw
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hnum : 0 < w.num := Rat.num_pos.2 hw0
  have hden : 0 < w.den := w.den_pos
  have key := m4_quad_nonneg h hm hd w.num.natAbs w.den (Int.natAbs_pos.2 hnum.ne') hden
  have hcast : ((w.num.natAbs : ℕ) : ℚ) = w * w.den := by
    have h2 : ((w.num.natAbs : ℕ) : ℚ) = (w.num : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_pos hnum]
    rw [h2, Rat.mul_den_eq_num]
  rw [hcast] at key
  have hden' : (0 : ℚ) < w.den := by exact_mod_cast hden
  have hfact : a 3 0 * (w.den : ℚ) ^ 2 + a 2 2 * (w * w.den) * w.den + a 1 4 * (w * w.den) ^ 2
      = (w.den : ℚ) ^ 2 * (a 3 0 + a 2 2 * w + a 1 4 * w ^ 2) := by ring
  rw [hfact] at key
  have key' : 0 ≤ a 3 0 + a 2 2 * w + a 1 4 * w ^ 2 :=
    (mul_nonneg_iff_of_pos_left (by positivity)).mp key
  have hval : a 3 0 + a 2 2 * w + a 1 4 * w ^ 2
      = (4 * a 1 4 * a 3 0 - a 2 2 ^ 2) / (4 * a 1 4) := by
    rw [hw]
    field_simp
    ring
  rw [hval] at key'
  have hle : a 2 2 ^ 2 ≤ 4 * a 1 4 * a 3 0 := by
    rw [le_div_iff₀ (by linarith : (0 : ℚ) < 4 * a 1 4), zero_mul] at key'
    linarith
  rcases hle.lt_or_eq with h1 | h1
  · exact Or.inl (Or.inr h1)
  · exact Or.inr ⟨hf, h1⟩

/-! ## The strict case -/

/-- A binary quadratic form with positive outer coefficients which is positive definite on the
closed quadrant dominates a multiple of the sum of squares there. -/
private theorem quad_form_lower (e f A : ℝ) (he : 0 < e) (hA : 0 < A)
    (hs : 0 ≤ f ∨ f ^ 2 < 4 * A * e) :
    ∃ η > 0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      η * (x ^ 2 + y ^ 2) ≤ e * x ^ 2 + f * x * y + A * y ^ 2 := by
  rcases hs with hf | hf
  · refine ⟨min e A, lt_min he hA, fun x y hx hy => ?_⟩
    have h1 : min e A * x ^ 2 ≤ e * x ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg x)
    have h2 : min e A * y ^ 2 ≤ A * y ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg y)
    have h3 : 0 ≤ f * x * y := mul_nonneg (mul_nonneg hf hx) hy
    linarith
  · set η : ℝ := (4 * A * e - f ^ 2) / (4 * (A + e)) with hη
    have hAe : 0 < 4 * (A + e) := by linarith
    have hη0 : 0 < η := div_pos (by linarith) hAe
    have hk : η * (4 * (A + e)) = 4 * A * e - f ^ 2 := div_mul_cancel₀ _ hAe.ne'
    have hηe : η < e := by
      have : η * (4 * (A + e)) < e * (4 * (A + e)) := by nlinarith [sq_nonneg f, mul_pos he he]
      exact lt_of_mul_lt_mul_right this hAe.le
    refine ⟨η, hη0, fun x y _ _ => ?_⟩
    have id : 4 * (e - η) * ((e - η) * x ^ 2 + f * x * y + (A - η) * y ^ 2)
        = (2 * (e - η) * x + f * y) ^ 2 + 4 * η ^ 2 * y ^ 2 := by
      linear_combination (-y ^ 2) * hk
    have h1 : 0 ≤ 4 * (e - η) * ((e - η) * x ^ 2 + f * x * y + (A - η) * y ^ 2) := by
      rw [id]; positivity
    have h2 := (mul_nonneg_iff_of_pos_left (by linarith : 0 < 4 * (e - η))).mp h1
    linarith

/-- Multiplicity four with positive coefficient of `n ^ 3`, when the weighted-leading quadratic
has no nonnegative root. -/
theorem saving_m4_strict (h : Adm a 0 δ₀ os) (hm : HighMult a) (h14 : 0 < a 1 4) (hd : a 3 1 = 0)
    (he : 0 < a 3 0) (hs : 0 ≤ a 2 2 ∨ a 2 2 ^ 2 < 4 * a 1 4 * a 3 0) :
    ∃ δ > 0, PowerSaving (pv a) (cone 0 δ os) := by
  have heR : (0 : ℝ) < a 3 0 := by exact_mod_cast he
  have hAR : (0 : ℝ) < a 1 4 := by exact_mod_cast h14
  have hsR : (0 : ℝ) ≤ a 2 2 ∨ (a 2 2 : ℝ) ^ 2 < 4 * a 1 4 * a 3 0 := by
    rcases hs with h1 | h1
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast h1)
  obtain ⟨η, hη, hquad⟩ := quad_form_lower _ _ _ heR hAR hsR
  obtain ⟨C, hC, hE⟩ := weighted_remainder a hm hd
  set δ₁ : ℝ := min 1 (η / (4 * (C + 1))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (by positivity)
  have hCδ : C * δ₁ ≤ η / 4 := by
    have h1 : C * δ₁ ≤ C * (η / (4 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    have h2 : C * (η / (4 * (C + 1))) ≤ η / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  set U : ℕ := ⌈8 * C / η⌉₊ + 1 with hUdef
  have hU1 : (1 : ℝ) ≤ U := by
    rw [hUdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈8 * C / η⌉₊]
  have hUC : 8 * C ≤ η * U := by
    have h1 : 8 * C / η ≤ U := by
      rw [hUdef]; push_cast; linarith [Nat.le_ceil (8 * C / η)]
    rw [div_le_iff₀ hη] at h1
    linarith
  refine ⟨min δ₀ δ₁, lt_min h.pos hδ₁0, saving_of_far h 3 (by norm_num) (η / 2) _ (by positivity)
    (min_le_left _ _) U fun n u hn _ hUu hcone => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU0 : (0 : ℝ) < U := by linarith
  have hu1 : 1 ≤ |(u : ℝ)| := hU1.trans hUu
  have hu0 : 0 < |(u : ℝ)| := by linarith
  have hcone' : |(u : ℝ)| ≤ δ₁ * n :=
    hcone.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  have hun : |(u : ℝ)| ≤ n :=
    hcone'.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (η / (4 * (C + 1)))) hn'.le
      linarith)
  have hnU : (U : ℝ) ≤ n := hUu.trans hun
  have hn1 : (1 : ℝ) ≤ n := hU1.trans hnU
  have hu4 : (0 : ℝ) ≤ (u : ℝ) ^ 4 := by positivity
  set T : ℝ := (n : ℝ) ^ 3 + n * (u : ℝ) ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  have hW : 1 / |(u : ℝ)| + 1 / (n : ℝ) + |(u : ℝ)| / n ≤ 2 / U + δ₁ := by
    have w1 : 1 / |(u : ℝ)| ≤ 1 / U := one_div_le_one_div_of_le hU0 hUu
    have w2 : 1 / (n : ℝ) ≤ 1 / U := one_div_le_one_div_of_le hU0 hnU
    have w3 : |(u : ℝ)| / n ≤ δ₁ := by rw [div_le_iff₀ hn']; exact hcone'
    have : 2 / (U : ℝ) = 1 / U + 1 / U := by ring
    linarith
  have hCW : C * (1 / |(u : ℝ)| + 1 / (n : ℝ) + |(u : ℝ)| / n) ≤ η / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hW hC
    have h2 : C * (2 / (U : ℝ)) ≤ η / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hU0]
      linarith
    linarith
  have hEb : |E4 a n u| ≤ η / 2 * T := (hE n u hn1 hu1).trans (mul_le_mul_of_nonneg_right hCW hT0)
  have hmain : η * T ≤ (a 3 0 : ℝ) * (n : ℝ) ^ 3 + a 2 2 * (u : ℝ) ^ 2 * (n : ℝ) ^ 2
      + a 1 4 * (u : ℝ) ^ 4 * n := by
    have hq := hquad n ((u : ℝ) ^ 2) hn'.le (sq_nonneg _)
    have := mul_le_mul_of_nonneg_left hq hn'.le
    calc η * T = n * (η * ((n : ℝ) ^ 2 + ((u : ℝ) ^ 2) ^ 2)) := by rw [hT]; ring
      _ ≤ n * ((a 3 0 : ℝ) * (n : ℝ) ^ 2 + a 2 2 * n * (u : ℝ) ^ 2
            + a 1 4 * ((u : ℝ) ^ 2) ^ 2) := this
      _ = _ := by ring
  have hpv : η / 2 * T ≤ pval a n u := by
    have e : pval a n u = E4 a n u + ((a 3 0 : ℝ) * (n : ℝ) ^ 3 + a 2 2 * (u : ℝ) ^ 2 * (n : ℝ) ^ 2
        + a 1 4 * (u : ℝ) ^ 4 * n) := by unfold E4; ring
    rw [e]
    linarith [(abs_le.mp hEb).1]
  have hT3 : (n : ℝ) ^ 3 ≤ T := by rw [hT]; nlinarith
  have hT4 : (u : ℝ) ^ 4 ≤ T := by
    have : (u : ℝ) ^ 4 ≤ n * (u : ℝ) ^ 4 := le_mul_of_one_le_left hu4 hn1
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    rw [hT]; linarith
  have hη2 : 0 ≤ η / 2 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left hT3 hη2).trans hpv,
    (mul_le_mul_of_nonneg_left hT4 hη2).trans hpv⟩

end FueterPolya.DegreeFive

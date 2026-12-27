import Mathlib

/-!
# Coefficient tables for quintics in chart coordinates

A polynomial of total degree at most five in a height variable `n` and a transverse variable `u`
is stored as a bare table of rational coefficients.  This file provides the evaluation maps, the
restriction to polynomial curves, the row and homogeneous-form expansions, some elementary bounds
for one-variable polynomials, cones of lattice points, and the admissibility package consumed by
the case analysis.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

/-! ## Definitions -/

/-- A coefficient table: `a j i` is the coefficient of `n ^ j * u ^ i`.  Only the entries with
`j + i ≤ 5` are ever read. -/
abbrev Coeffs := ℕ → ℕ → ℚ

/-- Rational evaluation of a coefficient table. -/
def pvalQ (a : Coeffs) (n u : ℚ) : ℚ :=
  ∑ j ∈ range 6, ∑ i ∈ range (6 - j), a j i * n ^ j * u ^ i

/-- Real evaluation of a coefficient table. -/
def pval (a : Coeffs) (n u : ℝ) : ℝ :=
  ∑ j ∈ range 6, ∑ i ∈ range (6 - j), (a j i : ℝ) * n ^ j * u ^ i

/-- Evaluation of a coefficient table at a lattice point. -/
def pv (a : Coeffs) (z : ℤ × ℤ) : ℝ := pval a z.1 z.2

/-- Restriction of a coefficient table to the polynomial curve `(n, u) = (A, B)`. -/
def pcomp (a : Coeffs) (A B : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ range 6, ∑ i ∈ range (6 - j), C (a j i) * A ^ j * B ^ i

/-- The coefficient of `n ^ j`, as a polynomial in the transverse variable. -/
def co (a : Coeffs) (j : ℕ) : ℚ[X] := ∑ i ∈ range (6 - j), C (a j i) * X ^ i

/-- The homogeneous part of degree `k`, dehomogenised in the slope variable. -/
def form (a : Coeffs) (k : ℕ) : ℚ[X] := ∑ i ∈ range (k + 1), C (a (k - i) i) * X ^ i

/-- Lattice points of positive height whose slope is within `δ` of `s₀`; when `os` is set the
transverse coordinate is additionally required to be nonnegative. -/
def cone (s₀ δ : ℝ) (os : Bool) : Set (ℤ × ℤ) :=
  {z | 0 < z.1 ∧ |(z.2 : ℝ) - s₀ * z.1| ≤ δ * z.1 ∧ (os = true → 0 ≤ z.2)}

/-- The hypotheses on a coefficient table that the case analysis is allowed to use: nonnegativity
and injectivity on a cone, and the degree bound along polynomial curves lying in that cone. -/
structure Adm (a : Coeffs) (s₀ δ₀ : ℝ) (os : Bool) : Prop where
  pos : 0 < δ₀
  nonneg : ∀ z ∈ cone s₀ δ₀ os, 0 ≤ pv a z
  inj : Set.InjOn (pv a) (cone s₀ δ₀ os)
  curve : ∀ A B : ℚ[X], ¬(A.natDegree = 0 ∧ B.natDegree = 0) →
    (∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone s₀ δ₀ os,
      A.eval (t : ℚ) = (z.1 : ℚ) ∧ B.eval (t : ℚ) = (z.2 : ℚ)) →
    2 ≤ (pcomp a A B).natDegree

/-- The top form vanishes to order at least four along the axis and the coefficient of `n ^ 4`
is zero. -/
structure HighMult (a : Coeffs) : Prop where
  h50 : a 5 0 = 0
  h41 : a 4 1 = 0
  h32 : a 3 2 = 0
  h23 : a 2 3 = 0
  h40 : a 4 0 = 0

/-! ## Expansions -/

theorem pval_ratCast (a : Coeffs) (n u : ℚ) : pval a n u = ((pvalQ a n u : ℚ) : ℝ) := by
  simp [pval, pvalQ]

theorem eval_pcomp (a : Coeffs) (A B : ℚ[X]) (t : ℚ) :
    (pcomp a A B).eval t = pvalQ a (A.eval t) (B.eval t) := by
  simp [pcomp, pvalQ, eval_finsetSum]

theorem pval_eq_rows (a : Coeffs) (n u : ℝ) :
    pval a n u = ∑ j ∈ range 6, n ^ j * aeval u (co a j) := by
  simp only [pval, co, map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp; ring

/-- The real evaluation written out as its twenty-one monomials. -/
theorem pval_explicit (a : Coeffs) (n u : ℝ) :
    pval a n u =
      (a 0 0 : ℝ) * n ^ 0 * u ^ 0 + (a 0 1 : ℝ) * n ^ 0 * u ^ 1 + (a 0 2 : ℝ) * n ^ 0 * u ^ 2 +
      (a 0 3 : ℝ) * n ^ 0 * u ^ 3 + (a 0 4 : ℝ) * n ^ 0 * u ^ 4 + (a 0 5 : ℝ) * n ^ 0 * u ^ 5 +
      (a 1 0 : ℝ) * n ^ 1 * u ^ 0 + (a 1 1 : ℝ) * n ^ 1 * u ^ 1 + (a 1 2 : ℝ) * n ^ 1 * u ^ 2 +
      (a 1 3 : ℝ) * n ^ 1 * u ^ 3 + (a 1 4 : ℝ) * n ^ 1 * u ^ 4 + (a 2 0 : ℝ) * n ^ 2 * u ^ 0 +
      (a 2 1 : ℝ) * n ^ 2 * u ^ 1 + (a 2 2 : ℝ) * n ^ 2 * u ^ 2 + (a 2 3 : ℝ) * n ^ 2 * u ^ 3 +
      (a 3 0 : ℝ) * n ^ 3 * u ^ 0 + (a 3 1 : ℝ) * n ^ 3 * u ^ 1 + (a 3 2 : ℝ) * n ^ 3 * u ^ 2 +
      (a 4 0 : ℝ) * n ^ 4 * u ^ 0 + (a 4 1 : ℝ) * n ^ 4 * u ^ 1 + (a 5 0 : ℝ) * n ^ 5 * u ^ 0 := by
  simp only [pval, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The rational evaluation written out as its twenty-one monomials. -/
theorem pvalQ_explicit (a : Coeffs) (n u : ℚ) :
    pvalQ a n u =
      a 0 0 * n ^ 0 * u ^ 0 + a 0 1 * n ^ 0 * u ^ 1 + a 0 2 * n ^ 0 * u ^ 2 +
      a 0 3 * n ^ 0 * u ^ 3 + a 0 4 * n ^ 0 * u ^ 4 + a 0 5 * n ^ 0 * u ^ 5 +
      a 1 0 * n ^ 1 * u ^ 0 + a 1 1 * n ^ 1 * u ^ 1 + a 1 2 * n ^ 1 * u ^ 2 +
      a 1 3 * n ^ 1 * u ^ 3 + a 1 4 * n ^ 1 * u ^ 4 + a 2 0 * n ^ 2 * u ^ 0 +
      a 2 1 * n ^ 2 * u ^ 1 + a 2 2 * n ^ 2 * u ^ 2 + a 2 3 * n ^ 2 * u ^ 3 +
      a 3 0 * n ^ 3 * u ^ 0 + a 3 1 * n ^ 3 * u ^ 1 + a 3 2 * n ^ 3 * u ^ 2 +
      a 4 0 * n ^ 4 * u ^ 0 + a 4 1 * n ^ 4 * u ^ 1 + a 5 0 * n ^ 5 * u ^ 0 := by
  simp only [pvalQ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem pval_eq_forms (a : Coeffs) (n u : ℝ) (hn : n ≠ 0) :
    pval a n u = ∑ k ∈ range 6, n ^ k * aeval (u / n) (form a k) := by
  rw [pval_explicit]
  simp only [form, Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, aeval_C,
    aeval_X, map_pow, eq_ratCast]
  norm_num
  field_simp
  ring

theorem pcomp_comp (a : Coeffs) (A B L : ℚ[X]) :
    pcomp a (A.comp L) (B.comp L) = (pcomp a A B).comp L := by
  simp [pcomp, Polynomial.sum_comp]

theorem pcomp_monomial (a : Coeffs) (α β : ℚ) (wn wu : ℕ) :
    pcomp a (C α * X ^ wn) (C β * X ^ wu)
      = ∑ j ∈ range 6, ∑ i ∈ range (6 - j),
          C (a j i * α ^ j * β ^ i) * X ^ (wn * j + wu * i) := by
  unfold pcomp
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, C_mul, C_pow, pow_add, pow_mul]
  ring

theorem pcomp_row (a : Coeffs) (u : ℚ) :
    pcomp a X (C u) = ∑ j ∈ range 6, C ((co a j).eval u) * X ^ j := by
  unfold pcomp co
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, Finset.sum_mul,
    C_mul, C_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem natDegree_form_le (a : Coeffs) (k : ℕ) : (form a k).natDegree ≤ k := by
  unfold form
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-! ## One-variable bounds -/

/-- Real evaluation of a rational polynomial as an explicit sum up to a degree bound. -/
theorem aeval_eq_sum (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (u : ℝ) :
    aeval u p = ∑ i ∈ range (d + 1), (p.coeff i : ℝ) * u ^ i := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp [Rat.smul_def]

theorem abs_aeval_le (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ |u| → |aeval u p| ≤ C * |u| ^ d := by
  refine ⟨∑ i ∈ range (d + 1), |(p.coeff i : ℝ)|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun u hu => ?_⟩
  rw [aeval_eq_sum p d hd, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)

/-- Far from the origin a polynomial with positive coefficient in the top admissible degree
differs from that monomial by at most half of its absolute size. -/
theorem abs_aeval_sub_lead_le (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (hc : 0 < p.coeff d) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ |u| →
      |aeval u p - (p.coeff d : ℝ) * u ^ d| ≤ (p.coeff d : ℝ) / 2 * |u| ^ d := by
  have hc' : (0 : ℝ) < p.coeff d := by exact_mod_cast hc
  set S : ℝ := ∑ i ∈ range d, |(p.coeff i : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max 1 (2 * S / p.coeff d), le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ |u| := (le_max_left _ _).trans hu
  have hu0 : 0 < |u| := lt_of_lt_of_le one_pos hu1
  have hSu : S ≤ (p.coeff d : ℝ) / 2 * |u| := by
    have h := (le_max_right _ _).trans hu
    rw [div_le_iff₀ hc'] at h
    linarith
  rw [aeval_eq_sum p d hd, Finset.sum_range_succ, add_sub_cancel_right]
  have h1 : |∑ i ∈ range d, (p.coeff i : ℝ) * u ^ i| * |u| ≤ S * |u| ^ d := by
    rw [hS, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hu0.le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_pow, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu1 (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
  have h2 : S * |u| ^ d ≤ (p.coeff d : ℝ) / 2 * |u| ^ d * |u| := by
    have := mul_le_mul_of_nonneg_right hSu (pow_nonneg hu0.le d)
    linarith
  exact le_of_mul_le_mul_right (h1.trans h2) hu0

theorem aeval_ge_lead (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (hc : 0 < p.coeff d) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → (p.coeff d : ℝ) / 2 * u ^ d ≤ aeval u p := by
  obtain ⟨U, hU, h⟩ := abs_aeval_sub_lead_le p d hd hc
  refine ⟨U, hU, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := by linarith
  have := h u (by rwa [abs_of_nonneg hu0])
  rw [abs_of_nonneg hu0] at this
  linarith [(abs_le.mp this).1]

theorem aeval_ge_lead_abs (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (hc : 0 < p.coeff d)
    (hev : Even d) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ |u| → (p.coeff d : ℝ) / 2 * u ^ d ≤ aeval u p := by
  obtain ⟨U, hU, h⟩ := abs_aeval_sub_lead_le p d hd hc
  refine ⟨U, hU, fun u hu => ?_⟩
  have := h u hu
  rw [hev.pow_abs] at this
  linarith [(abs_le.mp this).1]

theorem poly_ge_sq (p : ℚ[X]) (hd : 2 ≤ p.natDegree) (hl : 0 < p.leadingCoeff) (M : ℝ) :
    ∃ c > 0, ∃ K : ℝ, ∀ x : ℝ, -M ≤ x → c * x ^ 2 - K ≤ aeval x p := by
  have hl' : (0 : ℝ) < p.coeff p.natDegree := by exact_mod_cast hl
  obtain ⟨U, hU, h⟩ := aeval_ge_lead p p.natDegree le_rfl hl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := U)).exists_bound_of_continuousOn
    (f := fun x : ℝ => aeval x p) (Polynomial.continuous_aeval p).continuousOn
  set c : ℝ := (p.coeff p.natDegree : ℝ) / 2 with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, |B| + c * (M ^ 2 + U ^ 2), fun x hx => ?_⟩
  have hK : 0 ≤ |B| + c * (M ^ 2 + U ^ 2) := by positivity
  rcases le_total U x with hUx | hxU
  · have hx1 : 1 ≤ x := hU.trans hUx
    have hpow : x ^ 2 ≤ x ^ p.natDegree := pow_le_pow_right₀ hx1 hd
    have := h x hUx
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  · have hb := hB x ⟨hx, hxU⟩
    rw [Real.norm_eq_abs] at hb
    have hx2 : x ^ 2 ≤ M ^ 2 + U ^ 2 := by
      rcases le_total 0 x with h0 | h0
      · nlinarith [sq_nonneg M]
      · nlinarith [sq_nonneg U]
    have := mul_le_mul_of_nonneg_left hx2 hc.le
    linarith [(abs_le.mp hb).1, le_abs_self B]

theorem abs_aeval_sub_le (p : ℚ[X]) (s₀ : ℝ) :
    ∃ C : ℝ, ∀ s : ℝ, |s - s₀| ≤ 1 → |aeval s p - aeval s₀ p| ≤ C * |s - s₀| := by
  set q : ℝ[X] := p.map (algebraMap ℚ ℝ) with hq
  set g : ℝ[X] := q /ₘ (X - C s₀) with hg
  have hdecomp : ∀ s : ℝ, aeval s p - aeval s₀ p = (s - s₀) * g.eval s := by
    intro s
    have h := congrArg (Polynomial.eval s) (modByMonic_add_div q (X - C s₀))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h
    rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← hq, ← h]
    ring
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).exists_bound_of_continuousOn
    (f := fun x : ℝ => g.eval x) g.continuous.continuousOn
  refine ⟨B, fun s hs => ?_⟩
  have hmem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb := hB s hmem
  rw [Real.norm_eq_abs] at hb
  rw [hdecomp, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

/-- Domination of a lower monomial by a reference monomial deep inside a narrow cone and away
from the axis. -/
theorem mono_dom (J I j i : ℕ) (hj : j ≤ J) (hji : j + i ≤ J + I) (hne : (j, i) ≠ (J, I))
    (δ U n u : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hU : 1 ≤ U) (hn : 0 < n) (hu : U ≤ |u|)
    (hcone : |u| ≤ δ * n) : n ^ j * |u| ^ i ≤ max δ U⁻¹ * (n ^ J * |u| ^ I) := by
  set m : ℝ := max δ U⁻¹ with hm
  have hU0 : 0 < U := lt_of_lt_of_le one_pos hU
  have hm0 : 0 < m := lt_of_lt_of_le hδ (le_max_left _ _)
  have hm1 : m ≤ 1 := max_le hδ1 (inv_le_one_of_one_le₀ hU)
  have hu1 : 1 ≤ |u| := hU.trans hu
  have hu0 : 0 < |u| := lt_of_lt_of_le one_pos hu1
  have hun : |u| ≤ m * n := hcone.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)
  have hmu : 1 ≤ m * |u| := by
    have h1 : U⁻¹ * U ≤ m * |u| :=
      mul_le_mul (le_max_right _ _) hu hU0.le hm0.le
    rwa [inv_mul_cancel₀ hU0.ne'] at h1
  have hn1 : 1 ≤ n := by nlinarith
  have hmn : 1 ≤ m * n := hu1.trans hun
  have hnJ : 0 ≤ n ^ j := pow_nonneg hn.le _
  have huI : 0 ≤ |u| ^ I := pow_nonneg hu0.le _
  rcases le_or_gt i I with hiI | hiI
  · rcases hj.lt_or_eq with hjJ | rfl
    · calc n ^ j * |u| ^ i ≤ n ^ j * |u| ^ I :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hiI) hnJ
        _ ≤ (m * n) * (n ^ j * |u| ^ I) := le_mul_of_one_le_left (mul_nonneg hnJ huI) hmn
        _ = m * (n ^ (j + 1) * |u| ^ I) := by ring
        _ ≤ m * (n ^ J * |u| ^ I) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 hjJ) huI) hm0.le
    · have hiI' : i < I := lt_of_le_of_ne hiI fun h => hne (by rw [h])
      calc n ^ j * |u| ^ i ≤ (m * |u|) * (n ^ j * |u| ^ i) :=
            le_mul_of_one_le_left (mul_nonneg hnJ (pow_nonneg hu0.le _)) hmu
        _ = m * (n ^ j * |u| ^ (i + 1)) := by ring
        _ ≤ m * (n ^ j * |u| ^ I) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hiI') hnJ) hm0.le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hiI
    have hk : j + (k + 1) ≤ J := by omega
    have hmk : m ^ (k + 1) ≤ m := by
      calc m ^ (k + 1) ≤ m ^ 1 := pow_le_pow_of_le_one hm0.le hm1 (by omega)
        _ = m := pow_one m
    calc n ^ j * |u| ^ (I + k + 1) = n ^ j * |u| ^ I * |u| ^ (k + 1) := by ring
      _ ≤ n ^ j * |u| ^ I * (m * n) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hun _) (mul_nonneg hnJ huI)
      _ = m ^ (k + 1) * (n ^ (j + (k + 1)) * |u| ^ I) := by ring
      _ ≤ m * (n ^ (j + (k + 1)) * |u| ^ I) :=
          mul_le_mul_of_nonneg_right hmk (mul_nonneg (pow_nonneg hn.le _) huI)
      _ ≤ m * (n ^ J * |u| ^ I) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 hk) huI) hm0.le

/-! ## A positive quadratic on a lattice -/

theorem quad_pos_on_lattice (A B C : ℝ) (hA : 0 < A) (D : ℕ) (hD : 0 < D) (S : Set ℝ)
    (hS : ∀ t ∈ S, ∃ m : ℤ, t = (m : ℝ) / D) (hpos : ∀ t ∈ S, 0 < A * t ^ 2 + B * t + C) :
    ∃ η > 0, ∀ t ∈ S, η * (1 + t ^ 2) ≤ A * t ^ 2 + B * t + C := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set T : ℝ := 2 * (|B| + |C|) / A + 2 with hT
  have hfar : ∀ t : ℝ, T ≤ |t| → A / 4 * (1 + t ^ 2) ≤ A * t ^ 2 + B * t + C := by
    intro t ht
    have hq : 0 ≤ 2 * (|B| + |C|) / A := by positivity
    have ht1 : 1 ≤ |t| := by linarith
    have h1 : 2 * (|B| + |C|) ≤ A * |t| := by
      have : 2 * (|B| + |C|) / A ≤ |t| := by linarith
      rw [div_le_iff₀ hA] at this
      linarith
    have h2 : |B| * |t| + |C| ≤ A * t ^ 2 / 2 := by
      have h3 : 2 * (|B| + |C|) * |t| ≤ A * |t| * |t| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
      have h4 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      have h5 : |C| ≤ |C| * |t| := le_mul_of_one_le_right (abs_nonneg C) ht1
      nlinarith
    have h6 : -(|B| * |t|) ≤ B * t := by
      rw [← abs_mul]; exact neg_abs_le _
    have h7 : (1 : ℝ) ≤ t ^ 2 := by
      rw [← sq_abs]; nlinarith
    nlinarith [neg_abs_le C]
  set F : Set ℝ := {t | t ∈ S ∧ |t| ≤ T} with hF
  have hFfin : F.Finite := by
    refine ((Set.finite_Icc (-⌈T * D⌉) ⌈T * D⌉).image fun m : ℤ => (m : ℝ) / D).subset ?_
    rintro t ⟨htS, htT⟩
    obtain ⟨m, rfl⟩ := hS t htS
    refine ⟨m, ?_, rfl⟩
    rw [abs_div, abs_of_pos hD', div_le_iff₀ hD', abs_le] at htT
    have hceil : T * D ≤ (⌈T * D⌉ : ℝ) := Int.le_ceil _
    constructor
    · have : ((-⌈T * D⌉ : ℤ) : ℝ) ≤ m := by push_cast; linarith [htT.1]
      exact_mod_cast this
    · have : (m : ℝ) ≤ (⌈T * D⌉ : ℤ) := by linarith [htT.2]
      exact_mod_cast this
  set g : ℝ → ℝ := fun t => (A * t ^ 2 + B * t + C) / (1 + t ^ 2) with hg
  have hden : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨A / 4, by positivity, fun t ht => ?_⟩
    rcases le_or_gt T |t| with h | h
    · exact hfar t h
    · exact absurd (show t ∈ F from ⟨ht, h.le⟩) (by rw [hFe]; exact Set.notMem_empty t)
  · obtain ⟨t₀, ht₀, hmin⟩ := Set.exists_min_image F g hFfin hFne
    have hg0 : 0 < g t₀ := div_pos (hpos t₀ ht₀.1) (hden t₀)
    refine ⟨min (A / 4) (g t₀), lt_min (by positivity) hg0, fun t ht => ?_⟩
    rcases le_or_gt T |t| with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hden t).le).trans (hfar t h)
    · have h1 : g t₀ ≤ g t := hmin t ⟨ht, h.le⟩
      have h2 : min (A / 4) (g t₀) ≤ g t := (min_le_right _ _).trans h1
      rwa [hg, le_div_iff₀ (hden t)] at h2

/-! ## Cones -/

/-- A cone contains only finitely many lattice points of bounded height. -/
theorem cone_low_finite (s₀ δ : ℝ) (os : Bool) (Y : ℝ) :
    {z ∈ cone s₀ δ os | (z.1 : ℝ) ≤ Y}.Finite := by
  set R : ℝ := (|s₀| + |δ|) * Y with hR
  refine ((Set.finite_Icc (1 : ℤ) ⌈Y⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
  rintro ⟨n, u⟩ ⟨⟨hn, hc, -⟩, hY⟩
  simp only at hn hc hY
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : |(u : ℝ)| ≤ R := by
    have h1 : |(u : ℝ)| ≤ |(u : ℝ) - s₀ * n| + |s₀ * n| := by
      simpa using abs_add_le ((u : ℝ) - s₀ * n) (s₀ * n)
    have h2 : |s₀ * n| = |s₀| * n := by rw [abs_mul, abs_of_pos hn']
    have h3 : δ * n ≤ |δ| * n := mul_le_mul_of_nonneg_right (le_abs_self δ) hn'.le
    have h4 : (|s₀| + |δ|) * n ≤ (|s₀| + |δ|) * Y :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    rw [hR]; linarith
  rw [abs_le] at hu
  have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil _
  refine ⟨⟨hn, ?_⟩, ?_, ?_⟩
  · have : (n : ℝ) ≤ (⌈Y⌉ : ℤ) := hY.trans (Int.le_ceil _)
    exact_mod_cast this
  · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ u := by push_cast; linarith [hu.1]
    exact_mod_cast this
  · have : (u : ℝ) ≤ (⌈R⌉ : ℤ) := by linarith [hu.2]
    exact_mod_cast this

end FueterPolya.DegreeFive

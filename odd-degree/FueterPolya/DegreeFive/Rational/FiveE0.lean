import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.DegreeFive.Signs
import FueterPolya.DegreeFive.Rational.FiveBalanced

/-!
# Multiplicity five at a boundary ray with vanishing cubic coefficient

In this case the table is a quadratic in the height, `q(u) n ^ 2 + h(u) n + k(u)`, whose
coefficients are the rows `co a 2`, `co a 1`, `co a 0` of degrees at most two, three and five.
The analysis is organised around the row discriminant `4 q k - h ^ 2`:

* if the cubic coefficient of `h` is positive, the middle term is dropped on large rows and a box
  count applies;
* if the row discriminant has positive top coefficient, completing the square gives a lower bound
  by a multiple of `u ^ 5` and by the square of the distance to the vertex of the row;
* if the row discriminant has negative top coefficient while the vertex moves to the right, the
  lattice point closest to the vertex has a negative value, which is impossible;
* if the top coefficient of the row discriminant vanishes, the cancelling case applies.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

/-! ## Rows as polynomials -/

/-- The coefficients of a row polynomial. -/
private theorem coeff_co (a : Coeffs) (j i : ℕ) :
    (co a j).coeff i = if i < 6 - j then a j i else 0 := by
  unfold co
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- A coefficient of a row polynomial inside the range that is read. -/
theorem coeff_co_of_lt (a : Coeffs) {j i : ℕ} (hi : i < 6 - j) : (co a j).coeff i = a j i := by
  rw [coeff_co]
  simp only [hi, ↓reduceIte]

/-- A degree bound for a row polynomial from the vanishing of its upper entries. -/
private theorem natDegree_co_le (a : Coeffs) (j d : ℕ) (hz : ∀ i, d < i → i < 6 - j → a j i = 0) :
    (co a j).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_co]
  split_ifs with h6
  · exact hz N hN h6
  · rfl

/-- In the present case the table is a quadratic polynomial in the height. -/
theorem pval_m5 (hm : HighMult a) (hd : a 3 1 = 0) (he : a 3 0 = 0) (n u : ℝ) :
    pval a n u = aeval u (co a 2) * n ^ 2 + aeval u (co a 1) * n + aeval u (co a 0) := by
  have h3 : co a 3 = 0 := by simp [co, Finset.sum_range_succ, hd, he, hm.h32]
  have h4 : co a 4 = 0 := by simp [co, Finset.sum_range_succ, hm.h40, hm.h41]
  have h5 : co a 5 = 0 := by simp [co, hm.h50]
  rw [pval_eq_rows]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3, h4, h5, map_zero]
  ring

/-- The discriminant of the table regarded as a quadratic in the height, with the sign chosen
so that it is positive when the quadratic has no real root. -/
def rowDisc (a : Coeffs) : ℚ[X] := C 4 * co a 2 * co a 0 - co a 1 ^ 2

theorem aeval_rowDisc (a : Coeffs) (u : ℝ) :
    aeval u (rowDisc a)
      = 4 * aeval u (co a 2) * aeval u (co a 0) - aeval u (co a 1) ^ 2 := by
  simp [rowDisc]

theorem natDegree_co_zero_le (a : Coeffs) : (co a 0).natDegree ≤ 5 :=
  natDegree_co_le a 0 5 fun i h1 h2 => by omega

theorem rowDisc_natDegree_le (a : Coeffs) (d e : ℕ) (hq : (co a 2).natDegree ≤ d)
    (hh : (co a 1).natDegree ≤ e) (hde : 2 * e ≤ 5 + d) : (rowDisc a).natDegree ≤ 5 + d := by
  unfold rowDisc
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_C (4 : ℚ)).le hq) (natDegree_co_zero_le a)
    omega
  · exact (natDegree_pow_le_of_le 2 hh).trans hde

theorem rowDisc_coeff (a : Coeffs) (d : ℕ) (hq : (co a 2).natDegree ≤ d) :
    (rowDisc a).coeff (5 + d)
      = 4 * (co a 2).coeff d * a 0 5 - (co a 1 ^ 2).coeff (5 + d) := by
  unfold rowDisc
  rw [coeff_sub, mul_assoc, coeff_C_mul, add_comm 5 d,
    coeff_mul_add_eq_of_natDegree_le hq (natDegree_co_zero_le a),
    coeff_co_of_lt a (j := 0) (i := 5) (by norm_num)]
  ring

/-- Four times the leading coefficient times a quadratic, as a square plus the discriminant. -/
theorem four_mul_quadratic (q h k n : ℝ) :
    4 * q * (q * n ^ 2 + h * n + k) = (2 * q * n + h) ^ 2 + (4 * q * k - h ^ 2) := by
  ring

/-- The value of the coefficient of `n ^ 2` at an integer row, transported to the reals. -/
theorem aeval_co_two_int (a : Coeffs) (u : ℤ) :
    aeval (u : ℝ) (co a 2) = (((co a 2).eval (u : ℚ) : ℚ) : ℝ) := by
  have h2 := aeval_ratCast_eq (co a 2) (u : ℚ)
  push_cast at h2
  exact h2

/-! ## The shape of the coefficient of `n ^ 2` -/

/-- Positivity of the coefficient of `n ^ 2` on all nonnegative integer rows constrains the signs
of its coefficients. -/
theorem Adm.co2_shape (h : Adm a 0 δ₀ true) (hm : HighMult a) (hd : a 3 1 = 0)
    (he : a 3 0 = 0) :
    0 ≤ a 2 2 ∧ (a 2 2 = 0 → 0 ≤ a 2 1) ∧ (a 2 2 = 0 → a 2 1 = 0 → 0 < a 2 0) := by
  have key : ∀ k : ℕ, 0 < a 2 0 + a 2 1 * (k : ℚ) + a 2 2 * (k : ℚ) ^ 2 := by
    intro k
    have h1 := h.co2_pos hm hd he (k : ℤ) (fun _ => by positivity)
    have h2 : (co a 2).eval ((k : ℤ) : ℚ)
        = a 2 0 + a 2 1 * (k : ℚ) + a 2 2 * (k : ℚ) ^ 2 := by
      simp [eval_co, Finset.sum_range_succ, hm.h23]
    rwa [h2] at h1
  refine ⟨?_, ?_, ?_⟩
  · by_contra hneg
    rw [not_le] at hneg
    have hp : 0 < -(a 2 2) := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((|a 2 1| + |a 2 0|) / -(a 2 2))
    rw [div_lt_iff₀ hp] at hk
    have h1 := key (k + 1)
    push_cast at h1
    set x : ℚ := (k : ℚ) + 1 with hx
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have hx1 : 1 ≤ x := by linarith
    have hH : a 2 0 ≤ |a 2 0| * x := by nlinarith [le_abs_self (a 2 0), abs_nonneg (a 2 0)]
    have hG : a 2 1 * x ≤ |a 2 1| * x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hneg' : x * (|a 2 1| + |a 2 0| + a 2 2 * x) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
    nlinarith
  · intro h22
    by_contra hneg
    rw [not_le] at hneg
    have hp : 0 < -(a 2 1) := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (|a 2 0| / -(a 2 1))
    rw [div_lt_iff₀ hp] at hk
    have h1 := key k
    rw [h22] at h1
    linarith [le_abs_self (a 2 0)]
  · intro h22 h21
    have h1 := key 0
    simpa [h22, h21] using h1

/-! ## Nonnegative middle coefficient -/

/-- If the cubic coefficient of the middle row is positive, the middle term is nonnegative on
large rows and the remaining two terms give a box. -/
theorem saving_m5_mid_pos (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0)
    (h05 : 0 < a 0 5) (hd : a 3 1 = 0) (he : a 3 0 = 0) (hI : 0 < a 1 3) :
    ∃ U : ℕ, PowerSaving (pv a) {z : ℤ × ℤ | 0 < z.1 ∧ (U : ℤ) < z.2} := by
  obtain ⟨D, hD, hqD⟩ := h.co2_ge hm hd he
  have hh : (co a 1).natDegree ≤ 3 := natDegree_co_le a 1 3 fun i h1 h2 => by
    have : i = 4 := by omega
    rw [this]; exact h14
  obtain ⟨U₁, hU₁, hhU⟩ := aeval_ge_lead (co a 1) 3 hh
    (by rw [coeff_co_of_lt a (by norm_num)]; exact hI)
  obtain ⟨U₂, hU₂, hkU⟩ := aeval_ge_lead (co a 0) 5 (natDegree_co_zero_le a)
    (by rw [coeff_co_of_lt a (by norm_num)]; exact h05)
  rw [coeff_co_of_lt a (by norm_num)] at hhU hkU
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hI' : (0 : ℝ) < a 1 3 := by exact_mod_cast hI
  have hb' : (0 : ℝ) < a 0 5 := by exact_mod_cast h05
  refine ⟨⌈U₁⌉₊ + ⌈U₂⌉₊, powerSaving_of_rows (fun _ => 0)
    (min (1 / (D : ℝ)) ((a 0 5 : ℝ) / 2)) 0
    (lt_min (by positivity) (by positivity)) 2 5 (by norm_num) (by norm_num) (by norm_num) ?_⟩
  rintro ⟨n, u⟩ ⟨hn, hu⟩
  simp only at hn hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have huR : ((⌈U₁⌉₊ : ℝ) + (⌈U₂⌉₊ : ℝ)) < (u : ℝ) := by exact_mod_cast hu
  have hu1 : U₁ ≤ (u : ℝ) := by
    linarith [Nat.le_ceil U₁, Nat.cast_nonneg (α := ℝ) ⌈U₂⌉₊]
  have hu2 : U₂ ≤ (u : ℝ) := by
    linarith [Nat.le_ceil U₂, Nat.cast_nonneg (α := ℝ) ⌈U₁⌉₊]
  have hu0 : (0 : ℝ) < u := by linarith
  have hui : 0 ≤ u := by exact_mod_cast hu0.le
  have hqlow : 1 / (D : ℝ) ≤ aeval (u : ℝ) (co a 2) := by
    rw [aeval_co_two_int]
    have h1 := (Rat.cast_le (K := ℝ)).mpr (hqD u (fun _ => hui))
    push_cast at h1
    exact h1
  have hmid := hhU u hu1
  have hlow := hkU u hu2
  have hval : pv a (n, u) = aeval (u : ℝ) (co a 2) * (n : ℝ) ^ 2 + aeval (u : ℝ) (co a 1) * n
      + aeval (u : ℝ) (co a 0) := pval_m5 hm hd he _ _
  have h3 : 0 ≤ (a 1 3 : ℝ) / 2 * (u : ℝ) ^ 3 := by positivity
  have h5 : 0 ≤ (u : ℝ) ^ 5 := by positivity
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hmn : 0 ≤ aeval (u : ℝ) (co a 1) * n := mul_nonneg (h3.trans hmid) hn0.le
  have hqn : 1 / (D : ℝ) * (n : ℝ) ^ 2 ≤ aeval (u : ℝ) (co a 2) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hqlow hn2
  have hk0 : 0 ≤ (a 0 5 : ℝ) / 2 * (u : ℝ) ^ 5 := by positivity
  have hD0 : 0 ≤ 1 / (D : ℝ) * (n : ℝ) ^ 2 := by positivity
  have m1 := mul_le_mul_of_nonneg_right (min_le_left (1 / (D : ℝ)) ((a 0 5 : ℝ) / 2)) hn2
  have m2 := mul_le_mul_of_nonneg_right (min_le_right (1 / (D : ℝ)) ((a 0 5 : ℝ) / 2)) h5
  simp only [sub_zero]
  rw [abs_of_pos hn0, abs_of_pos hu0, hval]
  constructor <;> linarith

/-! ## Positive row discriminant -/

/-- If the row discriminant has positive coefficient in the top degree allowed by the degree of
the coefficient of `n ^ 2`, completing the square bounds the table from below on large rows by a
multiple of `u ^ 5` and by a multiple of the squared distance to the vertex. -/
theorem saving_m5_disc_pos (h : Adm a 0 δ₀ true) (hm : HighMult a) (hd : a 3 1 = 0)
    (he : a 3 0 = 0) (d : ℕ) (hq : (co a 2).natDegree ≤ d)
    (hΔ : (rowDisc a).natDegree ≤ 5 + d) (hpos : 0 < (rowDisc a).coeff (5 + d)) :
    ∃ U : ℕ, PowerSaving (pv a) {z : ℤ × ℤ | (U : ℤ) < z.2} := by
  obtain ⟨D, hD, hqD⟩ := h.co2_ge hm hd he
  obtain ⟨C, hC, hqC⟩ := abs_aeval_le (co a 2) d hq
  obtain ⟨U₁, hU₁, hΔU⟩ := aeval_ge_lead (rowDisc a) (5 + d) hΔ hpos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set e : ℝ := ((rowDisc a).coeff (5 + d) : ℝ) with hedef
  have he0 : 0 < e := by rw [hedef]; exact_mod_cast hpos
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨⌈U₁⌉₊, powerSaving_of_rows_swap
    (fun u => -(aeval (u : ℝ) (co a 1)) / (2 * aeval (u : ℝ) (co a 2)))
    (min (e / (8 * (C + 1))) (1 / (D : ℝ))) 0 (lt_min (by positivity) (by positivity)) 5 2
    (by norm_num) (by norm_num) (by norm_num) ?_⟩
  rintro ⟨n, u⟩ hz
  have hzu : (⌈U₁⌉₊ : ℤ) < u := hz
  have huU : U₁ < (u : ℝ) := (Nat.le_ceil U₁).trans_lt (by exact_mod_cast hzu)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have hui : 0 ≤ u := by exact_mod_cast hu0.le
  have hΔu := hΔU u huU.le
  rw [aeval_rowDisc] at hΔu
  have hval : pv a (n, u) = aeval (u : ℝ) (co a 2) * (n : ℝ) ^ 2 + aeval (u : ℝ) (co a 1) * n
      + aeval (u : ℝ) (co a 0) := pval_m5 hm hd he _ _
  have hqlow : 1 / (D : ℝ) ≤ aeval (u : ℝ) (co a 2) := by
    rw [aeval_co_two_int]
    have h1 := (Rat.cast_le (K := ℝ)).mpr (hqD u (fun _ => hui))
    push_cast at h1
    exact h1
  have hqup : aeval (u : ℝ) (co a 2) ≤ C * (u : ℝ) ^ d := by
    have := hqC u (by rw [abs_of_pos hu0]; exact hu1)
    rw [abs_of_pos hu0] at this
    exact (le_abs_self _).trans this
  set q : ℝ := aeval (u : ℝ) (co a 2) with hqdef
  set l : ℝ := aeval (u : ℝ) (co a 1) with hldef
  set k : ℝ := aeval (u : ℝ) (co a 0) with hkdef
  set P : ℝ := pv a (n, u) with hPdef
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hqlow
  have hid : 4 * q * P = (2 * q * n + l) ^ 2 + (4 * q * k - l ^ 2) := by
    rw [hval]; ring
  have hud : 0 < (u : ℝ) ^ d := by positivity
  have hΔ0 : 0 ≤ e / 2 * (u : ℝ) ^ (5 + d) := by positivity
  have hsq : 0 ≤ (2 * q * n + l) ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ P := by
    by_contra hc
    rw [not_le] at hc
    have : 4 * q * P < 0 := mul_neg_of_pos_of_neg (by positivity) hc
    linarith
  have hb1 : e / (8 * (C + 1)) * (u : ℝ) ^ 5 ≤ P := by
    have h1 : e / 2 * (u : ℝ) ^ (5 + d) ≤ 4 * q * P := by linarith
    have hq' : q ≤ (C + 1) * (u : ℝ) ^ d := by nlinarith
    have h2 : q * P ≤ (C + 1) * (u : ℝ) ^ d * P := mul_le_mul_of_nonneg_right hq' hP0
    have h3 : (u : ℝ) ^ d * (e / 2 * (u : ℝ) ^ 5) ≤ (u : ℝ) ^ d * (4 * (C + 1) * P) := by
      rw [pow_add] at h1
      linarith
    have h4 := le_of_mul_le_mul_left h3 hud
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hb2 : 1 / (D : ℝ) * ((n : ℝ) - -l / (2 * q)) ^ 2 ≤ P := by
    have e1 : q * ((n : ℝ) - -l / (2 * q)) ^ 2 = (2 * q * n + l) ^ 2 / (4 * q) := by
      field_simp
      ring
    have h1 : q * ((n : ℝ) - -l / (2 * q)) ^ 2 ≤ P := by
      rw [e1, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_right hqlow (sq_nonneg _)).trans h1
  have h5 : 0 ≤ (u : ℝ) ^ 5 := by positivity
  have m1 := mul_le_mul_of_nonneg_right (min_le_left (e / (8 * (C + 1))) (1 / (D : ℝ))) h5
  have m2 := mul_le_mul_of_nonneg_right (min_le_right (e / (8 * (C + 1))) (1 / (D : ℝ)))
    (sq_nonneg ((n : ℝ) - -l / (2 * q)))
  simp only [sub_zero]
  rw [abs_of_pos hu0, sq_abs]
  exact ⟨m1.trans hb1, m2.trans hb2⟩

/-! ## Negative row discriminant -/

/-- A row discriminant with negative sextic coefficient is incompatible with a coefficient of
`n ^ 2` of degree at most one and a negative cubic coefficient in the middle row: the lattice
point nearest to the vertex of a large row lies in the cone and has a negative value. -/
theorem Adm.m5_disc_neg_false (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0)
    (hd : a 3 1 = 0) (he : a 3 0 = 0) (hq : (co a 2).natDegree ≤ 1) (hI : a 1 3 < 0)
    (hΔ : (rowDisc a).natDegree ≤ 6) (hneg : (rowDisc a).coeff 6 < 0) : False := by
  have hh : (co a 1).natDegree ≤ 3 := natDegree_co_le a 1 3 fun i h1 h2 => by
    have : i = 4 := by omega
    rw [this]; exact h14
  obtain ⟨C, hC, hqC⟩ := abs_aeval_le (co a 2) 1 hq
  obtain ⟨U₁, hU₁, hΔU⟩ := aeval_ge_lead (-rowDisc a) 6 (by rwa [natDegree_neg])
    (by rw [coeff_neg]; linarith)
  obtain ⟨U₂, hU₂, hhU⟩ := aeval_ge_lead (-co a 1) 3 (by rwa [natDegree_neg])
    (by rw [coeff_neg, coeff_co_of_lt a (by norm_num)]; linarith)
  simp only [map_neg, coeff_neg, Rat.cast_neg, coeff_co_of_lt a (show 3 < 6 - 1 by norm_num)]
    at hΔU hhU
  set e : ℝ := -((rowDisc a).coeff 6 : ℝ) with hedef
  set J : ℝ := -(a 1 3 : ℝ) with hJdef
  have he0 : 0 < e := by
    have : ((rowDisc a).coeff 6 : ℝ) < 0 := by exact_mod_cast hneg
    rw [hedef]; linarith
  have hJ0 : 0 < J := by
    have : (a 1 3 : ℝ) < 0 := by exact_mod_cast hI
    rw [hJdef]; linarith
  have hδ := h.pos
  set M : ℝ := 1 / δ₀ + 1 with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 < 1 / δ₀ := by positivity
    linarith
  have hT1 : 0 ≤ 2 * C ^ 2 / e := by positivity
  have hT2 : 0 ≤ 4 * C * (M + 1) / J := by
    have : 0 ≤ M + 1 := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (U₁ + U₂ + 2 * C ^ 2 / e + 4 * C * (M + 1) / J + 1)
  set uZ : ℤ := (N : ℤ) with huZ
  have hcast : ((uZ : ℤ) : ℝ) = (N : ℝ) := by rw [huZ]; simp
  rw [← hcast] at hN
  set u : ℝ := (uZ : ℝ) with hudef
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have huU1 : U₁ ≤ u := by linarith
  have huU2 : U₂ ≤ u := by linarith
  have ht1 : 2 * C ^ 2 < e * u := by
    have h1 : 2 * C ^ 2 / e < u := by linarith
    rw [div_lt_iff₀ he0] at h1
    linarith
  have ht2 : 4 * C * (M + 1) ≤ J * u := by
    have h1 : 4 * C * (M + 1) / J ≤ u := by linarith
    rw [div_le_iff₀ hJ0] at h1
    linarith
  have hui : 0 ≤ uZ := by rw [huZ]; positivity
  have hΔu := hΔU u huU1
  rw [aeval_rowDisc] at hΔu
  have hmid := hhU u huU2
  have hqpos : 0 < aeval u (co a 2) := by
    rw [hudef, aeval_co_two_int]
    exact_mod_cast h.co2_pos hm hd he uZ (fun _ => hui)
  have hqup : aeval u (co a 2) ≤ C * u := by
    have := hqC u (by rw [abs_of_pos hu0]; exact hu1)
    rw [abs_of_pos hu0, pow_one] at this
    exact (le_abs_self _).trans this
  set q : ℝ := aeval u (co a 2) with hqdef
  set l : ℝ := aeval u (co a 1) with hldef
  set k : ℝ := aeval u (co a 0) with hkdef
  set v : ℝ := -l / (2 * q) with hvdef
  have h2q : 0 < 2 * q := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hvlow : M * u + 1 / 2 ≤ v := by
    rw [hvdef, le_div_iff₀ h2q]
    have h1 : M * u + 1 / 2 ≤ (M + 1) * u := by linarith
    have h2 : (M * u + 1 / 2) * (2 * q) ≤ (M + 1) * u * (2 * (C * u)) :=
      mul_le_mul h1 (by linarith) h2q.le (mul_nonneg (by linarith) hu0.le)
    have h3 : 4 * C * (M + 1) * u ^ 2 ≤ J * u * u ^ 2 := mul_le_mul_of_nonneg_right ht2 hu2
    have h4 : J * u * u ^ 2 = J * u ^ 3 := by ring
    have h5 : (M + 1) * u * (2 * (C * u)) = (4 * C * (M + 1) * u ^ 2) / 2 := by ring
    linarith
  have hround := abs_le.mp (abs_sub_round v)
  set n : ℤ := round v with hndef
  have hnv : v - 1 / 2 ≤ (n : ℝ) := by linarith [hround.2]
  have hMu : M * u ≤ (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hMu
  have hmem : (n, uZ) ∈ cone 0 δ₀ true := by
    refine ⟨by exact_mod_cast hnpos, ?_, fun _ => hui⟩
    show |(uZ : ℝ) - 0 * (n : ℝ)| ≤ δ₀ * (n : ℝ)
    rw [zero_mul, sub_zero, abs_of_pos hu0]
    have h1 : δ₀ * (M * u) ≤ δ₀ * n := mul_le_mul_of_nonneg_left hMu hδ.le
    have h2 : δ₀ * (M * u) = u + δ₀ * u := by
      rw [hMdef]; field_simp
    have h3 : 0 ≤ δ₀ * u := by positivity
    linarith
  have hP0 := h.nonneg _ hmem
  have hval : pv a (n, uZ) = q * (n : ℝ) ^ 2 + l * n + k := pval_m5 hm hd he _ _
  set P : ℝ := pv a (n, uZ) with hPdef
  have hid : 4 * q * P = (2 * q * n + l) ^ 2 + (4 * q * k - l ^ 2) := by
    rw [hval]; ring
  have hvq : 2 * q * v = -l := by
    rw [hvdef]; field_simp
  have hdist : ((n : ℝ) - v) ^ 2 ≤ 1 / 4 := by
    have h1 : -(1 / 2) ≤ (n : ℝ) - v := by linarith [hround.2]
    have h2 : (n : ℝ) - v ≤ 1 / 2 := by linarith [hround.1]
    calc ((n : ℝ) - v) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h1 h2
      _ = 1 / 4 := by norm_num
  have hsq : (2 * q * n + l) ^ 2 ≤ q ^ 2 := by
    have h1 : 2 * q * n + l = 2 * q * ((n : ℝ) - v) := by linarith
    have h2 : (2 * q * ((n : ℝ) - v)) ^ 2 = 4 * q ^ 2 * ((n : ℝ) - v) ^ 2 := by ring
    rw [h1, h2]
    have h3 := mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 4 * q ^ 2)
    linarith
  have hq2 : q ^ 2 ≤ C ^ 2 * u ^ 2 := by
    have := mul_le_mul hqup hqup hqpos.le (by positivity)
    linarith
  have hpow : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hfin : C ^ 2 * u ^ 2 < e / 2 * u ^ 6 := by
    have h1 : 2 * C ^ 2 * u ^ 2 < e * u * u ^ 2 := mul_lt_mul_of_pos_right ht1 (by positivity)
    have h2 : e * u ^ 3 ≤ e * u ^ 6 := mul_le_mul_of_nonneg_left hpow he0.le
    linarith
  have hpos : 0 ≤ 4 * q * P := by positivity
  linarith

/-! ## The case tree -/

/-- Large rows together with the finitely many small rows cover the cone. -/
theorem Adm.powerSaving_of_large_rows (h : Adm a 0 δ₀ true) (U : ℕ)
    (hS : PowerSaving (pv a) {z : ℤ × ℤ | 0 < z.1 ∧ (U : ℤ) < z.2}) :
    PowerSaving (pv a) (cone 0 δ₀ true) := by
  refine ((h.powerSaving_rows U).union hS).mono ?_
  intro z hz
  by_cases hzu : (U : ℤ) < z.2
  · exact Or.inr ⟨hz.1, hzu⟩
  · refine Or.inl ⟨hz, ?_⟩
    have h0 : 0 ≤ z.2 := hz.2.2 rfl
    rw [abs_of_nonneg h0]
    exact not_lt.mp hzu

/-- **Multiplicity five at a boundary ray with vanishing cubic coefficient.**  The values on a
cone around the ray have a power saving. -/
theorem saving_m5_e0 (h : Adm a 0 δ₀ true) (hm : HighMult a) (h14 : a 1 4 = 0) (h05 : 0 < a 0 5)
    (hd : a 3 1 = 0) (he : a 3 0 = 0) : ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := by
  obtain ⟨h22, h21, h20⟩ := h.co2_shape hm hd he
  have hh3 : (co a 1).natDegree ≤ 3 := natDegree_co_le a 1 3 fun i h1 h2 => by
    have : i = 4 := by omega
    rw [this]; exact h14
  have hsq7 : (co a 1 ^ 2).coeff 7 = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_pow_le_of_le 2 hh3) (by norm_num))
  have hsq6 : (co a 1 ^ 2).coeff 6 = a 1 3 ^ 2 := by
    have := coeff_pow_of_natDegree_le (n := 3) (m := 2) hh3
    rw [coeff_co_of_lt a (by norm_num)] at this
    exact this
  -- the two outcomes that produce a count
  have fromMid : 0 < a 1 3 → ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) := fun hI => by
    obtain ⟨U, hU⟩ := saving_m5_mid_pos h hm h14 h05 hd he hI
    exact ⟨δ₀, h.pos, h.powerSaving_of_large_rows U hU⟩
  have fromDisc : ∀ d : ℕ, (co a 2).natDegree ≤ d → (rowDisc a).natDegree ≤ 5 + d →
      0 < (rowDisc a).coeff (5 + d) → ∃ δ > 0, PowerSaving (pv a) (cone 0 δ true) :=
    fun d hq hΔ hpos => by
      obtain ⟨U, hU⟩ := saving_m5_disc_pos h hm hd he d hq hΔ hpos
      exact ⟨δ₀, h.pos, h.powerSaving_of_large_rows U (hU.mono fun z hz => hz.2)⟩
  rcases h22.lt_or_eq with hq2 | hq2
  · -- quadratic coefficient of `n ^ 2`
    have hq : (co a 2).natDegree ≤ 2 := natDegree_co_le a 2 2 fun i h1 h2 => by
      have : i = 3 := by omega
      rw [this]; exact hm.h23
    refine fromDisc 2 hq (rowDisc_natDegree_le a 2 3 hq hh3 (by norm_num)) ?_
    rw [rowDisc_coeff a 2 hq, coeff_co_of_lt a (by norm_num), hsq7]
    have : 0 < a 2 2 * a 0 5 := mul_pos hq2 h05
    linarith
  · have hq2' : a 2 2 = 0 := hq2.symm
    have hq : (co a 2).natDegree ≤ 1 := natDegree_co_le a 2 1 fun i h1 h2 => by
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hq2'
      · exact hm.h23
    have hΔ6 : (rowDisc a).natDegree ≤ 5 + 1 := rowDisc_natDegree_le a 1 3 hq hh3 (by norm_num)
    have hc6 : (rowDisc a).coeff (5 + 1) = 4 * a 2 1 * a 0 5 - a 1 3 ^ 2 := by
      rw [rowDisc_coeff a 1 hq, coeff_co_of_lt a (by norm_num), hsq6]
    rcases lt_trichotomy (a 1 3) 0 with hI | hI | hI
    · -- the vertex moves to the right
      rcases lt_trichotomy (4 * a 2 1 * a 0 5 - a 1 3 ^ 2) 0 with hs | hs | hs
      · exact (h.m5_disc_neg_false hm h14 hd he hq hI hΔ6 (by rw [hc6]; exact hs)).elim
      · have hG : 0 < a 2 1 := by
          rcases (h21 hq2').lt_or_eq with hG | hG
          · exact hG
          · rw [← hG] at hs
            nlinarith
        exact saving_m5_balanced h hm h14 h05 hd he hq2' hG hI (by linarith)
      · exact fromDisc 1 hq hΔ6 (by rw [hc6]; exact hs)
    · -- the middle row is at most quadratic
      rcases (h21 hq2').lt_or_eq with hG | hG
      · refine fromDisc 1 hq hΔ6 ?_
        rw [hc6, hI]
        have : 0 < a 2 1 * a 0 5 := mul_pos hG h05
        linarith
      · have hG' : a 2 1 = 0 := hG.symm
        have hq0 : (co a 2).natDegree ≤ 0 := natDegree_co_le a 2 0 fun i h1 h2 => by
          have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact hG'
          · exact hq2'
          · exact hm.h23
        have hh2 : (co a 1).natDegree ≤ 2 := natDegree_co_le a 1 2 fun i h1 h2 => by
          have : i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl
          · exact hI
          · exact h14
        have hsq5 : (co a 1 ^ 2).coeff 5 = 0 :=
          coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_pow_le_of_le 2 hh2) (by norm_num))
        refine fromDisc 0 hq0 (rowDisc_natDegree_le a 0 2 hq0 hh2 (by norm_num)) ?_
        rw [rowDisc_coeff a 0 hq0, coeff_co_of_lt a (by norm_num), hsq5]
        have : 0 < a 2 0 * a 0 5 := mul_pos (h20 hq2' hG') h05
        linarith
    · exact fromMid hI

end FueterPolya.DegreeFive

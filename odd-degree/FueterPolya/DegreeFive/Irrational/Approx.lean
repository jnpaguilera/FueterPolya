import FueterPolya.DegreeFive.Counting

/-!
# Lattice points in a thin strip of irrational quadratic slope

A real quadratic irrational `α` is badly approximable: `|p - α m| ≥ c / |m|` for all integers
`p` and `m ≠ 0`.  This file proves that fact (`bad_approx`) and uses it for a counting principle
(`powerSaving_of_strip`): lattice points `(y, x)` in a cone around the line `x = α y`, on which a
function `F` dominates `c y` and `c y k ^ 2` while the point lies within `C (|k| + 1) / y` of a
translate of that line, are sparse enough for a power saving.

The count has two parts.  Points of small height fill a box.  At large height the strip is so
narrow that two of its points at distinct heights differ by a very good rational approximation
of `α`, which forces the heights to be far apart.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Finset

/-- An irrational root of an integer quadratic is badly approximable. -/
theorem bad_approx (qa qb qc : ℤ) (hqa : 0 < qa) (α : ℝ)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α) :
    ∃ c > 0, ∀ p m : ℤ, m ≠ 0 → c / |(m : ℝ)| ≤ |(p : ℝ) - α * m| := by
  have hqaR : (1 : ℝ) ≤ qa := by exact_mod_cast hqa
  have hqa0 : (qa : ℝ) ≠ 0 := by linarith
  set D : ℝ := |(qb : ℝ) + 2 * qa * α| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hqD : 0 < (qa : ℝ) + D := by linarith
  refine ⟨1 / (qa + D), by positivity, fun p m hm => ?_⟩
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hI : ((qa * p ^ 2 + qb * p * m + qc * m ^ 2 : ℤ) : ℝ)
      = ((p : ℝ) - α * m) * (qa * p + (qb + qa * α) * m) := by
    push_cast
    linear_combination (m : ℝ) ^ 2 * hroot
  have hne : qa * p ^ 2 + qb * p * m + qc * m ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hI
    rcases mul_eq_zero.1 hI.symm with h1 | h1
    · refine hirr ⟨(p : ℚ) / m, ?_⟩
      push_cast
      rw [div_eq_iff hmR]
      linarith
    · refine hirr ⟨(-(qa * p) - qb * m : ℚ) / (qa * m), ?_⟩
      push_cast
      rw [div_eq_iff (mul_ne_zero hqa0 hmR)]
      linarith
  have hI1 : (1 : ℝ) ≤ |((qa * p ^ 2 + qb * p * m + qc * m ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [hI, abs_mul] at hI1
  set e : ℝ := |(p : ℝ) - α * m| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have hsecond : |(qa : ℝ) * p + (qb + qa * α) * m| ≤ qa * e + D * |(m : ℝ)| := by
    have : (qa : ℝ) * p + (qb + qa * α) * m
        = qa * ((p : ℝ) - α * m) + (qb + 2 * qa * α) * m := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < qa)]
  rw [div_div, div_le_iff₀ (by positivity)]
  by_contra hlt
  rw [not_le] at hlt
  have hbig : (1 : ℝ) ≤ (qa + D) * |(m : ℝ)| := by nlinarith
  have he1 : e ≤ 1 := by nlinarith
  have h2 : e * (qa * e + D * |(m : ℝ)|) ≤ e * ((qa + D) * |(m : ℝ)|) := by
    apply mul_le_mul_of_nonneg_left _ he0
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsecond he0
  linarith

/-- The cardinality of an integer interval, as a real number. -/
private theorem cast_card_Icc (a b : ℤ) (h : a ≤ b + 1) :
    ((Finset.Icc a b).card : ℝ) = b + 1 - a := by
  have := Int.toNat_of_nonneg (sub_nonneg.2 h)
  rw [Int.card_Icc, ← Int.cast_natCast, this]
  push_cast
  ring

/-- Counting in an irrational strip.  On `S` the height `z.1` is positive, the point lies in a
cone around the line of slope `α`, and `F` dominates both `c z.1` and `c z.1 k ^ 2` for some `k`
controlling the distance `C (|k| + 1) / z.1` to the line translated by `θ`.  If `α` is an
irrational root of an integer quadratic, `F` has a power saving on `S`. -/
theorem powerSaving_of_strip {F : ℤ × ℤ → ℝ} {S : Set (ℤ × ℤ)} (α θ : ℝ) (qa qb qc : ℤ)
    (hqa : 0 < qa) (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α)
    (c K C δ : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ z ∈ S, 0 < z.1 ∧ |(z.2 : ℝ) - α * z.1| ≤ δ * z.1 ∧ c * z.1 - K ≤ F z ∧
      ∃ k : ℝ, c * z.1 * k ^ 2 - K ≤ F z ∧ |(z.2 : ℝ) - α * z.1 - θ| ≤ C * (|k| + 1) / z.1) :
    PowerSaving F S := by
  classical
  obtain ⟨c₀, hc₀, hbad⟩ := bad_approx qa qb qc hqa α hroot hirr
  set M : ℝ := (1 + |K|) / c with hMdef
  have hM : 0 < M := by positivity
  set W : ℝ := C * (√M + 1) with hWdef
  have hW : 0 ≤ W := by positivity
  refine ⟨3 * (2 * δ + 3) + (2 * M * (W + 1) / c₀ + 1) * (2 * W + 4), 1 / 10, by norm_num,
    fun N A hA => ?_⟩
  set L : ℝ := (N : ℝ) + 1 with hLdef
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hP : L ^ ((1 : ℝ) - 1 / 10) = L * L ^ (-(1 / 10 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one]
  rw [hP]
  have haa : L ^ ((2 : ℝ) / 5) * L ^ ((2 : ℝ) / 5) ≤ L * L ^ (-(1 / 10 : ℝ)) := by
    rw [← hP, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hLe : 1 ≤ L * L ^ (-(1 / 10 : ℝ)) := by
    rw [← hP]
    exact Real.one_le_rpow hL (by norm_num)
  have hba : L ^ ((3 : ℝ) / 10) = L ^ (-(1 / 10 : ℝ)) * L ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have habb : L ^ ((2 : ℝ) / 5) * (L ^ ((3 : ℝ) / 10) * L ^ ((3 : ℝ) / 10)) = L := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have ha1 : (1 : ℝ) ≤ L ^ ((2 : ℝ) / 5) := Real.one_le_rpow hL (by norm_num)
  have hb1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 10) := Real.one_le_rpow hL (by norm_num)
  have he0 : (0 : ℝ) < L ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have he1 : L ^ (-(1 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  generalize L ^ ((2 : ℝ) / 5) = a at *
  generalize L ^ ((3 : ℝ) / 10) = b at *
  generalize L ^ (-(1 / 10 : ℝ)) = e at *
  have ha0 : 0 < a := by linarith
  -- points of large height lie in a narrow strip
  have key : ∀ z ∈ A, a < (z.1 : ℝ) →
      (0 : ℝ) < z.1 ∧ (z.1 : ℝ) ≤ M * L ∧ |(z.2 : ℝ) - α * z.1 - θ| ≤ W * e := by
    intro z hz hlt
    obtain ⟨hzS, hzN⟩ := hA z hz
    obtain ⟨-, -, g1, k, g2, g3⟩ := h z hzS
    have hy : (0 : ℝ) < z.1 := ha0.trans hlt
    have e3 : (N : ℝ) + K ≤ (1 + |K|) * L := by
      rw [hLdef]
      nlinarith [le_abs_self K, abs_nonneg K]
    have hyML : (z.1 : ℝ) ≤ M * L := by
      rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hk2 : a * k ^ 2 ≤ M * L := by
      have h1 : (z.1 : ℝ) * k ^ 2 ≤ M * L := by
        rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hc]
        have : (z.1 : ℝ) * k ^ 2 * c = c * z.1 * k ^ 2 := by ring
        linarith
      exact (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg k)).trans h1
    have hk : |k| ≤ √M * b := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hM.le]
      refine le_of_mul_le_mul_left ?_ ha0
      calc a * k ^ 2 ≤ M * L := hk2
        _ = a * (M * b ^ 2) := by
          conv_lhs => rw [← habb]
          ring
    refine ⟨hy, hyML, g3.trans ?_⟩
    rw [div_le_iff₀ hy]
    calc C * (|k| + 1) ≤ C * (√M * b + b) := by gcongr
      _ = W * e * a := by
        rw [hWdef, hba]
        ring
      _ ≤ W * e * z.1 := mul_le_mul_of_nonneg_left hlt.le (by positivity)
  -- small height
  have hbox₁ := card_le_of_box (A.filter (fun z => (z.1 : ℝ) ≤ a)) (fun n => α * n) a (δ * a)
    ha0.le (by positivity) (fun z hz => by
      rw [Finset.mem_filter] at hz
      obtain ⟨hy, g, -⟩ := h z (hA z hz.1).1
      have hy' : (0 : ℝ) < z.1 := by exact_mod_cast hy
      refine ⟨by rw [abs_of_pos hy']; exact hz.2, g.trans ?_⟩
      exact mul_le_mul_of_nonneg_left hz.2 hδ.le)
  have hb₁ : (2 * a + 1) * (2 * (δ * a) + 3) ≤ 3 * (2 * δ + 3) * (L * e) := by
    have s1 : 2 * a + 1 ≤ 3 * a := by linarith
    have s2 : 2 * (δ * a) + 3 ≤ (2 * δ + 3) * a := by linarith
    calc (2 * a + 1) * (2 * (δ * a) + 3) ≤ (3 * a) * ((2 * δ + 3) * a) := by gcongr
      _ = 3 * (2 * δ + 3) * (a * a) := by ring
      _ ≤ 3 * (2 * δ + 3) * (L * e) := by gcongr
  -- large height
  set g : ℝ := c₀ / (2 * (W + 1) * e) with hgdef
  have hg : 0 < g := by positivity
  have hge : g * (2 * (W + 1) * e) = c₀ := by
    rw [hgdef]
    field_simp
  set B : Finset (ℤ × ℤ) := A.filter (fun z => ¬ (z.1 : ℝ) ≤ a) with hBdef
  have hB : ∀ z ∈ B, (0 : ℝ) < z.1 ∧ (z.1 : ℝ) ≤ M * L ∧
      |(z.2 : ℝ) - α * z.1 - θ| ≤ W * e := by
    intro z hz
    rw [hBdef, Finset.mem_filter] at hz
    exact key z hz.1 (not_le.1 hz.2)
  set φ : ℤ × ℤ → ℤ × ℤ := fun z => (⌊(z.1 : ℝ) / g⌋, z.2 - ⌊α * z.1 + θ⌋) with hφ
  have hmaps : ∀ z ∈ B, φ z ∈
      Finset.Icc (0 : ℤ) ⌊M * L / g⌋ ×ˢ Finset.Icc (-⌈W⌉) (⌈W⌉ + 1) := by
    intro z hz
    obtain ⟨hy, hyML, hw⟩ := hB z hz
    have hwW : W * e ≤ W := by nlinarith
    rw [abs_le] at hw
    have f1 := Int.floor_le (α * z.1 + θ)
    have f2 := Int.lt_floor_add_one (α * z.1 + θ)
    have c1 := Int.le_ceil W
    simp only [hφ, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨Int.floor_nonneg.2 (by positivity),
      Int.floor_mono (div_le_div_of_nonneg_right hyML hg.le)⟩, ?_, ?_⟩
    · have : ((-⌈W⌉ : ℤ) : ℝ) ≤ ((z.2 - ⌊α * z.1 + θ⌋ : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have : ((z.2 - ⌊α * z.1 + θ⌋ : ℤ) : ℝ) ≤ ((⌈W⌉ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  have hinj : Set.InjOn φ B := by
    intro z hz z' hz' hzz
    obtain ⟨-, -, hw⟩ := hB z hz
    obtain ⟨-, -, hw'⟩ := hB z' hz'
    simp only [hφ, Prod.mk.injEq] at hzz
    obtain ⟨h1, h2⟩ := hzz
    have hyy : z.1 = z'.1 := by
      by_contra hne
      have hm : z.1 - z'.1 ≠ 0 := sub_ne_zero.2 hne
      have hmR : (0 : ℝ) < |((z.1 - z'.1 : ℤ) : ℝ)| := by
        rw [abs_pos]
        exact_mod_cast hm
      have hap := hbad (z.2 - z'.2) (z.1 - z'.1) hm
      have hfl := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have hmg : |((z.1 - z'.1 : ℤ) : ℝ)| < g := by
        have : (z.1 : ℝ) / g - z'.1 / g = ((z.1 - z'.1 : ℤ) : ℝ) / g := by
          push_cast
          ring
        rw [this, abs_div, abs_of_pos hg, div_lt_one hg] at hfl
        exact hfl
      have hsmall : |((z.2 - z'.2 : ℤ) : ℝ) - α * ((z.1 - z'.1 : ℤ) : ℝ)| ≤ 2 * (W * e) := by
        rw [abs_le] at hw hw' ⊢
        push_cast
        constructor <;> linarith
      rw [div_le_iff₀ hmR] at hap
      have h3 := mul_lt_mul_of_pos_right hmg (by positivity : 0 < 2 * (W + 1) * e)
      have h4 := hap.trans (mul_le_mul_of_nonneg_right hsmall hmR.le)
      have h5 : 0 ≤ e * |((z.1 - z'.1 : ℤ) : ℝ)| := by positivity
      nlinarith
    rw [hyy] at h2
    exact Prod.ext hyy (by linarith)
  have hcardB : (B.card : ℝ) ≤ (2 * M * (W + 1) / c₀ + 1) * (2 * W + 4) * (L * e) := by
    have h1 : (B.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊M * L / g⌋ ×ˢ
        Finset.Icc (-⌈W⌉) (⌈W⌉ + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn φ hmaps hinj
    have hfl0 : (0 : ℤ) ≤ ⌊M * L / g⌋ := Int.floor_nonneg.2 (by positivity)
    have hce0 : (0 : ℤ) ≤ ⌈W⌉ := Int.ceil_nonneg hW
    rw [Finset.card_product, Nat.cast_mul, cast_card_Icc _ _ (by omega),
      cast_card_Icc _ _ (by omega)] at h1
    have hML : M * L / g = 2 * M * (W + 1) / c₀ * (L * e) := by
      rw [hgdef]
      field_simp
    have f1 : ((⌊M * L / g⌋ : ℤ) : ℝ) ≤ 2 * M * (W + 1) / c₀ * (L * e) := by
      rw [← hML]
      exact Int.floor_le _
    have f2 := Int.ceil_lt_add_one W
    have hce : (0 : ℝ) ≤ ⌈W⌉ := by exact_mod_cast hce0
    have hcoef : 0 ≤ 2 * M * (W + 1) / c₀ := by positivity
    calc (B.card : ℝ)
        ≤ ((⌊M * L / g⌋ : ℤ) + 1 - (0 : ℤ)) * (((⌈W⌉ + 1 : ℤ) : ℝ) + 1 - (-⌈W⌉ : ℤ)) := h1
      _ ≤ (2 * M * (W + 1) / c₀ * (L * e) + 1 * (L * e)) * (2 * W + 4) := by
        push_cast
        apply mul_le_mul _ _ (by linarith) (by positivity)
        · linarith
        · linarith
      _ = (2 * M * (W + 1) / c₀ + 1) * (2 * W + 4) * (L * e) := by ring
  have hcard : (A.card : ℝ) = ((A.filter (fun z => (z.1 : ℝ) ≤ a)).card : ℝ) + (B.card : ℝ) := by
    rw [hBdef, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  rw [hcard, add_mul]
  exact add_le_add (hbox₁.trans hb₁) hcardB

end FueterPolya.DegreeFive

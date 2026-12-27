import FueterPolya.Odd.Top.Local

/-!
# Local power savings at a zero ray

A sector around a ray of a unimodular linear chart on which the top face polynomial vanishes has
a power-saving count: for the ray `v = 0` through the tree statement applied to the half-states
on the two sides of the ray, and for a ray of irrational slope through the gap-face statement.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {P : Poly2}

section Linear

variable (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1)

/-- One side of the ray `v = 0`: either the side maps into the quadrant and carries a half-state,
or it contains no lattice point off the ray. -/
theorem exists_halfRegion_of_root (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree)
    (hT : TreeStatement P) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hroot : (facePoly 1 1 (Chart.linear a b c d h P)).IsRoot 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ (w1 : ℝ) (Reg : Set (ℕ × ℕ)), PowerSaving P Reg ∧
      ∀ z : ℕ × ℕ, w1 ≤ (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) →
        0 ≤ (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) →
        (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ)
          ≤ ρ * (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) →
        z ∈ Reg ∨ ((((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) = 0 ∧
          ¬ ((0 ≤ a ∨ 0 < b) ∧ (0 ≤ c ∨ 0 < d))) := by
  by_cases hA : (0 ≤ a ∨ 0 < b) ∧ (0 ≤ c ∨ 0 < d)
  · have hP : P ≠ 0 := by
      rintro rfl
      simp at h3
    have hF : Chart.linear a b c d h P ≠ 0 := fun h0 => hP (by simpa using h0)
    have hR : facePoly 1 1 (Chart.linear a b c d h P) ≠ 0 := facePoly_ne_zero one_pos hF
    have hr1 : 1 ≤ (facePoly 1 1 (Chart.linear a b c d h P)).rootMultiplicity 0 :=
      (Polynomial.rootMultiplicity_pos hR).2 hroot
    have hrd : (facePoly 1 1 (Chart.linear a b c d h P)).rootMultiplicity 0 ≤ P.totalDegree := by
      have h1 := rootMultiplicity_le_natDegree hR 0
      have h2 := facePoly_natDegree_le (Chart.linear a b c d h P)
      rw [Chart.linear_wdeg] at h2
      omega
    have hκ : (0 : ℝ) < |(a : ℝ)| + |(c : ℝ)| + 1 := by positivity
    let S : HalfState P :=
      { e := Chart.linear a b c d h
        q := 1
        one_le_q := le_rfl
        κ₀ := 1 / (|(a : ℝ)| + |(c : ℝ)| + 1)
        κ₀_pos := by positivity
        w1 := 0
        maps := by
          intro v w hw hv hvw
          rw [Chart.linear_evalR_X0, Chart.linear_evalR_X1]
          rw [pow_one, one_div, inv_mul_eq_div, le_div_iff₀ hκ] at hvw
          have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
          have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
          have ha1 : -|(a : ℝ)| * v ≤ a * v :=
            mul_le_mul_of_nonneg_right (neg_abs_le _) hv
          have hc1 : -|(c : ℝ)| * v ≤ c * v :=
            mul_le_mul_of_nonneg_right (neg_abs_le _) hv
          have ha2 : 0 ≤ |(a : ℝ)| * v := by positivity
          have hc2 : 0 ≤ |(c : ℝ)| * v := by positivity
          constructor
          · rcases hA.1 with ha | hb1
            · have : (0 : ℝ) ≤ a := by exact_mod_cast ha
              positivity
            · have hb2 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
              have : 1 * w ≤ b * w := mul_le_mul_of_nonneg_right hb2 hw
              linarith
          · rcases hA.2 with hc | hd1
            · have : (0 : ℝ) ≤ c := by exact_mod_cast hc
              positivity
            · have hd2 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have : 1 * w ≤ d * w := mul_le_mul_of_nonneg_right hd2 hw
              linarith
        r := (facePoly 1 1 (Chart.linear a b c d h P)).rootMultiplicity 0
        s := P.totalDegree - (facePoly 1 1 (Chart.linear a b c d h P)).rootMultiplicity 0
        one_le_r := hr1
        mult := rfl
        wdeg_eq := by rw [Chart.linear_wdeg]; omega
        gap := by
          by_cases hrD : (facePoly 1 1 (Chart.linear a b c d h P)).rootMultiplicity 0
              = P.totalDegree
          · right; rw [hrD]; exact hodd
          · left; omega
        big := by intro h2; omega
        three_le := by omega }
    obtain ⟨ρ, hρ, hps⟩ := hT S
    refine ⟨ρ, hρ, 0, halfRegion (Chart.linear a b c d h) 1 ρ 0, hps, ?_⟩
    intro z hw hv hvr
    left
    refine ⟨hw, ?_, by simpa using hvr⟩
    exact_mod_cast hv
  · refine ⟨1, one_pos, 0, ∅, PowerSaving.empty, ?_⟩
    intro z hw hv hvr
    right
    refine ⟨?_, hA⟩
    obtain ⟨hx, hy⟩ := Chart.linear_coord_real a b c d h z
    generalize (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) = v at *
    generalize (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) = w at *
    have hx0 : (0 : ℝ) ≤ z.1 := Nat.cast_nonneg _
    have hy0 : (0 : ℝ) ≤ z.2 := Nat.cast_nonneg _
    rw [not_and_or, not_or, not_or] at hA
    by_contra hv0
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    rcases hA with ⟨ha, hb'⟩ | ⟨hc, hd'⟩
    · have hb0 : b = 0 := by omega
      have ha' : (a : ℝ) < 0 := by exact_mod_cast not_le.1 ha
      rw [hb0] at hx
      have := mul_neg_of_neg_of_pos ha' hvpos
      simp at hx
      linarith
    · have hd0 : d = 0 := by omega
      have hc' : (c : ℝ) < 0 := by exact_mod_cast not_le.1 hc
      rw [hd0] at hy
      have := mul_neg_of_neg_of_pos hc' hvpos
      simp at hy
      linarith

theorem Chart.linear_neg_coord (h' : -a * d - b * -c = 1 ∨ -a * d - b * -c = -1) (z : ℕ × ℕ) :
    (Chart.linear (-a) b (-c) d h').coord z 0 = -(Chart.linear a b c d h).coord z 0 ∧
    (Chart.linear (-a) b (-c) d h').coord z 1 = (Chart.linear a b c d h).coord z 1 := by
  simp only [Chart.coord, Chart.linear_invPt, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  constructor <;> ring

/-- Zero ray `v = 0`: a sector around the ray has a power-saving count. -/
theorem powerSaving_sector_of_root (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree)
    (hT : TreeStatement P) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hroot : (facePoly 1 1 (Chart.linear a b c d h P)).IsRoot 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (sector (Chart.linear a b c d h) 0 ρ) := by
  have h' : -a * d - b * -c = 1 ∨ -a * d - b * -c = -1 := by
    rcases h with h | h
    · right; linarith
    · left; linarith
  have hroot' : (facePoly 1 1 (Chart.linear (-a) b (-c) d h' P)).IsRoot 0 := by
    rw [isRoot_zero_iff] at hroot ⊢
    refine (facePoly_eval_zero_congr (Chart.linear a b c d h) (Chart.linear (-a) b (-c) d h')
      ?_ ?_ ?_).symm.trans hroot
    · rw [Chart.linear_wdeg, Chart.linear_wdeg]
    · rw [Chart.linear_wdeg]; omega
    · intro Y
      rw [evalR_apply, evalR_apply (Chart.linear (-a) b (-c) d h')]
      simp only [Chart.linear_evalR_X0, Chart.linear_evalR_X1, mul_zero, zero_add]
  obtain ⟨ρ₁, hρ₁, w₁, Reg₁, hps₁, hcov₁⟩ :=
    exists_halfRegion_of_root a b c d h hodd h3 hT hb hd hroot
  obtain ⟨ρ₂, hρ₂, w₂, Reg₂, hps₂, hcov₂⟩ :=
    exists_halfRegion_of_root (-a) b (-c) d h' hodd h3 hT hb hd hroot'
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (|(a : ℝ)| + |(c : ℝ)|) * min ρ₁ ρ₂ + |(b : ℝ)| + |(d : ℝ)| :=
    ⟨_, rfl⟩
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = L * max (max w₁ w₂) 1 := ⟨_, rfl⟩
  have hfin : {z : ℕ × ℕ | (z.1 : ℝ) ≤ M ∧ (z.2 : ℝ) ≤ M}.Finite := by
    refine (Set.finite_Iic (⌊M⌋₊, ⌊M⌋₊)).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Prod.mk_le_mk.2 ⟨Nat.le_floor hx, Nat.le_floor hy⟩
  refine ⟨min ρ₁ ρ₂, hρ, PowerSaving.mono
    ((hps₁.union hps₂).union (PowerSaving.of_finite hfin)) ?_⟩
  rintro z ⟨hw1, hvw⟩
  rw [zero_mul, sub_zero] at hvw
  obtain ⟨hx, hy⟩ := Chart.linear_coord_real a b c d h z
  obtain ⟨hv', hw'⟩ := Chart.linear_neg_coord a b c d h h' z
  have hcov₁ := hcov₁ z
  have hcov₂ := hcov₂ z
  rw [hv', hw'] at hcov₂
  simp only [Rat.cast_neg] at hcov₂
  generalize (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) = v at *
  generalize (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) = w at *
  have hw0 : 0 ≤ w := by linarith
  have hv1 : |v| ≤ ρ₁ * w := hvw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hw0)
  have hv2 : |v| ≤ ρ₂ * w := hvw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hw0)
  by_cases hlarge : max (max w₁ w₂) 1 ≤ w
  · left
    have hwl₁ : w₁ ≤ w := ((le_max_left _ _).trans (le_max_left _ _)).trans hlarge
    have hwl₂ : w₂ ≤ w := ((le_max_right _ _).trans (le_max_left _ _)).trans hlarge
    have hzero : v = 0 → z ∈ Reg₁ ∨ z ∈ Reg₂ := by
      intro hv0
      rcases hcov₁ hwl₁ (by rw [hv0]) (by rw [hv0]; positivity) with hin | ⟨-, hnA⟩
      · exact Or.inl hin
      · rcases hcov₂ hwl₂ (by rw [hv0]; simp) (by rw [hv0]; simp; positivity) with hin | ⟨-, hnA'⟩
        · exact Or.inr hin
        · exfalso
          have hbd : b = 0 ∧ d = 0 := by omega
          rw [hbd.1, hbd.2] at h
          simp at h
    rcases le_total 0 v with hv | hv
    · rcases hcov₁ hwl₁ hv ((le_abs_self v).trans hv1) with hin | ⟨hv0, -⟩
      · exact Or.inl hin
      · exact hzero hv0
    · rcases hcov₂ hwl₂ (by linarith) ((neg_le_abs v).trans hv2) with hin | ⟨hv0, -⟩
      · exact Or.inr hin
      · exact hzero (by linarith)
  · right
    rw [not_le] at hlarge
    have hwM : L * w ≤ M := by
      rw [hMdef]; exact mul_le_mul_of_nonneg_left hlarge.le hL
    have hvρ : |v| ≤ min ρ₁ ρ₂ * w := hvw
    have ha1 : (a : ℝ) * v ≤ |(a : ℝ)| * (min ρ₁ ρ₂ * w) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvρ (abs_nonneg _))
    have hc1 : (c : ℝ) * v ≤ |(c : ℝ)| * (min ρ₁ ρ₂ * w) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvρ (abs_nonneg _))
    have hb1 : (b : ℝ) * w ≤ |(b : ℝ)| * w := mul_le_mul_of_nonneg_right (le_abs_self _) hw0
    have hd1 : (d : ℝ) * w ≤ |(d : ℝ)| * w := mul_le_mul_of_nonneg_right (le_abs_self _) hw0
    have ha2 : 0 ≤ |(a : ℝ)| * (min ρ₁ ρ₂ * w) := by positivity
    have hc2 : 0 ≤ |(c : ℝ)| * (min ρ₁ ρ₂ * w) := by positivity
    have hb2 : 0 ≤ |(b : ℝ)| * w := by positivity
    have hd2 : 0 ≤ |(d : ℝ)| * w := by positivity
    have hLw : L * w = |(a : ℝ)| * (min ρ₁ ρ₂ * w) + |(c : ℝ)| * (min ρ₁ ρ₂ * w)
        + |(b : ℝ)| * w + |(d : ℝ)| * w := by rw [hLdef]; ring
    constructor
    · rw [hx]; linarith
    · rw [hy]; linarith

end Linear

/-! ### Irrational zero rays -/

/-- The linear chart with coordinates `(v, w) = (y, x)`. -/
def swapL : Chart := Chart.linear 0 1 1 0 (Or.inr (by norm_num))

theorem swapL_wdeg (F : Poly2) : wdeg 1 1 (swapL F) = F.totalDegree :=
  Chart.linear_wdeg 0 1 1 0 _ F

/-- In the chart `(v, w) = (y, x)` the top face polynomial is nonnegative on the positive reals. -/
theorem facePoly_swapL_nonneg (hN : NatValued P) (hW : 1 ≤ P.totalDegree) (z : ℝ) (hz : 0 < z) :
    0 ≤ ((facePoly 1 1 (swapL P)).map (algebraMap ℚ ℝ)).eval z := by
  by_contra hneg
  rw [not_le] at hneg
  have hU : IsOpen ({x : ℝ | 0 < x} ∩ {x : ℝ |
      ((facePoly 1 1 (swapL P)).map (algebraMap ℚ ℝ)).eval x < 0}) :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (Polynomial.continuous _) continuous_const)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨z, hz, hneg⟩
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := hq.1
    exact_mod_cast this
  have hray : ∀ n : ℕ, ∃ x y : ℕ,
      swapL.toPt ![(n : ℚ) * (q.num.toNat : ℕ), (n : ℚ) * (q.den : ℕ)] = pt ℚ x y := by
    intro n
    refine ⟨n * q.den, n * q.num.toNat, ?_⟩
    simp [swapL, pt]
  have h1 := facePoly_nonneg_of_ray hN swapL (by rw [swapL_wdeg]; exact hW) q.num.toNat q.den
    q.den_pos hray
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0.le)
    exact_mod_cast congrArg (fun r : ℤ => (r : ℝ)) this
  have hq' : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
    rw [hnum]; exact Rat.cast_def q
  rw [← hq', evalR₁_eq_eval_map] at h1
  exact absurd hq.2 (not_lt.2 h1)

/-- Zero ray of irrational slope: a sector around the ray has a power-saving count. -/
theorem powerSaving_sector_of_irrational_root (hN : NatValued P) (hodd : Odd P.totalDegree)
    (h3 : 3 ≤ P.totalDegree) (hG : GapFaceStatement P) (α : ℝ) (hα : 0 < α)
    (hirr : ∀ q : ℚ, (q : ℝ) ≠ α) (hroot : evalR₁ (facePoly 1 1 (swapL P)) α = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (sector swapL α ρ) := by
  have hWd : wdeg 1 1 (swapL P) = P.totalDegree := swapL_wdeg P
  have hP : P ≠ 0 := by
    rintro rfl
    simp at h3
  have hF : swapL P ≠ 0 := fun h0 => hP (by simpa using h0)
  have hR : facePoly 1 1 (swapL P) ≠ 0 := facePoly_ne_zero one_pos hF
  have hR' : (facePoly 1 1 (swapL P)).map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2 hR
  have hnn := facePoly_swapL_nonneg hN (by omega : 1 ≤ P.totalDegree)
  have hroot' : ((facePoly 1 1 (swapL P)).map (algebraMap ℚ ℝ)).IsRoot α := by
    rw [Polynomial.IsRoot.def, ← evalR₁_eq_eval_map]; exact hroot
  have heven := even_rootMultiplicity_of_nonneg _ hα hnn
  have h2 := two_le_rootMultiplicity_of_nonneg hR' hα hnn hroot'
  obtain ⟨-, -, -, i0, R0, B0, -, -, -, -, -, -, -, -, -, hdeg⟩ :=
    facePoly_root_factor (Nat.coprime_one_right 1) one_pos hF hα hroot
  have hk2 : 2 ≤ (minpoly ℚ (α ^ 1)).natDegree := by
    have hk1 : 1 ≤ (minpoly ℚ (α ^ 1)).natDegree :=
      (facePoly_root_factor (Nat.coprime_one_right 1) one_pos hF hα hroot).2.2.1
    by_contra hlt
    have hk : (minpoly ℚ (α ^ 1)).natDegree = 1 := by omega
    rw [minpoly.natDegree_eq_one_iff] at hk
    obtain ⟨q, hq⟩ := hk
    exact hirr q (by simpa using hq)
  have hnat : (facePoly 1 1 (swapL P)).natDegree ≤ P.totalDegree :=
    hWd ▸ facePoly_natDegree_le (swapL P)
  obtain ⟨ρ, hρ, hps⟩ := hG swapL 1 1 one_pos le_rfl (Nat.coprime_one_right 1) α hα hroot h2
    (by omega) (by
      rw [hWd]
      generalize (minpoly ℚ (α ^ 1)).natDegree = k at *
      generalize ((facePoly 1 1 (swapL P)).map (algebraMap ℚ ℝ)).rootMultiplicity α = m at *
      have hev : Even (k * m) := heven.mul_left _
      have hle : k * m ≤ P.totalDegree := by
        have := hdeg.trans hnat
        simpa using this
      have e1 : 1 * 1 * k * m = k * m := by ring
      rw [e1]
      generalize k * m = km at *
      obtain ⟨j, hj⟩ := hev
      obtain ⟨i, hi⟩ := hodd
      omega)
  refine ⟨ρ, hρ, hps.mono ?_⟩
  rintro z ⟨hw1, hvw⟩
  refine ⟨hw1, ?_⟩
  generalize ((swapL.coord z 0 : ℚ) : ℝ) = v at *
  generalize ((swapL.coord z 1 : ℚ) : ℝ) = w at *
  have hw0 : 0 < w := by linarith
  simp only [Nat.cast_one, div_one, Real.rpow_one]
  have : v / w - α = (v - α * w) / w := by field_simp
  rw [this, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  exact hvw

end FueterPolya

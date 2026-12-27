import FueterPolya.Odd.GapFace.Local
import FueterPolya.Odd.GapFace.Large
import FueterPolya.Odd.FixedCurve

/-!
# Assembly of the gap-face lemma

The count near a positive root of a face polynomial is split into three ranges of the second
chart coordinate `u` relative to the cutoff `N`: the small range `u ≤ (N + 1) ^ (1 - δ)`, the
middle range, and the large range `u ≥ (N + 1) ^ (1 + δ)`.  This file proves the small range by
summing the row counts, restates the large range unconditionally, and combines the three ranges,
with the middle range taken as a hypothesis.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- Middle range of the gap-face lemma. -/
def GapFaceMiddleStatement (P : Poly2) : Prop :=
  ∀ (e : Chart) (q p : ℕ), 0 < p → p ≤ q → Nat.Coprime q p → ∀ c : ℝ, 0 < c →
    evalR₁ (facePoly q p (e P)) c = 0 →
    2 ≤ ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c →
    2 ≤ p * (minpoly ℚ (c ^ p)).natDegree →
    p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P) →
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ z ∈ T, z ∈ gapRegion e q p c ρ ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) ∧
          ((N : ℝ) + 1) ^ (1 - δ) ≤ ((e.coord z 1 : ℚ) : ℝ) ∧
          ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ)) →
        (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ)

/-- The gap-face count in the range of large second coordinate. -/
theorem gapFace_large (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (e : Chart) (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (hqp : Nat.Coprime q p)
    (c : ℝ) (hc : 0 < c) (hroot : evalR₁ (facePoly q p (e P)) c = 0)
    (hW : p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P)) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∀ δ : ℝ, 0 < δ →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ z ∈ T, z ∈ gapRegion e q p c ρ ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) ∧
          ((N : ℝ) + 1) ^ (1 + δ) ≤ ((e.coord z 1 : ℚ) : ℝ)) →
        (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) :=
  gapFace_large_of_fixedCurve P hN hI (fun G hG => fixed_curve_bound P G hN hI hG)
    e q p hq hp hqp c hc hroot hW

/-- The gap-face count in the range of small second coordinate. -/
theorem gapFace_small (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (e : Chart) (q p : ℕ) (hp : 0 < p) (hpq : p ≤ q) (c : ℝ)
    (hr : 2 ≤ ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c)
    (hpk : 2 ≤ p * (minpoly ℚ (c ^ p)).natDegree)
    (hW : p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P)) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∀ δ : ℝ, 0 < δ →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ z ∈ T, z ∈ gapRegion e q p c ρ ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) ∧
          ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ)) →
        (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) := by
  classical
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hP : P ≠ 0 := ne_zero_of_injOnQuadrant hI
  have hF : e P ≠ 0 := fun h => hP (by simpa using h)
  obtain ⟨r, hrdef⟩ : ∃ r, r = ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c :=
    ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = (minpoly ℚ (c ^ p)).natDegree := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = wdeg q p (e P) := ⟨_, rfl⟩
  rw [← hrdef, ← hkdef, ← hWdef] at hW
  rw [← hrdef] at hr
  rw [← hkdef] at hpk
  obtain ⟨hqr, ρ0, hρ0, H⟩ := gapFace_local (e P) hF q p hq hp c r (by omega) hrdef.symm
  rw [← hWdef] at hqr H
  refine ⟨ρ0, hρ0, fun ρ hρ hρle δ hδ => ?_⟩
  obtain ⟨u0, c1, c2, c3, K, K', hu0, -, -, -, -, -, -, -, -, -, -, L3, -⟩ := H ρ hρ hρle
  obtain ⟨D, hD, hden⟩ := e.exists_den_coord
  obtain ⟨C3, hC3, HC⟩ := L3 D hD
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- the exponent of the row count exceeds one
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ((W : ℝ) - q * r) / (p * r) := ⟨_, rfl⟩
  rw [← hα] at HC
  have hα1 : 1 < α := by
    have h1 : 2 * (q * r) ≤ (p * k) * (q * r) := Nat.mul_le_mul_right _ hpk
    have h2 : p * r ≤ q * r := Nat.mul_le_mul_right _ hpq
    have h3 : p * q * k * r = (p * k) * (q * r) := by ring
    have h4 : p * r + q * r < W := by omega
    have h5 : (p : ℝ) * r + q * r < W := by exact_mod_cast h4
    rw [hα, lt_div_iff₀ (by positivity)]
    linarith
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-α)) :=
    Real.summable_nat_rpow.2 (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' m : ℕ, (m : ℝ) ^ (-α) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (q : ℝ) / p := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  rw [← hlam] at HC
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|c| + ρ) * u0 ^ lam := ⟨_, rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℕ, Bn = 2 * ⌈(D : ℝ) * M⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Dα, hDα⟩ : ∃ Dα : ℝ, Dα = (D : ℝ) ^ (-α) := ⟨_, rfl⟩
  have hDα0 : 0 < Dα := by rw [hDα]; exact Real.rpow_pos_of_pos hDR _
  choose f0 hf0 using fun z => hden z 1
  choose g0 hg0 using fun z => hden z 0
  refine ⟨(D : ℝ) * (Bn + C3) + C3 * S / Dα, min δ (1 / 2), lt_min hδ (by norm_num),
    fun N T hT => ?_⟩
  have hx := one_le_natCast_add_one N
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- pointwise facts
  have hpt : ∀ z ∈ T, 1 ≤ ((e.coord z 1 : ℚ) : ℝ) ∧
      (((f0 z).toNat : ℕ) : ℝ) = (D : ℝ) * ((e.coord z 1 : ℚ) : ℝ) ∧
      |((e.coord z 0 : ℚ) : ℝ) - c * ((e.coord z 1 : ℚ) : ℝ) ^ lam|
        ≤ ρ * ((e.coord z 1 : ℚ) : ℝ) ^ lam ∧
      |evalR (e P) ((e.coord z 0 : ℚ) : ℝ) ((e.coord z 1 : ℚ) : ℝ)| ≤ (N : ℝ) ∧
      (D : ℝ) * ((e.coord z 0 : ℚ) : ℝ) = ((g0 z : ℤ) : ℝ) ∧
      ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ) := by
    intro z hz
    obtain ⟨⟨hu1, hwin⟩, hzN, hsmall⟩ := hT z hz
    rw [← hlam] at hwin
    have hupos : (0 : ℝ) < ((e.coord z 1 : ℚ) : ℝ) := by linarith
    have hpw : (0 : ℝ) < ((e.coord z 1 : ℚ) : ℝ) ^ lam := Real.rpow_pos_of_pos hupos _
    have h1 : (D : ℝ) * ((e.coord z 1 : ℚ) : ℝ) = ((f0 z : ℤ) : ℝ) := by
      exact_mod_cast hf0 z
    have h2 : (0 : ℤ) ≤ f0 z := by
      have : (0 : ℝ) ≤ ((f0 z : ℤ) : ℝ) := by rw [← h1]; positivity
      exact_mod_cast this
    have h3 : (((f0 z).toNat : ℕ) : ℤ) = f0 z := Int.toNat_of_nonneg h2
    have h4 : (((f0 z).toNat : ℕ) : ℝ) = ((f0 z : ℤ) : ℝ) := by exact_mod_cast h3
    refine ⟨hu1, by rw [h4, h1], ?_, ?_, by exact_mod_cast hg0 z, hsmall⟩
    · have : ((e.coord z 0 : ℚ) : ℝ) - c * ((e.coord z 1 : ℚ) : ℝ) ^ lam
          = (((e.coord z 0 : ℚ) : ℝ) / ((e.coord z 1 : ℚ) : ℝ) ^ lam - c)
            * ((e.coord z 1 : ℚ) : ℝ) ^ lam := by
        field_simp
      rw [this, abs_mul, abs_of_pos hpw]
      exact mul_le_mul_of_nonneg_right hwin hpw.le
    · rw [← cast_eval, Chart.eval_coord]
      obtain ⟨m, hm⟩ := hN z.1 z.2
      have h5 : ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hzN
      have h6 : (0 : ℝ) ≤ ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) := by
        rw [hm]; exact_mod_cast Nat.cast_nonneg m
      rw [abs_of_nonneg h6]
      exact h5
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact Real.rpow_nonneg (by linarith) _
  have hNY : (N : ℝ) ^ ((1 : ℝ) / r) ≤ Y := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : (N : ℝ) ^ ((1 : ℝ) / r) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / r) :=
      Real.rpow_le_rpow hN0 (by linarith) (by positivity)
    have h2 : ((N : ℝ) + 1) ^ ((1 : ℝ) / r) ≤ ((N : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx (one_div_le_one_div_of_le (by norm_num) hr2)
    rw [hY]
    exact h1.trans h2
  -- the count in one row
  have hrow : ∀ m ∈ T.image (fun z => (f0 z).toNat),
      ((T.filter fun z => (f0 z).toNat = m).card : ℝ)
        ≤ ((Bn : ℝ) + C3) + C3 * Y * ((m : ℝ) ^ (-α) / Dα) := by
    intro m _
    have ht0 : 0 ≤ (m : ℝ) ^ (-α) / Dα :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) hDα0.le
    have hfib : ∀ z ∈ T.filter (fun z => (f0 z).toNat = m),
        z ∈ T ∧ ((e.coord z 1 : ℚ) : ℝ) = (m : ℝ) / D := by
      intro z hz
      obtain ⟨hzT, hzm⟩ := Finset.mem_filter.1 hz
      refine ⟨hzT, ?_⟩
      have := (hpt z hzT).2.1
      rw [hzm] at this
      rw [this]
      field_simp
    have hinj : Set.InjOn (fun z : ℕ × ℕ => ((e.coord z 0 : ℚ) : ℝ))
        (T.filter fun z => (f0 z).toNat = m : Finset (ℕ × ℕ)) := by
      intro z hz z' hz' hzz
      obtain ⟨-, h1⟩ := hfib z (Finset.mem_coe.1 hz)
      obtain ⟨-, h1'⟩ := hfib z' (Finset.mem_coe.1 hz')
      have e0 : e.coord z 0 = e.coord z' 0 := Rat.cast_injective (α := ℝ) hzz
      have e1 : e.coord z 1 = e.coord z' 1 := Rat.cast_injective (α := ℝ) (h1.trans h1'.symm)
      apply e.coord_injective
      funext i
      fin_cases i
      · exact e0
      · exact e1
    rcases le_or_gt u0 ((m : ℝ) / D) with hbig | hlt
    · have h1 := HC N ((m : ℝ) / D) hbig
        ((T.filter fun z => (f0 z).toNat = m).image fun z => ((e.coord z 0 : ℚ) : ℝ))
        (fun n hn => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
          obtain ⟨hzT, hzu⟩ := hfib z hz
          obtain ⟨-, -, hwin, hval, hint, -⟩ := hpt z hzT
          rw [hzu] at hwin hval
          exact ⟨⟨g0 z, hint⟩, hwin, hval⟩)
      rw [Finset.card_image_of_injOn hinj,
        Real.div_rpow (Nat.cast_nonneg m) hDR.le, ← hDα] at h1
      have h2 : (N : ℝ) ^ ((1 : ℝ) / r) * ((m : ℝ) ^ (-α) / Dα)
          ≤ Y * ((m : ℝ) ^ (-α) / Dα) := mul_le_mul_of_nonneg_right hNY ht0
      have h3 : C3 * ((N : ℝ) ^ ((1 : ℝ) / r) * ((m : ℝ) ^ (-α) / Dα))
          ≤ C3 * (Y * ((m : ℝ) ^ (-α) / Dα)) := mul_le_mul_of_nonneg_left h2 hC3
      have h4 : (0 : ℝ) ≤ (Bn : ℝ) := Nat.cast_nonneg _
      calc ((T.filter fun z => (f0 z).toNat = m).card : ℝ)
          ≤ C3 * (1 + (N : ℝ) ^ ((1 : ℝ) / r) * ((m : ℝ) ^ (-α) / Dα)) := h1
        _ ≤ ((Bn : ℝ) + C3) + C3 * Y * ((m : ℝ) ^ (-α) / Dα) := by linarith
    · have hinj' : Set.InjOn g0 (T.filter fun z => (f0 z).toNat = m : Finset (ℕ × ℕ)) := by
        intro z hz z' hz' hzz
        refine hinj hz hz' ?_
        have h1 := (hpt z (hfib z (Finset.mem_coe.1 hz)).1).2.2.2.2.1
        have h1' := (hpt z' (hfib z' (Finset.mem_coe.1 hz')).1).2.2.2.2.1
        rw [hzz, ← h1'] at h1
        exact mul_left_cancel₀ hDR.ne' h1
      have hsub : (T.filter fun z => (f0 z).toNat = m).image g0
          ⊆ Finset.Icc (-(⌈(D : ℝ) * M⌉₊ : ℤ)) (⌈(D : ℝ) * M⌉₊ : ℤ) := by
        intro j hj
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨hzT, hzu⟩ := hfib z hz
        obtain ⟨hu1, -, hwin, -, hint, -⟩ := hpt z hzT
        have hu0' : ((e.coord z 1 : ℚ) : ℝ) ≤ u0 := by rw [hzu]; exact hlt.le
        have hpw : ((e.coord z 1 : ℚ) : ℝ) ^ lam ≤ u0 ^ lam :=
          Real.rpow_le_rpow (by linarith) hu0' hlam0
        have hpw0 : (0 : ℝ) ≤ ((e.coord z 1 : ℚ) : ℝ) ^ lam :=
          Real.rpow_nonneg (by linarith) _
        have hn : |((e.coord z 0 : ℚ) : ℝ)| ≤ M := by
          have h1 : |((e.coord z 0 : ℚ) : ℝ)|
              ≤ |((e.coord z 0 : ℚ) : ℝ) - c * ((e.coord z 1 : ℚ) : ℝ) ^ lam|
                + |c * ((e.coord z 1 : ℚ) : ℝ) ^ lam| := by
            have := abs_add_le (((e.coord z 0 : ℚ) : ℝ) - c * ((e.coord z 1 : ℚ) : ℝ) ^ lam)
              (c * ((e.coord z 1 : ℚ) : ℝ) ^ lam)
            simpa using this
          rw [abs_mul, abs_of_nonneg hpw0] at h1
          have h2 : (|c| + ρ) * ((e.coord z 1 : ℚ) : ℝ) ^ lam ≤ (|c| + ρ) * u0 ^ lam :=
            mul_le_mul_of_nonneg_left hpw (by positivity)
          rw [hM]
          linarith
        have hk : |((g0 z : ℤ) : ℝ)| ≤ (⌈(D : ℝ) * M⌉₊ : ℝ) := by
          rw [← hint, abs_mul, abs_of_pos hDR]
          exact (mul_le_mul_of_nonneg_left hn hDR.le).trans (Nat.le_ceil _)
        obtain ⟨hk1, hk2⟩ := abs_le.1 hk
        rw [Finset.mem_Icc]
        constructor
        · exact_mod_cast hk1
        · exact_mod_cast hk2
      have hcard : (T.filter fun z => (f0 z).toNat = m).card ≤ Bn := by
        calc (T.filter fun z => (f0 z).toNat = m).card
            = ((T.filter fun z => (f0 z).toNat = m).image g0).card :=
              (Finset.card_image_of_injOn hinj').symm
          _ ≤ (Finset.Icc (-(⌈(D : ℝ) * M⌉₊ : ℤ)) (⌈(D : ℝ) * M⌉₊ : ℤ)).card :=
              Finset.card_le_card hsub
          _ = Bn := by rw [Int.card_Icc, hBn]; omega
      have hcard' : ((T.filter fun z => (f0 z).toNat = m).card : ℝ) ≤ (Bn : ℝ) := by
        exact_mod_cast hcard
      have h5 : 0 ≤ C3 * Y * ((m : ℝ) ^ (-α) / Dα) := by positivity
      linarith
  -- the number of rows
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, X1 = ((N : ℝ) + 1) ^ (1 - δ) := ⟨_, rfl⟩
  have hX10 : 0 ≤ X1 := by rw [hX1]; exact Real.rpow_nonneg (by linarith) _
  have himg : ((T.image fun z => (f0 z).toNat).card : ℝ) ≤ (D : ℝ) * X1 := by
    have hsub : (T.image fun z => (f0 z).toNat) ⊆ Finset.Icc 1 ⌊(D : ℝ) * X1⌋₊ := by
      intro m hm
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨hu1, hfz, -, -, -, hsmall⟩ := hpt z hz
      rw [Finset.mem_Icc]
      constructor
      · have h1 : (1 : ℝ) ≤ (((f0 z).toNat : ℕ) : ℝ) := by
          rw [hfz]
          have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          nlinarith
        exact_mod_cast h1
      · apply Nat.le_floor
        rw [hfz, hX1]
        exact mul_le_mul_of_nonneg_left hsmall hDR.le
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : ((T.image fun z => (f0 z).toNat).card : ℝ) ≤ (⌊(D : ℝ) * X1⌋₊ : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by positivity))
  have hsumle : ∑ m ∈ T.image (fun z => (f0 z).toNat), (m : ℝ) ^ (-α) ≤ S := by
    rw [hS]
    exact hsum.sum_le_tsum _ fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _
  -- summation over the rows
  have hBC : (0 : ℝ) ≤ (Bn : ℝ) + C3 := by
    have : (0 : ℝ) ≤ (Bn : ℝ) := Nat.cast_nonneg _
    linarith
  have htotal : (T.card : ℝ) ≤ (D : ℝ) * X1 * ((Bn : ℝ) + C3) + C3 * Y / Dα * S := by
    have h1 : (T.card : ℝ) = ∑ m ∈ T.image (fun z => (f0 z).toNat),
        ((T.filter fun z => (f0 z).toNat = m).card : ℝ) := by
      rw [Finset.card_eq_sum_card_image (fun z => (f0 z).toNat) T]
      push_cast
      rfl
    have h2 : ∑ m ∈ T.image (fun z => (f0 z).toNat),
        (((Bn : ℝ) + C3) + C3 * Y * ((m : ℝ) ^ (-α) / Dα))
        = ((T.image fun z => (f0 z).toNat).card : ℝ) * ((Bn : ℝ) + C3)
          + C3 * Y / Dα * ∑ m ∈ T.image (fun z => (f0 z).toNat), (m : ℝ) ^ (-α) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have h3 : (0 : ℝ) ≤ C3 * Y / Dα := by positivity
    calc (T.card : ℝ) = _ := h1
      _ ≤ _ := Finset.sum_le_sum hrow
      _ = _ := h2
      _ ≤ (D : ℝ) * X1 * ((Bn : ℝ) + C3) + C3 * Y / Dα * S :=
          add_le_add (mul_le_mul_of_nonneg_right himg hBC) (mul_le_mul_of_nonneg_left hsumle h3)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ((N : ℝ) + 1) ^ (1 - min δ (1 / 2)) := ⟨_, rfl⟩
  rw [← hZ]
  have hX1Z : X1 ≤ Z := by
    rw [hX1, hZ]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left δ (1 / 2)])
  have hYZ : Y ≤ Z := by
    rw [hY, hZ]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right δ (1 / 2)])
  have h1 : (D : ℝ) * X1 * ((Bn : ℝ) + C3) ≤ (D : ℝ) * ((Bn : ℝ) + C3) * Z := by
    have := mul_le_mul_of_nonneg_left hX1Z (mul_nonneg hDR.le hBC)
    linarith
  have h2 : C3 * Y / Dα * S ≤ C3 * S / Dα * Z := by
    have h3 : (0 : ℝ) ≤ C3 * S / Dα := by positivity
    have := mul_le_mul_of_nonneg_left hYZ h3
    calc C3 * Y / Dα * S = C3 * S / Dα * Y := by ring
      _ ≤ _ := this
  rw [add_mul]
  linarith

/-- If `y ≤ C x ^ (1 - κ)` with `x ≥ 1` then the same holds with a nonnegative constant and any
smaller saving. -/
theorem le_max_mul_rpow {C κ κ' x y : ℝ} (h : y ≤ C * x ^ (1 - κ)) (hκ : κ' ≤ κ) (hx : 1 ≤ x) :
    y ≤ max C 0 * x ^ (1 - κ') := by
  have hpos : (0 : ℝ) ≤ x ^ (1 - κ) := Real.rpow_nonneg (by linarith) _
  have h2 : x ^ (1 - κ) ≤ x ^ (1 - κ') := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc y ≤ C * x ^ (1 - κ) := h
    _ ≤ max C 0 * x ^ (1 - κ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C 0 * x ^ (1 - κ') := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- The gap-face lemma follows from its middle range. -/
theorem gapFaceStatement_of_middle (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hM : GapFaceMiddleStatement P) : GapFaceStatement P := by
  classical
  intro e q p hp hpq hqp c hc hroot hr hpk hW
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  obtain ⟨ρS, hρS, HS⟩ := gapFace_small P hN hI e q p hp hpq c hr hpk hW
  obtain ⟨ρM, hρM, HM⟩ := hM e q p hp hpq hqp c hc hroot hr hpk hW
  obtain ⟨ρL, hρL, HL⟩ := gapFace_large P hN hI e q p hq hp hqp c hc hroot hW
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min ρS (min ρM ρL) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min hρS (lt_min hρM hρL)
  have hρ1 : ρ ≤ ρS := by rw [hρdef]; exact min_le_left _ _
  have hρ2 : ρ ≤ ρM := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ρL := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ0, hδ0, HM'⟩ := HM ρ hρ hρ2
  obtain ⟨Cm, κm, hκm, Hm⟩ := HM' δ0 hδ0 le_rfl
  obtain ⟨Cs, κs, hκs, Hs⟩ := HS ρ hρ hρ1 δ0 hδ0
  obtain ⟨Cl, κl, hκl, Hl⟩ := HL ρ hρ hρ3 δ0 hδ0
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κs (min κm κl) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min hκs (lt_min hκm hκl)
  have hκ1 : κ ≤ κs := by rw [hκdef]; exact min_le_left _ _
  have hκ2 : κ ≤ κm := by rw [hκdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ κl := by rw [hκdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, max Cs 0 + max Cm 0 + max Cl 0, κ, hκ, fun N T hT => ?_⟩
  have hx := one_le_natCast_add_one N
  have e1 := le_max_mul_rpow
    (Hs N (T.filter fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)) (fun z hz => by
      obtain ⟨hzT, hzu⟩ := Finset.mem_filter.1 hz
      exact ⟨(hT z hzT).1, (hT z hzT).2, hzu⟩)) hκ1 hx
  have e2 := le_max_mul_rpow
    (Hm N ((T.filter fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)).filter
      fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ0)) (fun z hz => by
      obtain ⟨hz', hzu⟩ := Finset.mem_filter.1 hz
      obtain ⟨hzT, hzl⟩ := Finset.mem_filter.1 hz'
      exact ⟨(hT z hzT).1, (hT z hzT).2, (not_le.1 hzl).le, hzu⟩)) hκ2 hx
  have e3 := le_max_mul_rpow
    (Hl N ((T.filter fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)).filter
      fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ0)) (fun z hz => by
      obtain ⟨hz', hzu⟩ := Finset.mem_filter.1 hz
      obtain ⟨hzT, -⟩ := Finset.mem_filter.1 hz'
      exact ⟨(hT z hzT).1, (hT z hzT).2, (not_le.1 hzu).le⟩)) hκ3 hx
  have hcard1 := Finset.card_filter_add_card_filter_not (s := T)
    (fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0))
  have hcard2 := Finset.card_filter_add_card_filter_not
    (s := T.filter fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0))
    (fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ0))
  have hcard : (T.card : ℝ) =
      ((T.filter fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)).card : ℝ)
      + (((T.filter fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)).filter
          fun z => ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ0)).card : ℝ)
      + (((T.filter fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - δ0)).filter
          fun z => ¬ ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ0)).card : ℝ) := by
    rw [← hcard1, ← hcard2]
    push_cast
    ring
  rw [hcard, add_mul, add_mul]
  linarith

end FueterPolya

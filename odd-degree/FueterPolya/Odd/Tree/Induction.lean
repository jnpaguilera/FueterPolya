import FueterPolya.Odd.Statements
import FueterPolya.Odd.Tree.Local
import FueterPolya.Odd.Tree.Child
import FueterPolya.Odd.Tree.SwapFace

/-!
# The Newton-tree induction

The tree lemma follows from the gap-face lemma by induction on the multiplicity and the exponent
of a half-state.  Near each positive root of a face polynomial below the top slope, the count is
handled by the gap-face lemma, in the given chart or after exchanging the coordinates, or by two
child half-states that are smaller in the lexicographic order.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {P : Poly2}

/-- A neighbourhood of a face root has a power saving as soon as its points with large second
coordinate lie in a region with a power saving. -/
theorem HalfState.powerSaving_near_of_cover (S : HalfState P) (ρ w2 : ℝ) {A : Set (ℕ × ℕ)}
    (hA : PowerSaving P A) (q' p' : ℕ) (c ε : ℝ)
    (h : ∀ z : ℕ × ℕ, z ∈ halfRegion S.e S.q ρ S.w1 → w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ) →
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε →
      z ∈ A) :
    PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε} := by
  refine (hA.union (PowerSaving.of_finite (S.finite_strip ρ w2))).mono ?_
  rintro z ⟨hz, hn⟩
  by_cases hw : w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ)
  · exact Or.inl (h z hz hw hn)
  · exact Or.inr ⟨hz, not_le.mp hw⟩

/-! ### Roots of slope at least one -/

/-- Near a root of slope at least one whose algebraic data are not both trivial, the gap-face
lemma applies in the chart of the half-state. -/
theorem HalfState.near_gap (hG : GapFaceStatement P) (S : HalfState P) (ρ : ℝ) {q' p' : ℕ}
    (hp' : 0 < p') (hle : p' ≤ q') (hcop : Nat.Coprime q' p') {c : ℝ} (hc : 0 < c)
    (hroot : evalR₁ (facePoly q' p' (S.e P)) c = 0)
    (h2 : 2 ≤ ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c)
    (hk : 2 ≤ p' * (minpoly ℚ (c ^ p')).natDegree)
    (hgap : p' * q' * (minpoly ℚ (c ^ p')).natDegree *
        ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p'
      ≤ wdeg q' p' (S.e P)) :
    ∃ ε : ℝ, 0 < ε ∧ PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε} := by
  obtain ⟨ρg, hρg, hps⟩ := hG S.e q' p' hp' hle hcop c hc hroot h2 hk hgap
  exact ⟨ρg, hρg, S.powerSaving_near_of_cover ρ 1 hps q' p' c ρg
    (fun z _ hw hn => ⟨hw, hn.le⟩)⟩

/-- Near a positive rational root of a face polynomial of integer slope below the exponent, the
two shear children cover the neighbourhood. -/
theorem HalfState.near_shear (S : HalfState P) (ρ : ℝ) {q' : ℕ} (hq1 : 1 ≤ q') (hq : q' < S.q)
    {c : ℚ} (hc : 0 < c) {r' : ℕ} (hr : (facePoly q' 1 (S.e P)).rootMultiplicity c = r')
    (h2 : 2 ≤ r')
    (hp : ∃ ρp : ℝ, 0 < ρp ∧ PowerSaving P
      (halfRegion (S.shearChild hq1 hq hc hr h2).e q' ρp (S.shearChild hq1 hq hc hr h2).w1))
    (hm : ∃ ρm : ℝ, 0 < ρm ∧ PowerSaving P
      (halfRegion (S.shearChildNeg hq1 hq hc hr h2).e q' ρm
        (S.shearChildNeg hq1 hq hc hr h2).w1)) :
    ∃ ε : ℝ, 0 < ε ∧ PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / ((1 : ℕ) : ℝ))
        - (c : ℝ)| < ε} := by
  obtain ⟨ρp, hρp, hpsp⟩ := hp
  obtain ⟨ρm, hρm, hpsm⟩ := hm
  obtain ⟨ε, w2, hε, hcov⟩ := S.shearChild_cover hq1 hq hc hr h2 ρp ρm hρp hρm
  refine ⟨ε, hε, S.powerSaving_near_of_cover ρ (max w2 1) (hpsp.union hpsm) q' 1 c ε ?_⟩
  intro z _ hw hn
  have hw2 : w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ) := (le_max_left _ _).trans hw
  have hw1 : (1 : ℝ) ≤ ((S.e.coord z 1 : ℚ) : ℝ) := (le_max_right _ _).trans hw
  apply hcov z hw2
  have hpow : ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / ((1 : ℕ) : ℝ))
      = ((S.e.coord z 1 : ℚ) : ℝ) ^ q' := by
    rw [Nat.cast_one, div_one, Real.rpow_natCast]
  rw [hpow] at hn
  have hW : (0 : ℝ) < ((S.e.coord z 1 : ℚ) : ℝ) ^ q' := by positivity
  have heq : ((S.e.coord z 0 : ℚ) : ℝ) - (c : ℝ) * ((S.e.coord z 1 : ℚ) : ℝ) ^ q'
      = (((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ q' - (c : ℝ))
        * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hW]
  exact mul_le_mul_of_nonneg_right hn.le hW.le

/-! ### Roots of slope below one -/

/-- Near a root of slope below one whose algebraic data are not both trivial, the gap-face
lemma applies after exchanging the two coordinates. -/
theorem HalfState.near_gap_swap (hG : GapFaceStatement P) (S : HalfState P) (ρ : ℝ) {q' p' : ℕ}
    (hq' : 0 < q') (hp' : 0 < p') (hle : q' ≤ p') (hcop : Nat.Coprime q' p') {c : ℝ}
    (hc : 0 < c) (hint : IsIntegral ℚ (c ^ p'))
    (h2 : 2 ≤ ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c)
    (hk : 2 ≤ q' * (minpoly ℚ (c ^ p')).natDegree)
    (hgap : p' * q' * (minpoly ℚ (c ^ p')).natDegree *
        ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + q'
      ≤ wdeg q' p' (S.e P)) :
    ∃ ε : ℝ, 0 < ε ∧ PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε} := by
  have hF : S.e P ≠ 0 := S.eP_ne_zero
  have hP : (S.e.trans Chart.swap) P = Chart.swap (S.e P) := rfl
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hp'R : (0 : ℝ) < p' := by exact_mod_cast hp'
  have hc'' : 0 < c ^ (-(p' : ℝ) / q') := Real.rpow_pos_of_pos hc _
  have hmult := rootMultiplicity_facePoly_swap_real hq' hp' hF hc
  have hdeg : (minpoly ℚ ((c ^ (-(p' : ℝ) / q')) ^ q')).natDegree
      = (minpoly ℚ (c ^ p')).natDegree := by
    rw [rpow_neg_div_pow hq' hc, natDegree_minpoly_inv hint]
  have hSw0 : (facePoly p' q' (Chart.swap (S.e P))).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.rootMultiplicity_zero] at hmult
    omega
  have hroot'' : evalR₁ (facePoly p' q' ((S.e.trans Chart.swap) P)) (c ^ (-(p' : ℝ) / q'))
      = 0 := by
    rw [hP, evalR₁_eq_eval_map]
    exact (Polynomial.rootMultiplicity_pos hSw0).mp (by omega)
  obtain ⟨ρg, hρg, hps⟩ := hG (S.e.trans Chart.swap) p' q' hq' hle hcop.symm
    (c ^ (-(p' : ℝ) / q')) hc'' hroot'' (by rw [hP, hmult]; exact h2)
    (by rw [hdeg]; exact hk)
    (by
      rw [hP, hmult, hdeg, wdeg_swap]
      have : q' * p' * (minpoly ℚ (c ^ p')).natDegree *
          ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c
          = p' * q' * (minpoly ℚ (c ^ p')).natDegree *
          ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c := by ring
      omega)
  -- continuity of the inverse power at the root
  have hcont := Real.continuousAt_rpow_const c (-(p' : ℝ) / q') (Or.inl hc.ne')
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hcont ρg hρg
  refine ⟨min δ (c / 2), lt_min hδ (by positivity),
    S.powerSaving_near_of_cover ρ (max 1 ((2 / c) ^ ((p' : ℝ) / q'))) hps q' p' c _ ?_⟩
  intro z _ hw hn
  set v : ℝ := ((S.e.coord z 0 : ℚ) : ℝ) with hv
  set w : ℝ := ((S.e.coord z 1 : ℚ) : ℝ) with hwdef
  have hw1 : (1 : ℝ) ≤ w := (le_max_left _ _).trans hw
  have hw0 : (0 : ℝ) < w := by linarith
  have hwl : 0 < w ^ ((q' : ℝ) / p') := Real.rpow_pos_of_pos hw0 _
  have hwbig : 2 / c ≤ w ^ ((q' : ℝ) / p') := by
    have h1 : ((2 / c) ^ ((p' : ℝ) / q')) ^ ((q' : ℝ) / p') ≤ w ^ ((q' : ℝ) / p') :=
      Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hw) (by positivity)
    rwa [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm, div_self (by positivity),
      Real.rpow_one] at h1
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
  have hεδ : min δ (c / 2) ≤ δ := min_le_left _ _
  have hεc : min δ (c / 2) ≤ c / 2 := min_le_right _ _
  have ht : c / 2 < v / w ^ ((q' : ℝ) / p') := by linarith
  have hvlow : c / 2 * w ^ ((q' : ℝ) / p') < v := by rwa [lt_div_iff₀ hwl] at ht
  have hv1 : 1 ≤ v := by
    have h3 : c / 2 * (2 / c) ≤ c / 2 * w ^ ((q' : ℝ) / p') :=
      mul_le_mul_of_nonneg_left hwbig (by positivity)
    have h4 : c / 2 * (2 / c) = 1 := by field_simp
    linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hcoord : Chart.coord (S.e.trans Chart.swap) z = ![S.e.coord z 1, S.e.coord z 0] := by
    rw [Chart.trans_coord, Chart.swap_invPt]
  show _ ∧ _
  rw [hcoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hv1, ?_⟩
  have hdist : dist (v / w ^ ((q' : ℝ) / p')) c < δ := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hn hεδ
  have hfin := hδc hdist
  rw [Real.dist_eq] at hfin
  have hkey : (v / w ^ ((q' : ℝ) / p')) ^ (-(p' : ℝ) / q') = w / v ^ ((p' : ℝ) / q') := by
    rw [Real.div_rpow hv0.le hwl.le, ← Real.rpow_mul hw0.le]
    have h1 : (q' : ℝ) / p' * (-(p' : ℝ) / q') = -1 := by field_simp
    rw [h1, neg_div, Real.rpow_neg hv0.le, Real.rpow_neg hw0.le, Real.rpow_one]
    have hvμ : 0 < v ^ ((p' : ℝ) / q') := Real.rpow_pos_of_pos hv0 _
    field_simp
  rw [hkey] at hfin
  exact hfin.le

/-- Near a positive root of a face polynomial of slope the inverse of an integer at least two,
with rational power, the two switch children cover the neighbourhood. -/
theorem HalfState.near_switch (S : HalfState P) (ρ : ℝ) {p' : ℕ} (hp : 2 ≤ p') {γ : ℚ}
    (hγ : 0 < γ) {i0 : ℕ} {R0 : Polynomial ℚ}
    (hface : facePoly 1 p' (S.e P) = Polynomial.X ^ i0 * Polynomial.expand ℚ p' R0) {r' : ℕ}
    (hr : R0.rootMultiplicity γ = r') (h2 : 2 ≤ r') (hle : p' * r' ≤ S.r) (hev : Even r')
    {c : ℝ} (hc : 0 < c) (hcγ : c ^ p' = (γ : ℝ))
    (hpp : ∃ ρp : ℝ, 0 < ρp ∧ PowerSaving P
      (halfRegion (S.switchChild hp hγ hface hr h2 hle hev).e p' ρp
        (S.switchChild hp hγ hface hr h2 hle hev).w1))
    (hm : ∃ ρm : ℝ, 0 < ρm ∧ PowerSaving P
      (halfRegion (S.switchChildNeg hp hγ hface hr h2 hle hev).e p' ρm
        (S.switchChildNeg hp hγ hface hr h2 hle hev).w1)) :
    ∃ ε : ℝ, 0 < ε ∧ PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ (((1 : ℕ) : ℝ) / p')
        - c| < ε} := by
  obtain ⟨ρp, hρp, hpsp⟩ := hpp
  obtain ⟨ρm, hρm, hpsm⟩ := hm
  obtain ⟨ε, w2, hε, hcov⟩ := S.switchChild_cover hp hγ hface hr h2 hle hev ρp ρm hρp hρm
  refine ⟨min ε c, lt_min hε hc,
    S.powerSaving_near_of_cover ρ (max w2 1) (hpsp.union hpsm) 1 p' c _ ?_⟩
  intro z _ hw hn
  have hw2 : w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ) := (le_max_left _ _).trans hw
  have hw1 : (1 : ℝ) ≤ ((S.e.coord z 1 : ℚ) : ℝ) := (le_max_right _ _).trans hw
  have hw0 : (0 : ℝ) < ((S.e.coord z 1 : ℚ) : ℝ) := by linarith
  rw [Nat.cast_one] at hn
  have hWpos : 0 < ((S.e.coord z 1 : ℚ) : ℝ) ^ ((1 : ℝ) / p') := Real.rpow_pos_of_pos hw0 _
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
  have hεc : min ε c ≤ c := min_le_right _ _
  have hvpos : (0 : ℝ) < ((S.e.coord z 0 : ℚ) : ℝ) := by
    by_contra hneg
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hWpos.le
    linarith
  have hcroot : (γ : ℝ) ^ ((1 : ℝ) / p') = c := by
    rw [← hcγ, one_div]
    exact Real.pow_rpow_inv_natCast hc.le (by omega)
  apply hcov z hw2 (by exact_mod_cast hvpos)
  rw [hcroot]
  exact hn.le.trans (min_le_left _ _)

/-! ### The neighbourhood of a root -/

/-- Each positive root of a face polynomial below the top slope has a neighbourhood with a
power saving, provided all lexicographically smaller half-states have a power saving. -/
theorem HalfState.near_root (hN : NatValued P) (hG : GapFaceStatement P) (S : HalfState P)
    (IH : ∀ S' : HalfState P, (S'.r < S.r ∨ (S'.r ≤ S.r ∧ S'.q < S.q)) →
      ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (halfRegion S'.e S'.q ρ S'.w1))
    (ρ : ℝ) {q' p' : ℕ} (hq' : 0 < q') (hp' : 0 < p') (hcop : Nat.Coprime q' p')
    (hlt : q' < S.q * p') {c : ℝ} (hc : 0 < c)
    (hroot : evalR₁ (facePoly q' p' (S.e P)) c = 0) :
    ∃ ε : ℝ, 0 < ε ∧ PowerSaving P {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε} := by
  have hF : S.e P ≠ 0 := S.eP_ne_zero
  obtain ⟨hev, h2, hle, -, hgap⟩ := S.subface_root_data hN hq' hp' hcop hlt hc hroot
  obtain ⟨hint, -, hk1, i0, R0, B0, hface, -, hR0, hB0, -⟩ :=
    facePoly_root_factor hcop hp' hF hc hroot
  by_cases hpq : p' ≤ q'
  · rw [min_eq_left hpq] at hgap
    by_cases hk : 2 ≤ p' * (minpoly ℚ (c ^ p')).natDegree
    · exact S.near_gap hG ρ hp' hpq hcop hc hroot h2 hk hgap
    · have hpk : p' * (minpoly ℚ (c ^ p')).natDegree ≤ 1 := by omega
      have hp1 : p' = 1 := by
        have := Nat.le_mul_of_pos_right p' hk1
        omega
      subst hp1
      have hk' : (minpoly ℚ (c ^ 1)).natDegree = 1 := by omega
      obtain ⟨c0, hc0⟩ := minpoly.natDegree_eq_one_iff.mp hk'
      have hcc : c = (c0 : ℝ) := by
        rw [pow_one] at hc0
        rw [← hc0]
        simp
      subst hcc
      have hc0pos : 0 < c0 := by exact_mod_cast hc
      rw [rootMultiplicity_facePoly_map_real] at h2 hle
      rw [hk'] at hle
      have hq : q' < S.q := by omega
      have hle' : (facePoly q' 1 (S.e P)).rootMultiplicity c0 ≤ S.r := by omega
      exact S.near_shear ρ hq' hq hc0pos rfl h2
        (IH (S.shearChild hq' hq hc0pos rfl h2) (Or.inr ⟨hle', hq⟩))
        (IH (S.shearChildNeg hq' hq hc0pos rfl h2) (Or.inr ⟨hle', hq⟩))
  · have hqp : q' < p' := not_le.mp hpq
    rw [min_eq_right hqp.le] at hgap
    by_cases hk : 2 ≤ q' * (minpoly ℚ (c ^ p')).natDegree
    · exact S.near_gap_swap hG ρ hq' hp' hqp.le hcop hc hint h2 hk hgap
    · have hqk : q' * (minpoly ℚ (c ^ p')).natDegree ≤ 1 := by omega
      have hq1 : q' = 1 := by
        have := Nat.le_mul_of_pos_right q' hk1
        omega
      subst hq1
      have hk' : (minpoly ℚ (c ^ p')).natDegree = 1 := by omega
      obtain ⟨γ, hγc⟩ := minpoly.natDegree_eq_one_iff.mp hk'
      have hγ' : c ^ p' = (γ : ℝ) := by
        rw [← hγc]
        simp
      have hγpos : 0 < γ := by
        have : (0 : ℝ) < (γ : ℝ) := by rw [← hγ']; positivity
        exact_mod_cast this
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ,
          r' = ((facePoly 1 p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c := ⟨_, rfl⟩
      rw [← hr'] at hev h2 hle hR0
      rw [hk'] at hle
      have hmin : minpoly ℚ (c ^ p') = Polynomial.X - Polynomial.C γ := by
        rw [← hγc]
        exact minpoly.eq_X_sub_C ℝ γ
      have hB0' : B0.eval γ ≠ 0 := by
        intro h0
        apply hB0
        rw [← hγc, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, h0, map_zero]
      have hr : R0.rootMultiplicity γ = r' :=
        rootMultiplicity_eq_of_factor (a := 1) one_ne_zero hB0' (by rw [hR0, hmin]; simp)
      have hp2 : 2 ≤ p' := by omega
      have hle' : p' * r' ≤ S.r := by rw [mul_one] at hle; exact hle
      have hlt' : r' < S.r := by
        have : 2 * r' ≤ p' * r' := Nat.mul_le_mul_right _ hp2
        omega
      exact S.near_switch ρ hp2 hγpos hface hr h2 hle' hev hc hγ'
        (IH (S.switchChild hp2 hγpos hface hr h2 hle' hev) (Or.inl hlt'))
        (IH (S.switchChildNeg hp2 hγpos hface hr h2 hle' hev) (Or.inl hlt'))

/-! ### The induction -/

/-- The induction step: a half-state has a power saving if all lexicographically smaller
half-states do. -/
theorem HalfState.tree_step (hN : NatValued P) (hI : InjOnQuadrant P)
    (hG : GapFaceStatement P) (S : HalfState P)
    (IH : ∀ S' : HalfState P, (S'.r < S.r ∨ (S'.r ≤ S.r ∧ S'.q < S.q)) →
      ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (halfRegion S'.e S'.q ρ S'.w1)) :
    ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (halfRegion S.e S.q ρ S.w1) := by
  obtain ⟨ρ0, hρ0, -, -, hout⟩ := S.powerSaving_outside hN hI
  have hA : ∀ (q' p' : ℕ) (c : ℝ), ∃ ε : ℝ, 0 < ε ∧
      (0 < q' → 0 < p' → Nat.Coprime q' p' → q' < S.q * p' → 0 < c →
        evalR₁ (facePoly q' p' (S.e P)) c = 0 →
        PowerSaving P {z | z ∈ halfRegion S.e S.q ρ0 S.w1 ∧
          |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c|
            < ε}) := by
    intro q' p' c
    by_cases h : 0 < q' ∧ 0 < p' ∧ Nat.Coprime q' p' ∧ q' < S.q * p' ∧ 0 < c ∧
        evalR₁ (facePoly q' p' (S.e P)) c = 0
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨ε, hε, hps⟩ := S.near_root hN hG IH ρ0 h1 h2 h3 h4 h5 h6
      exact ⟨ε, hε, fun _ _ _ _ _ _ => hps⟩
    · exact ⟨1, one_pos, fun h1 h2 h3 h4 h5 h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ h⟩
  choose ε hε hεps using hA
  obtain ⟨V0, w1', -, hw1', hout'⟩ := hout ε hε ρ0 hρ0 le_rfl
  refine ⟨ρ0, hρ0, S.powerSaving_of_near hN hI ε ρ0 V0 w1' hout' ?_⟩
  intro q' p' hq' hp' hcop hlt c hc hroot
  refine (hεps q' p' c hq' hp' hcop hlt hc hroot).mono ?_
  rintro z ⟨hz, hnear⟩
  refine ⟨?_, hnear⟩
  rw [mem_halfRegion] at hz ⊢
  exact ⟨((le_max_left _ _).trans hw1').trans hz.1, hz.2⟩

/-- The tree lemma follows from the gap-face lemma. -/
theorem treeStatement_of_gapFace (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hG : GapFaceStatement P) : TreeStatement P := by
  have key : ∀ r q : ℕ, ∀ S : HalfState P, S.r = r → S.q = q →
      ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (halfRegion S.e S.q ρ S.w1) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
      intro q
      induction q using Nat.strong_induction_on with
      | _ q ihq =>
        intro S hr hq
        apply S.tree_step hN hI hG
        rintro S' (h | ⟨h1, h2⟩)
        · exact ihr S'.r (hr ▸ h) S'.q S' rfl rfl
        · rcases h1.lt_or_eq with h | h
          · exact ihr S'.r (hr ▸ h) S'.q S' rfl rfl
          · exact ihq S'.q (hq ▸ h2) S' (h.trans hr) rfl
  intro S
  exact key S.r S.q S rfl rfl

end FueterPolya

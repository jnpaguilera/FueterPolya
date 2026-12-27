import FueterPolya.Odd.Tree.ChildAlg

/-!
# Child half-states of the Newton-tree induction

Near a positive rational root of a face polynomial of integer slope below the exponent of a
half-state, a shear produces two half-states of smaller exponent.  Near a positive rational root
of a face polynomial whose slope is the inverse of an integer at least two, a swap followed by a
shear produces two half-states of smaller multiplicity.  In both cases the two child regions
cover a neighbourhood of the root.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-! ### Real evaluation along the elementary charts -/

theorem evalR_shear (c : ℚ) (k : ℕ) (G : Poly2) (v w : ℝ) :
    evalR (Chart.shear c k G) v w = evalR G (v + c * w ^ k) w := by
  rw [evalR_apply]
  simp [evalR]

theorem evalR_swap (G : Poly2) (v w : ℝ) : evalR (Chart.swap G) v w = evalR G w v := by
  rw [evalR_apply]
  simp [evalR]

theorem evalR_reflect (G : Poly2) (v w : ℝ) : evalR (Chart.reflect G) v w = evalR G (-v) w := by
  rw [evalR_apply]
  simp [evalR]

theorem mem_halfRegion (e : Chart) (q : ℕ) (ρ w1 : ℝ) (z : ℕ × ℕ) :
    z ∈ halfRegion e q ρ w1 ↔ w1 ≤ ((e.coord z 1 : ℚ) : ℝ) ∧ 0 ≤ e.coord z 0 ∧
      ((e.coord z 0 : ℚ) : ℝ) ≤ ρ * ((e.coord z 1 : ℚ) : ℝ) ^ q :=
  Iff.rfl

variable {P : Poly2}

theorem HalfState.eP_ne_zero (S : HalfState P) : S.e P ≠ 0 := by
  intro h
  have h1 := S.mult
  have h2 := S.one_le_r
  rw [h, facePoly_zero, Polynomial.rootMultiplicity_zero] at h1
  omega

theorem rootMultiplicity_le_natDegree' {R : Polynomial ℚ} (hR : R ≠ 0) (c : ℚ) :
    R.rootMultiplicity c ≤ R.natDegree := by
  have h := Polynomial.natDegree_le_of_dvd (R.pow_rootMultiplicity_dvd c) hR
  rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h

/-! ### The shear children -/

/-- The lower bound for the second coordinate in the shear children. -/
def HalfState.shearW1 (S : HalfState P) (c : ℚ) : ℝ := max (max S.w1 1) (2 * (c : ℝ) / S.κ₀)

theorem HalfState.shear_region (S : HalfState P) {q' : ℕ} (hq : q' < S.q) {c : ℚ} (hc : 0 < c)
    {t w : ℝ} (hw : S.shearW1 c ≤ w) (ht : t ≤ 2 * (c : ℝ) * w ^ q') :
    S.w1 ≤ w ∧ 1 ≤ w ∧ t ≤ S.κ₀ * w ^ S.q := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hκ := S.κ₀_pos
  have h1 : S.w1 ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have h2 : (1 : ℝ) ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have h3 : 2 * (c : ℝ) ≤ S.κ₀ * w := by
    have := (le_max_right _ _).trans hw
    rw [div_le_iff₀ hκ] at this
    linarith
  refine ⟨h1, h2, ?_⟩
  have hw0 : (0 : ℝ) ≤ w ^ q' := by positivity
  have h4 : w ^ q' * w ≤ w ^ S.q := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h2 hq
  calc t ≤ 2 * (c : ℝ) * w ^ q' := ht
    _ ≤ S.κ₀ * w * w ^ q' := mul_le_mul_of_nonneg_right h3 hw0
    _ = S.κ₀ * (w ^ q' * w) := by ring
    _ ≤ S.κ₀ * w ^ S.q := mul_le_mul_of_nonneg_left h4 hκ.le

theorem HalfState.shear_arith (S : HalfState P) {q' : ℕ} (hq1 : 1 ≤ q') (hq : q' < S.q) {c : ℚ}
    {r' : ℕ} (hr : (facePoly q' 1 (S.e P)).rootMultiplicity c = r') :
    q' * r' ≤ wdeg q' 1 (S.e P) ∧ 1 ≤ wdeg q' 1 (S.e P) - q' * r' := by
  have hF := S.eP_ne_zero
  obtain ⟨h1, h2⟩ := subface_bounds hF S.mult S.wdeg_eq (q' := q') (p' := 1) (by omega)
  have h3 : r' ≤ S.r := by
    rw [← hr]
    exact (rootMultiplicity_le_natDegree' (facePoly_ne_zero one_pos hF) c).trans h1
  have h4 : q' * r' ≤ q' * S.r := Nat.mul_le_mul_left _ h3
  have h5 := (S.big (by omega)).2
  omega

/-- The half-state on the side `v ≥ c w ^ q'` of a positive rational root `c` of the face
polynomial of integer slope `q'` below the exponent. -/
def HalfState.shearChild (S : HalfState P) {q' : ℕ} (hq1 : 1 ≤ q') (hq : q' < S.q) {c : ℚ}
    (hc : 0 < c) {r' : ℕ} (hr : (facePoly q' 1 (S.e P)).rootMultiplicity c = r')
    (h2 : 2 ≤ r') : HalfState P where
  e := S.e.trans (Chart.shear c q')
  q := q'
  one_le_q := hq1
  κ₀ := (c : ℝ) / 2
  κ₀_pos := by
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    positivity
  w1 := S.shearW1 c
  maps := by
    intro v w hw hv0 hv
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have h1 : (1 : ℝ) ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
    have hw0 : (0 : ℝ) ≤ w ^ q' := by positivity
    obtain ⟨h3, -, h4⟩ := S.shear_region hq hc hw (t := v + c * w ^ q') (by nlinarith)
    simp only [AlgEquiv.trans_apply, evalR_shear]
    exact S.maps _ w h3 (by nlinarith) h4
  r := r'
  s := wdeg q' 1 (S.e P) - q' * r'
  one_le_r := by omega
  mult := by
    rw [AlgEquiv.trans_apply, rootMultiplicity_facePoly_shear]
    exact hr
  wdeg_eq := by
    rw [AlgEquiv.trans_apply, wdeg_shear]
    have := (S.shear_arith hq1 hq hr).1
    omega
  gap := Or.inl (S.shear_arith hq1 hq hr).2
  big := fun _ => ⟨h2, (S.shear_arith hq1 hq hr).2⟩
  three_le := by
    have := (S.shear_arith hq1 hq hr).2
    omega

/-- The half-state on the side `v ≤ c w ^ q'` of a positive rational root `c` of the face
polynomial of integer slope `q'` below the exponent. -/
def HalfState.shearChildNeg (S : HalfState P) {q' : ℕ} (hq1 : 1 ≤ q') (hq : q' < S.q) {c : ℚ}
    (hc : 0 < c) {r' : ℕ} (hr : (facePoly q' 1 (S.e P)).rootMultiplicity c = r')
    (h2 : 2 ≤ r') : HalfState P where
  e := (S.e.trans (Chart.shear c q')).trans Chart.reflect
  q := q'
  one_le_q := hq1
  κ₀ := (c : ℝ) / 2
  κ₀_pos := by
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    positivity
  w1 := S.shearW1 c
  maps := by
    intro v w hw hv0 hv
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have h1 : (1 : ℝ) ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
    have hw0 : (0 : ℝ) ≤ w ^ q' := by positivity
    obtain ⟨h3, -, h4⟩ := S.shear_region hq hc hw (t := -v + c * w ^ q') (by nlinarith)
    simp only [AlgEquiv.trans_apply, evalR_shear, evalR_reflect]
    exact S.maps _ w h3 (by nlinarith) h4
  r := r'
  s := wdeg q' 1 (S.e P) - q' * r'
  one_le_r := by omega
  mult := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, rootMultiplicity_facePoly_reflect one_pos,
      rootMultiplicity_facePoly_shear]
    exact hr
  wdeg_eq := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, wdeg_reflect one_pos, wdeg_shear]
    have := (S.shear_arith hq1 hq hr).1
    omega
  gap := Or.inl (S.shear_arith hq1 hq hr).2
  big := fun _ => ⟨h2, (S.shear_arith hq1 hq hr).2⟩
  three_le := by
    have := (S.shear_arith hq1 hq hr).2
    omega

section ShearFields

variable (S : HalfState P) {q' : ℕ} (hq1 : 1 ≤ q') (hq : q' < S.q) {c : ℚ}
  (hc : 0 < c) {r' : ℕ} (hr : (facePoly q' 1 (S.e P)).rootMultiplicity c = r') (h2 : 2 ≤ r')

@[simp] theorem HalfState.shearChild_e :
    (S.shearChild hq1 hq hc hr h2).e = S.e.trans (Chart.shear c q') := rfl

@[simp] theorem HalfState.shearChild_q : (S.shearChild hq1 hq hc hr h2).q = q' := rfl

@[simp] theorem HalfState.shearChild_r : (S.shearChild hq1 hq hc hr h2).r = r' := rfl

@[simp] theorem HalfState.shearChild_s :
    (S.shearChild hq1 hq hc hr h2).s = wdeg q' 1 (S.e P) - q' * r' := rfl

@[simp] theorem HalfState.shearChild_w1 :
    (S.shearChild hq1 hq hc hr h2).w1 = S.shearW1 c := rfl

@[simp] theorem HalfState.shearChildNeg_e :
    (S.shearChildNeg hq1 hq hc hr h2).e
      = (S.e.trans (Chart.shear c q')).trans Chart.reflect := rfl

@[simp] theorem HalfState.shearChildNeg_q : (S.shearChildNeg hq1 hq hc hr h2).q = q' := rfl

@[simp] theorem HalfState.shearChildNeg_r : (S.shearChildNeg hq1 hq hc hr h2).r = r' := rfl

@[simp] theorem HalfState.shearChildNeg_s :
    (S.shearChildNeg hq1 hq hc hr h2).s = wdeg q' 1 (S.e P) - q' * r' := rfl

@[simp] theorem HalfState.shearChildNeg_w1 :
    (S.shearChildNeg hq1 hq hc hr h2).w1 = S.shearW1 c := rfl

theorem HalfState.shearChild_coord (z : ℕ × ℕ) :
    (S.shearChild hq1 hq hc hr h2).e.coord z
      = ![S.e.coord z 0 - c * S.e.coord z 1 ^ q', S.e.coord z 1] := by
  rw [HalfState.shearChild_e, Chart.trans_coord, Chart.shear_invPt]

theorem HalfState.shearChildNeg_coord (z : ℕ × ℕ) :
    (S.shearChildNeg hq1 hq hc hr h2).e.coord z
      = ![-(S.e.coord z 0 - c * S.e.coord z 1 ^ q'), S.e.coord z 1] := by
  rw [HalfState.shearChildNeg_e, Chart.trans_coord, Chart.trans_coord, Chart.shear_invPt,
    Chart.reflect_invPt]
  simp

/-- The regions of the two shear children cover a neighbourhood of the curve `v = c w ^ q'`. -/
theorem HalfState.shearChild_cover (ρp ρm : ℝ) (hρp : 0 < ρp) (hρm : 0 < ρm) :
    ∃ ε w2 : ℝ, 0 < ε ∧ ∀ z : ℕ × ℕ, w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ) →
      |((S.e.coord z 0 : ℚ) : ℝ) - (c : ℝ) * ((S.e.coord z 1 : ℚ) : ℝ) ^ q'|
        ≤ ε * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' →
      z ∈ halfRegion (S.shearChild hq1 hq hc hr h2).e q' ρp (S.shearChild hq1 hq hc hr h2).w1 ∪
        halfRegion (S.shearChildNeg hq1 hq hc hr h2).e q' ρm
          (S.shearChildNeg hq1 hq hc hr h2).w1 := by
  refine ⟨min ρp ρm, S.shearW1 c, lt_min hρp hρm, fun z hw habs => ?_⟩
  have hw1 : (1 : ℝ) ≤ ((S.e.coord z 1 : ℚ) : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw0 : (0 : ℝ) ≤ ((S.e.coord z 1 : ℚ) : ℝ) ^ q' := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hp : min ρp ρm * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' ≤ ρp * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
  have hm : min ρp ρm * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' ≤ ρm * ((S.e.coord z 1 : ℚ) : ℝ) ^ q' :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hw0
  by_cases h0 : 0 ≤ S.e.coord z 0 - c * S.e.coord z 1 ^ q'
  · left
    rw [mem_halfRegion, HalfState.shearChild_coord, HalfState.shearChild_w1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hw, h0, ?_⟩
    push_cast
    linarith
  · right
    rw [mem_halfRegion, HalfState.shearChildNeg_coord, HalfState.shearChildNeg_w1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hw, by linarith, ?_⟩
    push_cast
    linarith

end ShearFields

/-! ### The switch children -/

/-- The lower bound for the second coordinate in the switch children. -/
def HalfState.switchW1 (S : HalfState P) (γ : ℚ) : ℝ :=
  max (max 1 (2 * S.w1 / ((γ⁻¹ : ℚ) : ℝ)))
    (max (2 / ((γ⁻¹ : ℚ) : ℝ)) (2 / (S.κ₀ * ((γ⁻¹ : ℚ) : ℝ))))

theorem HalfState.one_le_switchW1 (S : HalfState P) (γ : ℚ) : 1 ≤ S.switchW1 γ :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem HalfState.switch_region (S : HalfState P) {p' : ℕ} (hp : 2 ≤ p') {γ : ℚ} (hγ : 0 < γ)
    {a w : ℝ} (ha : S.switchW1 γ ≤ a) (hw : ((γ⁻¹ : ℚ) : ℝ) / 2 * a ^ p' ≤ w) :
    S.w1 ≤ w ∧ a ≤ S.κ₀ * w ^ S.q := by
  have hcc : (0 : ℝ) < ((γ⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hγ
  set cc : ℝ := ((γ⁻¹ : ℚ) : ℝ) with hccdef
  have hκ := S.κ₀_pos
  have ha1 : (1 : ℝ) ≤ a := (S.one_le_switchW1 γ).trans ha
  have h1 : 2 * S.w1 ≤ a * cc := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
    rwa [div_le_iff₀ hcc] at this
  have h2 : 2 ≤ a * cc := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
    rwa [div_le_iff₀ hcc] at this
  have h3 : 2 ≤ a * (S.κ₀ * cc) := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
    rwa [div_le_iff₀ (mul_pos hκ hcc)] at this
  have hpow2 : a ^ 2 ≤ a ^ p' := pow_le_pow_right₀ ha1 hp
  have hpow1 : a ≤ a ^ 2 := by nlinarith
  have hw' : cc / 2 * a ^ 2 ≤ w := by
    have : cc / 2 * a ^ 2 ≤ cc / 2 * a ^ p' := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    linarith
  have hwa : cc / 2 * a ≤ w := by
    have : cc / 2 * a ≤ cc / 2 * a ^ 2 := mul_le_mul_of_nonneg_left hpow1 (by positivity)
    linarith
  have hw1 : (1 : ℝ) ≤ w := by linarith
  refine ⟨by linarith, ?_⟩
  have hwq : w ≤ w ^ S.q := by
    have := pow_le_pow_right₀ hw1 S.one_le_q
    rwa [pow_one] at this
  have h5 : a ≤ S.κ₀ * (cc / 2 * a ^ 2) := by
    have : a * 2 ≤ a * (a * (S.κ₀ * cc)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  calc a ≤ S.κ₀ * (cc / 2 * a ^ 2) := h5
    _ ≤ S.κ₀ * w := mul_le_mul_of_nonneg_left hw' hκ.le
    _ ≤ S.κ₀ * w ^ S.q := mul_le_mul_of_nonneg_left hwq hκ.le

theorem HalfState.switch_arith (S : HalfState P) {p' : ℕ} (hp : 2 ≤ p') {r' : ℕ}
    (hle : p' * r' ≤ S.r) (hev : Even r') :
    p' * r' ≤ wdeg 1 p' (S.e P) ∧ 1 ≤ wdeg 1 p' (S.e P) - p' * r' := by
  have hF := S.eP_ne_zero
  have hlt : 1 < S.q * p' :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left p' S.one_le_q)
  obtain ⟨-, h2⟩ := subface_bounds hF S.mult S.wdeg_eq (q' := 1) (p' := p') hlt
  rcases S.gap with hs | hodd
  · have : S.s ≤ p' * S.s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hne : S.r ≠ p' * r' := by
      intro h
      rw [h] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (hev.mul_left p')
    omega

section Switch

variable (S : HalfState P) {p' : ℕ} (hp : 2 ≤ p') {γ : ℚ} (hγ : 0 < γ) {i0 : ℕ}
  {R0 : Polynomial ℚ}
  (hface : facePoly 1 p' (S.e P) = Polynomial.X ^ i0 * Polynomial.expand ℚ p' R0) {r' : ℕ}
  (hr : R0.rootMultiplicity γ = r') (h2 : 2 ≤ r') (hle : p' * r' ≤ S.r) (hev : Even r')

/-- The half-state on the side `w ≥ γ⁻¹ v ^ p'` of a positive rational root `γ` of the reduced
face polynomial of slope `1 / p'`, in the coordinates `(w - γ⁻¹ v ^ p', v)`. -/
def HalfState.switchChild : HalfState P where
  e := S.e.trans (Chart.swap.trans (Chart.shear γ⁻¹ p'))
  q := p'
  one_le_q := by omega
  κ₀ := ((γ⁻¹ : ℚ) : ℝ) / 2
  κ₀_pos := by
    have hcc : (0 : ℝ) < ((γ⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hγ
    positivity
  w1 := S.switchW1 γ
  maps := by
    intro v w hw hv0 hv
    have hcc : (0 : ℝ) < ((γ⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hγ
    have hw1 : (1 : ℝ) ≤ w := (S.one_le_switchW1 γ).trans hw
    have hw0 : (0 : ℝ) ≤ w ^ p' := by positivity
    obtain ⟨h3, h4⟩ := S.switch_region hp hγ hw (w := v + ((γ⁻¹ : ℚ) : ℝ) * w ^ p')
      (by nlinarith)
    simp only [AlgEquiv.trans_apply, evalR_shear, evalR_swap]
    exact S.maps w _ h3 (by linarith) h4
  r := r'
  s := wdeg 1 p' (S.e P) - p' * r'
  one_le_r := by omega
  mult := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, rootMultiplicity_facePoly_shear,
      rootMultiplicity_facePoly_swap (by omega) hface hγ.ne']
    exact hr
  wdeg_eq := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, wdeg_shear, wdeg_swap]
    have := (S.switch_arith hp hle hev).1
    omega
  gap := Or.inl (S.switch_arith hp hle hev).2
  big := fun _ => ⟨h2, (S.switch_arith hp hle hev).2⟩
  three_le := by
    have := (S.switch_arith hp hle hev).2
    omega

/-- The half-state on the side `w ≤ γ⁻¹ v ^ p'` of a positive rational root `γ` of the reduced
face polynomial of slope `1 / p'`, in the coordinates `(γ⁻¹ v ^ p' - w, v)`. -/
def HalfState.switchChildNeg : HalfState P where
  e := (S.e.trans (Chart.swap.trans (Chart.shear γ⁻¹ p'))).trans Chart.reflect
  q := p'
  one_le_q := by omega
  κ₀ := ((γ⁻¹ : ℚ) : ℝ) / 2
  κ₀_pos := by
    have hcc : (0 : ℝ) < ((γ⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hγ
    positivity
  w1 := S.switchW1 γ
  maps := by
    intro v w hw hv0 hv
    have hcc : (0 : ℝ) < ((γ⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hγ
    have hw1 : (1 : ℝ) ≤ w := (S.one_le_switchW1 γ).trans hw
    have hw0 : (0 : ℝ) ≤ w ^ p' := by positivity
    obtain ⟨h3, h4⟩ := S.switch_region hp hγ hw (w := -v + ((γ⁻¹ : ℚ) : ℝ) * w ^ p')
      (by nlinarith)
    simp only [AlgEquiv.trans_apply, evalR_shear, evalR_swap, evalR_reflect]
    exact S.maps w _ h3 (by linarith) h4
  r := r'
  s := wdeg 1 p' (S.e P) - p' * r'
  one_le_r := by omega
  mult := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      rootMultiplicity_facePoly_reflect one_pos, rootMultiplicity_facePoly_shear,
      rootMultiplicity_facePoly_swap (by omega) hface hγ.ne']
    exact hr
  wdeg_eq := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      wdeg_reflect one_pos, wdeg_shear, wdeg_swap]
    have := (S.switch_arith hp hle hev).1
    omega
  gap := Or.inl (S.switch_arith hp hle hev).2
  big := fun _ => ⟨h2, (S.switch_arith hp hle hev).2⟩
  three_le := by
    have := (S.switch_arith hp hle hev).2
    omega

@[simp] theorem HalfState.switchChild_e :
    (S.switchChild hp hγ hface hr h2 hle hev).e
      = S.e.trans (Chart.swap.trans (Chart.shear γ⁻¹ p')) := rfl

@[simp] theorem HalfState.switchChild_q : (S.switchChild hp hγ hface hr h2 hle hev).q = p' := rfl

@[simp] theorem HalfState.switchChild_r : (S.switchChild hp hγ hface hr h2 hle hev).r = r' := rfl

@[simp] theorem HalfState.switchChild_s :
    (S.switchChild hp hγ hface hr h2 hle hev).s = wdeg 1 p' (S.e P) - p' * r' := rfl

@[simp] theorem HalfState.switchChild_w1 :
    (S.switchChild hp hγ hface hr h2 hle hev).w1 = S.switchW1 γ := rfl

@[simp] theorem HalfState.switchChildNeg_e :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).e
      = (S.e.trans (Chart.swap.trans (Chart.shear γ⁻¹ p'))).trans Chart.reflect := rfl

@[simp] theorem HalfState.switchChildNeg_q :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).q = p' := rfl

@[simp] theorem HalfState.switchChildNeg_r :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).r = r' := rfl

@[simp] theorem HalfState.switchChildNeg_s :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).s = wdeg 1 p' (S.e P) - p' * r' := rfl

@[simp] theorem HalfState.switchChildNeg_w1 :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).w1 = S.switchW1 γ := rfl

theorem HalfState.switchChild_coord (z : ℕ × ℕ) :
    (S.switchChild hp hγ hface hr h2 hle hev).e.coord z
      = ![S.e.coord z 1 - γ⁻¹ * S.e.coord z 0 ^ p', S.e.coord z 0] := by
  rw [HalfState.switchChild_e, Chart.trans_coord, Chart.trans_invPt, Chart.swap_invPt,
    Chart.shear_invPt]
  simp

theorem HalfState.switchChildNeg_coord (z : ℕ × ℕ) :
    (S.switchChildNeg hp hγ hface hr h2 hle hev).e.coord z
      = ![-(S.e.coord z 1 - γ⁻¹ * S.e.coord z 0 ^ p'), S.e.coord z 0] := by
  rw [HalfState.switchChildNeg_e, Chart.trans_coord, Chart.trans_coord, Chart.trans_invPt,
    Chart.swap_invPt, Chart.shear_invPt, Chart.reflect_invPt]
  simp

/-- The regions of the two switch children cover a neighbourhood of the curve
`v = γ ^ (1 / p') w ^ (1 / p')`. -/
theorem HalfState.switchChild_cover (ρp ρm : ℝ) (hρp : 0 < ρp) (hρm : 0 < ρm) :
    ∃ ε w2 : ℝ, 0 < ε ∧ ∀ z : ℕ × ℕ, w2 ≤ ((S.e.coord z 1 : ℚ) : ℝ) →
      0 < S.e.coord z 0 →
      |((S.e.coord z 0 : ℚ) : ℝ) / ((S.e.coord z 1 : ℚ) : ℝ) ^ ((1 : ℝ) / p')
          - (γ : ℝ) ^ ((1 : ℝ) / p')| ≤ ε →
      z ∈ halfRegion (S.switchChild hp hγ hface hr h2 hle hev).e p' ρp
          (S.switchChild hp hγ hface hr h2 hle hev).w1 ∪
        halfRegion (S.switchChildNeg hp hγ hface hr h2 hle hev).e p' ρm
          (S.switchChildNeg hp hγ hface hr h2 hle hev).w1 := by
  have hp0 : p' ≠ 0 := by omega
  have hγ' : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  set c' : ℝ := (γ : ℝ) ^ ((1 : ℝ) / p') with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos hγ' _
  have hc'pow : c' ^ p' = (γ : ℝ) := by
    rw [hc'def, one_div]
    exact Real.rpow_inv_natCast_pow hγ'.le hp0
  have hρ : 0 < min ρp ρm := lt_min hρp hρm
  have hcont : ContinuousAt (fun t : ℝ => (t ^ p')⁻¹) c' :=
    (continuousAt_id.pow p').inv₀ (by show c' ^ p' ≠ 0; rw [hc'pow]; exact hγ'.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (min ρp ρm) hρ
  set W1 := S.switchW1 γ with hW1
  have hW1' : 1 ≤ W1 := S.one_le_switchW1 γ
  refine ⟨min (δ / 2) (c' / 2), max 1 ((2 * W1 / c') ^ p'),
    lt_min (by positivity) (by positivity), fun z hw hv habs => ?_⟩
  set v : ℝ := ((S.e.coord z 0 : ℚ) : ℝ) with hvdef
  set w : ℝ := ((S.e.coord z 1 : ℚ) : ℝ) with hwdef
  have hv0 : 0 < v := Rat.cast_pos.mpr hv
  have hw1 : 1 ≤ w := (le_max_left _ _).trans hw
  have hw0 : 0 < w := by linarith
  set y : ℝ := w ^ ((1 : ℝ) / p') with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hw0 _
  have hypow : y ^ p' = w := by
    rw [hydef, one_div]
    exact Real.rpow_inv_natCast_pow hw0.le hp0
  have hylow : 2 * W1 / c' ≤ y := by
    by_contra hlt
    rw [not_le] at hlt
    have := pow_lt_pow_left₀ hlt hy0.le hp0
    rw [hypow] at this
    have := (le_max_right _ _).trans hw
    linarith
  set t : ℝ := v / y with htdef
  have hvt : v = t * y := by
    rw [htdef, div_mul_cancel₀ _ hy0.ne']
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hε1 : min (δ / 2) (c' / 2) ≤ δ / 2 := min_le_left _ _
  have hε2 : min (δ / 2) (c' / 2) ≤ c' / 2 := min_le_right _ _
  have ht0 : c' / 2 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hvW : W1 ≤ v := by
    have h1 : c' / 2 * (2 * W1 / c') ≤ t * y :=
      mul_le_mul ht0 hylow (by positivity) htpos.le
    have h2 : c' / 2 * (2 * W1 / c') = W1 := by
      field_simp
    rw [hvt]
    linarith
  have hdist : dist t c' < δ := by
    rw [Real.dist_eq]
    have : |t - c'| ≤ min (δ / 2) (c' / 2) := habs
    linarith
  have hclose := hball hdist
  rw [Real.dist_eq, hc'pow] at hclose
  have htp : 0 < t ^ p' := by positivity
  have hvp : v ^ p' = t ^ p' * w := by
    rw [hvt, mul_pow, hypow]
  have hvp0 : 0 ≤ v ^ p' := by positivity
  have hkey : w - (γ : ℝ)⁻¹ * v ^ p' = v ^ p' * ((t ^ p')⁻¹ - (γ : ℝ)⁻¹) := by
    rw [hvp]
    field_simp
  have hbound : |w - (γ : ℝ)⁻¹ * v ^ p'| ≤ min ρp ρm * v ^ p' := by
    rw [hkey, abs_mul, abs_of_nonneg hvp0, mul_comm]
    exact mul_le_mul_of_nonneg_right hclose.le hvp0
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hbound
  have hρp' : min ρp ρm * v ^ p' ≤ ρp * v ^ p' :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hvp0
  have hρm' : min ρp ρm * v ^ p' ≤ ρm * v ^ p' :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hvp0
  by_cases h0 : 0 ≤ S.e.coord z 1 - γ⁻¹ * S.e.coord z 0 ^ p'
  · left
    rw [mem_halfRegion, HalfState.switchChild_coord, HalfState.switchChild_w1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hvW, h0, ?_⟩
    push_cast
    linarith
  · right
    rw [mem_halfRegion, HalfState.switchChildNeg_coord, HalfState.switchChildNeg_w1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hvW, by linarith, ?_⟩
    push_cast
    linarith

end Switch

end FueterPolya

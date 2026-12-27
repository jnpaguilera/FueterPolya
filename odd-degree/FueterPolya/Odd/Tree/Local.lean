import FueterPolya.Odd.Rows
import FueterPolya.Odd.Outside
import FueterPolya.Odd.Face.Roots

/-!
# Local analysis of a half-state

Nonnegativity of the face polynomials of a half-state below its top slope, the resulting data of
their positive roots, finiteness of the set of such roots, the power-saving count away from the
roots, and the decomposition of the region of a half-state.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {P : Poly2}

/-! ### Basic consequences of the half-state data -/

theorem HalfState.eP_ne_zero (S : HalfState P) : S.e P ≠ 0 := by
  intro h
  have h1 := S.mult
  have h2 := S.one_le_r
  have h3 : facePoly S.q 1 (S.e P) = 0 := by rw [h]; simp [facePoly]
  rw [h3, Polynomial.rootMultiplicity_zero] at h1
  omega

/-- The monomial `v ^ r w ^ s` occurs in the polynomial of a half-state. -/
theorem HalfState.exists_support_rs (S : HalfState P) :
    ∃ m ∈ (S.e P).support, m 0 = S.r ∧ m 1 = S.s := by
  have hR0 : facePoly S.q 1 (S.e P) ≠ 0 := facePoly_ne_zero one_pos S.eP_ne_zero
  have hc : (facePoly S.q 1 (S.e P)).coeff S.r ≠ 0 := by
    have h := S.mult
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree'] at h
    rw [← h]
    exact Polynomial.trailingCoeff_ne_zero.mpr hR0
  obtain ⟨m, hm, h0, hw⟩ := exists_of_facePoly_coeff_ne_zero hc
  refine ⟨m, hm, h0, ?_⟩
  have h := S.wdeg_eq
  rw [h, h0] at hw
  linarith

/-- A point of the region of a half-state with integral image has nonnegative value. -/
theorem HalfState.evalR_nonneg_of_admissible (hN : NatValued P) (S : HalfState P) (v w : ℚ)
    (hw : S.w1 ≤ (w : ℝ)) (hv : 0 ≤ v) (hκ : (v : ℝ) ≤ S.κ₀ * (w : ℝ) ^ S.q)
    (hadm : ∀ k, ∃ n : ℤ, S.e.toPt ![v, w] k = n) :
    0 ≤ evalR (S.e P) (v : ℝ) (w : ℝ) := by
  have hm := S.maps v w hw (by exact_mod_cast hv) hκ
  have hnat : ∀ k, ∃ x : ℕ, S.e.toPt ![v, w] k = x := by
    intro k
    obtain ⟨n, hn⟩ := hadm k
    have h0 : (0 : ℝ) ≤ ((S.e.toPt ![v, w] k : ℚ) : ℝ) := by
      rw [Chart.cast_toPt]
      fin_cases k
      · simpa using hm.1
      · simpa using hm.2
    rw [hn] at h0
    have h0' : (0 : ℤ) ≤ n := by exact_mod_cast h0
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg h0').symm
  obtain ⟨x, hx⟩ := hnat 0
  obtain ⟨y, hy⟩ := hnat 1
  have hpt : S.e.toPt ![v, w] = pt ℚ x y := by
    funext k
    fin_cases k
    · simpa [pt] using hx
    · simpa [pt] using hy
  obtain ⟨n, hn⟩ := hN x y
  rw [← cast_eval_pair, Chart.eval_apply, hpt, hn]
  simp

/-! ### Nonnegativity of the lower face polynomials -/

/-- The face polynomials of a half-state for slopes below the top slope are nonnegative on the
positive half-line. -/
theorem HalfState.facePoly_nonneg (hN : NatValued P) (S : HalfState P) {q' p' : ℕ}
    (hq' : 0 < q') (hp' : 0 < p') (hlt : q' < S.q * p') (z : ℝ) (hz : 0 < z) :
    0 ≤ evalR₁ (facePoly q' p' (S.e P)) z := by
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hF : S.e P ≠ 0 := S.eP_ne_zero
  have hW1 : 1 ≤ wdeg q' p' (S.e P) := by
    have h := (subface_bounds hF S.mult S.wdeg_eq hlt).2
    have h1 := S.one_le_r
    have h2 : 1 ≤ q' * S.r := Nat.mul_pos hq' h1
    omega
  have hcont : Continuous (fun x : ℝ => evalR₁ (facePoly q' p' (S.e P)) x) :=
    Polynomial.continuous_aeval _
  set δ : ℝ := -(evalR₁ (facePoly q' p' (S.e P)) z) with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (δ / 2) (by linarith)
  obtain ⟨K, hK, hscal⟩ := scaling q' p' (S.e P) z
  obtain ⟨D, hD, hper⟩ := S.e.exists_lattice_period
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set a := S.e.coord (0, 0) with ha
  have hadm0 : ∀ k, ∃ n : ℤ, S.e.toPt a k = n := by
    intro k
    rw [ha, Chart.toPt_coord]
    refine ⟨0, ?_⟩
    fin_cases k <;> simp [pt]
  have hmpos : 0 < min η z := lt_min hη hz
  set B : ℝ := 1 + D / min η z + 2 * K / δ + z / S.κ₀ + |S.w1| with hB
  have hB1 : 1 ≤ B := by
    have h1 : 0 ≤ (D : ℝ) / min η z := by positivity
    have h2 : 0 ≤ 2 * K / δ := by positivity
    have h3 : 0 ≤ z / S.κ₀ := div_nonneg hz.le S.κ₀_pos.le
    have h4 := abs_nonneg S.w1
    rw [hB]; linarith
  have hB2 : (D : ℝ) / min η z < B := by
    have h2 : 0 ≤ 2 * K / δ := by positivity
    have h3 : 0 ≤ z / S.κ₀ := div_nonneg hz.le S.κ₀_pos.le
    have h4 := abs_nonneg S.w1
    rw [hB]; linarith
  have hB3 : 2 * K / δ < B := by
    have h1 : 0 ≤ (D : ℝ) / min η z := by positivity
    have h3 : 0 ≤ z / S.κ₀ := div_nonneg hz.le S.κ₀_pos.le
    have h4 := abs_nonneg S.w1
    rw [hB]; linarith
  have hB4 : z / S.κ₀ ≤ B := by
    have h1 : 0 ≤ (D : ℝ) / min η z := by positivity
    have h2 : 0 ≤ 2 * K / δ := by positivity
    have h4 := abs_nonneg S.w1
    rw [hB]; linarith
  have hB5 : |S.w1| ≤ B := by
    have h1 : 0 ≤ (D : ℝ) / min η z := by positivity
    have h2 : 0 ≤ 2 * K / δ := by positivity
    have h3 : 0 ≤ z / S.κ₀ := div_nonneg hz.le S.κ₀_pos.le
    rw [hB]; linarith
  clear_value B
  -- a large second coordinate in the lattice coset
  obtain ⟨n, hn⟩ := exists_nat_ge ((B ^ p' - ((a 1 : ℚ) : ℝ)) / D)
  set wq : ℚ := a 1 + (D : ℚ) * ((n : ℤ) : ℚ) with hwq
  have hwqB : B ^ p' ≤ (wq : ℝ) := by
    rw [div_le_iff₀ hDr] at hn
    rw [hwq]; push_cast; linarith
  have hwq0 : (0 : ℝ) ≤ (wq : ℝ) := le_trans (by positivity) hwqB
  set Y : ℝ := (wq : ℝ) ^ ((p' : ℝ)⁻¹) with hY
  have hYp : Y ^ p' = (wq : ℝ) := Real.rpow_inv_natCast_pow hwq0 hp'.ne'
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hwq0 _
  have hYB : B ≤ Y := by
    by_contra hlt'
    replace hlt' := not_le.mp hlt'
    have := pow_lt_pow_left₀ hlt' hY0 hp'.ne'
    rw [hYp] at this
    linarith
  have hY1 : 1 ≤ Y := le_trans hB1 hYB
  have hYpos : 0 < Y := by linarith
  have hYq : Y ≤ Y ^ q' := le_self_pow₀ hY1 hq'.ne'
  have hYqpos : 0 < Y ^ q' := by positivity
  -- rounding the first coordinate
  set t : ℝ := z * Y ^ q' with ht
  set i : ℤ := ⌊(t - ((a 0 : ℚ) : ℝ)) / D⌋ with hi
  set vq : ℚ := a 0 + (D : ℚ) * (i : ℚ) with hvq
  have hvle : (vq : ℝ) ≤ t := by
    have h := Int.floor_le ((t - ((a 0 : ℚ) : ℝ)) / D)
    rw [le_div_iff₀ hDr] at h
    rw [hvq]; push_cast; linarith
  have hvgt : t - D < (vq : ℝ) := by
    have h := Int.lt_floor_add_one ((t - ((a 0 : ℚ) : ℝ)) / D)
    rw [div_lt_iff₀ hDr] at h
    rw [hvq]; push_cast; linarith
  set z' : ℝ := (vq : ℝ) / Y ^ q' with hz'
  have hvz : z' * Y ^ q' = (vq : ℝ) := by rw [hz']; field_simp
  have hDY : (D : ℝ) / Y ^ q' < min η z := by
    rw [div_lt_iff₀ hYqpos]
    rw [div_lt_iff₀ hmpos] at hB2
    have : B * min η z ≤ Y ^ q' * min η z :=
      mul_le_mul_of_nonneg_right (le_trans hYB hYq) hmpos.le
    linarith [mul_comm (min η z) (Y ^ q')]
  have hz'le : z' ≤ z := by
    rw [hz', div_le_iff₀ hYqpos]; exact hvle
  have hz'gt : z - D / Y ^ q' < z' := by
    rw [hz', lt_div_iff₀ hYqpos]
    have h : (z - D / Y ^ q') * Y ^ q' = t - D := by rw [ht]; field_simp
    linarith
  have hz'pos : 0 < z' := by
    have := min_le_right η z
    linarith
  have hvpos : 0 < (vq : ℝ) := by rw [← hvz]; positivity
  have hdist : dist z' z < η := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left η z
    constructor <;> linarith
  have hRz' : evalR₁ (facePoly q' p' (S.e P)) z' < -(δ / 2) := by
    have h := hηb hdist
    rw [Real.dist_eq, abs_lt] at h
    rw [hδ] at h ⊢
    linarith [h.2]
  -- the point lies in the region
  have hw1 : S.w1 ≤ (wq : ℝ) := by
    rw [← hYp]
    have h1 : Y ≤ Y ^ p' := le_self_pow₀ hY1 hp'.ne'
    have h2 := le_abs_self S.w1
    linarith
  have hκ : (vq : ℝ) ≤ S.κ₀ * (wq : ℝ) ^ S.q := by
    rw [← hYp, ← pow_mul]
    have h1 : z ≤ S.κ₀ * Y := by
      rw [div_le_iff₀ S.κ₀_pos] at hB4
      have := mul_le_mul_of_nonneg_right hYB S.κ₀_pos.le
      linarith [mul_comm S.κ₀ Y]
    have h2 : Y ^ (q' + 1) ≤ Y ^ (p' * S.q) :=
      pow_le_pow_right₀ hY1 (by rw [mul_comm]; omega)
    calc (vq : ℝ) ≤ z * Y ^ q' := hvle
      _ ≤ S.κ₀ * Y * Y ^ q' := mul_le_mul_of_nonneg_right h1 hYqpos.le
      _ = S.κ₀ * Y ^ (q' + 1) := by ring
      _ ≤ S.κ₀ * Y ^ (p' * S.q) := mul_le_mul_of_nonneg_left h2 S.κ₀_pos.le
  have hadm : ∀ k, ∃ m : ℤ, S.e.toPt ![vq, wq] k = m := fun k => hper a hadm0 i n k
  have hnonneg := S.evalR_nonneg_of_admissible hN vq wq hw1
    (by exact_mod_cast hvpos.le) hκ hadm
  have hsc := hscal z' Y (by rw [abs_of_pos hz'pos]; exact hz'le) hY1
  rw [hvz, hYp] at hsc
  have hsc' := (abs_le.mp hsc).2
  obtain ⟨W', hW'⟩ : ∃ W', wdeg q' p' (S.e P) = W' + 1 := ⟨wdeg q' p' (S.e P) - 1, by omega⟩
  rw [hW'] at hsc'
  simp only [Nat.add_sub_cancel] at hsc'
  have hYW : 0 < Y ^ W' := by positivity
  have hKY : K < Y * (δ / 2) := by
    rw [div_lt_iff₀ hδpos] at hB3
    have := mul_le_mul_of_nonneg_right hYB hδpos.le
    linarith
  have hlast : Y * evalR₁ (facePoly q' p' (S.e P)) z' + K < 0 := by
    have := mul_lt_mul_of_pos_left hRz' hYpos
    linarith
  have := mul_neg_of_pos_of_neg hYW hlast
  have hexp : Y ^ (W' + 1) * evalR₁ (facePoly q' p' (S.e P)) z' + K * Y ^ W'
      = Y ^ W' * (Y * evalR₁ (facePoly q' p' (S.e P)) z' + K) := by ring
  linarith

/-! ### Root data of the lower faces -/

/-- Multiplicity, degree and gap data of a positive root of a lower face polynomial. -/
theorem HalfState.subface_root_data (hN : NatValued P) (S : HalfState P) {q' p' : ℕ}
    (hq' : 0 < q') (hp' : 0 < p') (hcop : Nat.Coprime q' p') (hlt : q' < S.q * p') {c : ℝ}
    (hc : 0 < c) (hroot : evalR₁ (facePoly q' p' (S.e P)) c = 0) :
    Even (((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c) ∧
    2 ≤ ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c ∧
    p' * (minpoly ℚ (c ^ p')).natDegree *
        ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c ≤ S.r ∧
    q' * S.r + p' * S.s ≤ wdeg q' p' (S.e P) ∧
    p' * q' * (minpoly ℚ (c ^ p')).natDegree *
        ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + min p' q'
      ≤ wdeg q' p' (S.e P) := by
  have hF : S.e P ≠ 0 := S.eP_ne_zero
  obtain ⟨hdeg, hwd⟩ := subface_bounds hF S.mult S.wdeg_eq hlt
  obtain ⟨-, hr1, -, i0, R0, B0, -, -, -, -, -, -, -, -, -, hle⟩ :=
    facePoly_root_factor hcop hp' hF hc hroot
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).eval x := by
    intro x hx
    rw [← evalR₁_eq_eval_map]
    exact S.facePoly_nonneg hN hq' hp' hlt x hx
  have heven := even_rootMultiplicity_of_nonneg _ hc hnn
  set r' := ((facePoly q' p' (S.e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c with hr'
  set k := (minpoly ℚ (c ^ p')).natDegree with hk
  have h2 : 2 ≤ r' := by
    obtain ⟨j, hj⟩ := heven
    omega
  have hpkr : p' * k * r' ≤ S.r := le_trans hle hdeg
  refine ⟨heven, h2, hpkr, hwd, ?_⟩
  have hprod : p' * q' * k * r' = q' * (p' * k * r') := by ring
  rw [hprod]
  rcases S.gap with hs | hodd
  · have h1 : p' ≤ p' * S.s := Nat.le_mul_of_pos_right p' hs
    have h3 : q' * (p' * k * r') ≤ q' * S.r := Nat.mul_le_mul_left q' hpkr
    have h4 := min_le_left p' q'
    omega
  · have hev : Even (p' * k * r') := heven.mul_left _
    have hne : p' * k * r' ≠ S.r := by
      intro h
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    have h3 : q' * (p' * k * r' + 1) ≤ q' * S.r := Nat.mul_le_mul_left q' (by omega)
    have h4 := min_le_right p' q'
    have h5 : q' * (p' * k * r' + 1) = q' * (p' * k * r') + q' := by ring
    omega

/-! ### Finiteness of the positive face roots -/

/-- The positive roots of the face polynomials for coprime weights form a finite set. -/
theorem exists_finset_face_roots (F : Poly2) (hF : F ≠ 0) :
    ∃ L : Finset (ℕ × ℕ × ℝ), ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' →
      ∀ c : ℝ, 0 < c → evalR₁ (facePoly q' p' F) c = 0 → (q', p', c) ∈ L := by
  classical
  let slope : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → ℕ × ℕ := fun mm =>
    ((mm.2 1 - mm.1 1) / Nat.gcd (mm.2 1 - mm.1 1) (mm.1 0 - mm.2 0),
     (mm.1 0 - mm.2 0) / Nat.gcd (mm.2 1 - mm.1 1) (mm.1 0 - mm.2 0))
  refine ⟨(F.support ×ˢ F.support).biUnion fun mm =>
    (((facePoly (slope mm).1 (slope mm).2 F).map (algebraMap ℚ ℝ)).roots.toFinset.image
      fun c => ((slope mm).1, (slope mm).2, c)), ?_⟩
  intro q' p' hq' hp' hcop c hc hroot
  have hR0 : facePoly q' p' F ≠ 0 := facePoly_ne_zero hp' hF
  have hcard : 1 < (facePoly q' p' F).support.card := by
    by_contra hle
    have hpos : 0 < (facePoly q' p' F).support.card :=
      Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hR0)
    have h1 : (facePoly q' p' F).support.card = 1 := by omega
    obtain ⟨k, x, hx, hfx⟩ := Polynomial.card_support_eq_one.mp h1
    rw [hfx] at hroot
    simp only [evalR₁, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      mul_eq_zero] at hroot
    rcases hroot with h | h
    · exact hx (by simpa using h)
    · exact (pow_ne_zero k hc.ne') h
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hcard
  wlog hlt : i2 < i1 generalizing i1 i2
  · exact this i2 hi2 i1 hi1 (Ne.symm hne) (by omega)
  obtain ⟨m1, hm1, hm10, hm1w⟩ :=
    exists_of_facePoly_coeff_ne_zero (Polynomial.mem_support_iff.mp hi1)
  obtain ⟨m2, hm2, hm20, hm2w⟩ :=
    exists_of_facePoly_coeff_ne_zero (Polynomial.mem_support_iff.mp hi2)
  obtain ⟨a, ha⟩ : ∃ a, m1 0 = m2 0 + a := ⟨m1 0 - m2 0, by omega⟩
  have ha0 : 0 < a := by omega
  have he : q' * m1 0 + p' * m1 1 = q' * m2 0 + p' * m2 1 := by rw [hm1w, hm2w]
  rw [ha] at he
  have hqa : 0 < q' * a := Nat.mul_pos hq' ha0
  have hj : m1 1 ≤ m2 1 := by
    by_contra hcon
    have : p' * m2 1 ≤ p' * m1 1 := Nat.mul_le_mul_left p' (by omega)
    nlinarith
  obtain ⟨b, hb⟩ : ∃ b, m2 1 = m1 1 + b := ⟨m2 1 - m1 1, by omega⟩
  rw [hb] at he
  have hab : q' * a = p' * b := by nlinarith
  have hdvd : p' ∣ a := hcop.symm.dvd_of_dvd_mul_left ⟨b, hab⟩
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  have hbt : b = q' * t := by
    rw [ht] at hab
    have h : p' * (q' * t) = p' * b := by rw [← hab]; ring
    exact (Nat.eq_of_mul_eq_mul_left hp' h).symm
  have hg : Nat.gcd b a = t := by
    rw [hbt, ht, Nat.gcd_mul_right, hcop, one_mul]
  have hs : slope (m1, m2) = (q', p') := by
    have e1 : m2 1 - m1 1 = b := by omega
    have e2 : m1 0 - m2 0 = a := by omega
    simp only [slope, e1, e2, hg]
    rw [Prod.mk.injEq]
    exact ⟨by rw [hbt]; exact Nat.mul_div_cancel _ ht0,
      by rw [ht]; exact Nat.mul_div_cancel _ ht0⟩
  rw [Finset.mem_biUnion]
  refine ⟨(m1, m2), Finset.mem_product.mpr ⟨hm1, hm2⟩, ?_⟩
  rw [hs, Finset.mem_image]
  refine ⟨c, ?_, rfl⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hR0), Polynomial.IsRoot,
    ← evalR₁_eq_eval_map]
  exact hroot

/-- The positive roots of the lower face polynomials of a half-state form a finite set. -/
theorem HalfState.exists_finset_roots (S : HalfState P) :
    ∃ L : Finset (ℕ × ℕ × ℝ), ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' →
      q' < S.q * p' → ∀ c : ℝ, 0 < c → evalR₁ (facePoly q' p' (S.e P)) c = 0 →
      (q', p', c) ∈ L := by
  obtain ⟨L, hL⟩ := exists_finset_face_roots (S.e P) S.eP_ne_zero
  exact ⟨L, fun q' p' hq' hp' hcop _ c hc hroot => hL q' p' hq' hp' hcop c hc hroot⟩

/-! ### The count away from the face roots -/

/-- A nonzero real polynomial has no roots in a small interval `(0, ρ0]`. -/
theorem exists_no_root_near_zero (R : Polynomial ℝ) (hR : R ≠ 0) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ z : ℝ, 0 < z → z ≤ ρ0 → R.eval z ≠ 0 := by
  classical
  set T := R.roots.toFinset.filter (fun x => 0 < x) with hT
  have hmem : ∀ z : ℝ, 0 < z → R.eval z = 0 → z ∈ T := fun z hz h0 =>
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0), hz⟩
  by_cases hne : T.Nonempty
  · refine ⟨T.min' hne / 2, ?_, ?_⟩
    · have := (Finset.mem_filter.mp (T.min'_mem hne)).2
      linarith
    · intro z hz hzle h0
      have h1 := T.min'_le z (hmem z hz h0)
      have h2 := (Finset.mem_filter.mp (T.min'_mem hne)).2
      linarith
  · exact ⟨1, one_pos, fun z hz _ h0 => hne ⟨z, hmem z hz h0⟩⟩

/-- Away from the positive roots of the lower face polynomials, and for `v ≥ V0`, the region of a
half-state has a power-saving count.  The bound `ρ0` on the aperture does not depend on the
neighbourhood sizes `ε`. -/
theorem HalfState.powerSaving_outside (hN : NatValued P) (hI : InjOnQuadrant P)
    (S : HalfState P) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ S.κ₀ ∧ ρ0 ≤ 1 ∧
      ∀ ε : ℕ → ℕ → ℝ → ℝ, (∀ q' p' c, 0 < ε q' p' c) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
      ∃ V0 w1' : ℝ, 1 ≤ V0 ∧ max S.w1 1 ≤ w1' ∧
        PowerSaving P {z | z ∈ halfRegion S.e S.q ρ w1' ∧ V0 ≤ ((S.e.coord z 0 : ℚ) : ℝ) ∧
          ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < S.q * p' → ∀ c : ℝ, 0 < c →
            evalR₁ (facePoly q' p' (S.e P)) c = 0 →
            ε q' p' c ≤ |((S.e.coord z 0 : ℚ) : ℝ) /
              ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c|} := by
  have hF : S.e P ≠ 0 := S.eP_ne_zero
  have hR0 : (facePoly S.q 1 (S.e P)).map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr (facePoly_ne_zero one_pos hF)
  obtain ⟨ρ1, hρ1, hno⟩ := exists_no_root_near_zero _ hR0
  refine ⟨min ρ1 (min S.κ₀ 1), lt_min hρ1 (lt_min S.κ₀_pos one_pos),
    le_trans (min_le_right _ _) (min_le_left _ _),
    le_trans (min_le_right _ _) (min_le_right _ _), ?_⟩
  intro ε hε ρ hρ hρle
  have hρ1' : ρ ≤ ρ1 := le_trans hρle (min_le_left _ _)
  have hρone : ρ ≤ 1 := le_trans hρle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hface : ∀ z : ℝ, 0 < z → z ≤ ρ → evalR₁ (facePoly S.q 1 (S.e P)) z ≠ 0 := by
    intro z hz hzle
    rw [evalR₁_eq_eval_map]
    exact hno z hz (le_trans hzle hρ1')
  obtain ⟨V0, w1, c0, hV0, hw1, hc0, hlow⟩ :=
    exists_lower_bound_outside (S.e P) hF S.q S.one_le_q ρ hρ hface ε hε
  obtain ⟨D, hD, hden⟩ := S.e.exists_den_coord
  have hw1' : (1 : ℝ) ≤ max w1 (max S.w1 1) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨C, κ, hκ, hcard⟩ := card_outside_le S.q S.r S.s S.one_le_q S.one_le_r S.three_le S.big
    D hD c0 V0 (max w1 (max S.w1 1)) hc0 hV0 hw1'
  obtain ⟨m2, hm2, hm2two⟩ := S.exists_support_two_le hN hI
  obtain ⟨mrs, hmrs, hmr, hms⟩ := S.exists_support_rs
  refine ⟨V0, max w1 (max S.w1 1), hV0, le_max_right _ _, C, κ, hκ, ?_⟩
  intro N T hT
  let f : ℕ × ℕ → ℝ × ℝ := fun z => (((S.e.coord z 0 : ℚ) : ℝ), ((S.e.coord z 1 : ℚ) : ℝ))
  have hf : Function.Injective f := by
    intro z z' h
    apply S.e.coord_injective
    funext k
    have h0 : ((S.e.coord z 0 : ℚ) : ℝ) = ((S.e.coord z' 0 : ℚ) : ℝ) := (Prod.ext_iff.mp h).1
    have h1 : ((S.e.coord z 1 : ℚ) : ℝ) = ((S.e.coord z' 1 : ℚ) : ℝ) := (Prod.ext_iff.mp h).2
    fin_cases k
    · exact Rat.cast_injective h0
    · exact Rat.cast_injective h1
  have hmain := hcard N (T.image f) ?_
  · rwa [Finset.card_image_of_injective _ hf] at hmain
  intro y hy
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨⟨hw, hv0, hvρ⟩, hV, hout⟩, hPN⟩ := hT z hzT
  simp only [f]
  set v : ℝ := ((S.e.coord z 0 : ℚ) : ℝ) with hv
  set w : ℝ := ((S.e.coord z 1 : ℚ) : ℝ) with hwdef
  have hww1 : w1 ≤ w := le_trans (le_max_left _ _) hw
  have hw_one : 1 ≤ w := le_trans hw1' hw
  have hv_one : 1 ≤ v := le_trans hV0 hV
  have hval : |evalR (S.e P) v w| ≤ N := by
    obtain ⟨n, hn⟩ := hN z.1 z.2
    have h1 : evalR (S.e P) v w = (n : ℝ) := by
      rw [hv, hwdef, ← cast_eval, Chart.eval_coord, hn]
      simp
    rw [h1, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hn] at hPN
    exact_mod_cast hPN
  have hmono := hlow v w hww1 hV hvρ hout
  refine ⟨?_, ?_, hw, hV, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hden z 0
    refine ⟨n, ?_⟩
    have := congrArg (fun x : ℚ => (x : ℝ)) hn
    simpa using this
  · obtain ⟨n, hn⟩ := hden z 1
    refine ⟨n, ?_⟩
    have := congrArg (fun x : ℚ => (x : ℝ)) hn
    simpa using this
  · have h1 := le_trans (hmono m2 hm2) hval
    have h2 : (1 : ℝ) ≤ v ^ m2 0 := one_le_pow₀ hv_one
    have h3 : w ^ 2 ≤ w ^ m2 1 := pow_le_pow_right₀ hw_one hm2two
    have h4 : 0 ≤ w ^ 2 := by positivity
    have h5 : w ^ 2 ≤ v ^ m2 0 * w ^ m2 1 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hc0.le
    linarith [mul_assoc c0 (v ^ m2 0) (w ^ m2 1)]
  · have h1 := le_trans (hmono mrs hmrs) hval
    rwa [hmr, hms] at h1
  · intro hq
    rw [hq, pow_one] at hvρ
    have : ρ * w ≤ 1 * w := mul_le_mul_of_nonneg_right hρone (by linarith)
    linarith

/-! ### Decomposition of the region -/

/-- The part of the region of a half-state with bounded second coordinate is finite. -/
theorem HalfState.finite_strip (S : HalfState P) (ρ w1' : ℝ) :
    {z | z ∈ halfRegion S.e S.q ρ S.w1 ∧ ((S.e.coord z 1 : ℚ) : ℝ) < w1'}.Finite := by
  obtain ⟨D, hD, hden⟩ := S.e.exists_den_coord
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) ≤ D := by positivity
  set B : ℝ := max |S.w1| |w1'| with hB
  set M : ℤ := ⌈(D : ℝ) * (B + |ρ| * B ^ S.q)⌉ with hM
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  let f : ℕ × ℕ → ℤ × ℤ := fun z => (⌊(D : ℚ) * S.e.coord z 0⌋, ⌊(D : ℚ) * S.e.coord z 1⌋)
  have hfl : ∀ z i, ((⌊(D : ℚ) * S.e.coord z i⌋ : ℤ) : ℚ) = (D : ℚ) * S.e.coord z i := by
    intro z i
    obtain ⟨n, hn⟩ := hden z i
    rw [hn, Int.floor_intCast]
  have hf : Function.Injective f := by
    intro z z' h
    apply S.e.coord_injective
    funext k
    have h0 := (Prod.ext_iff.mp h).1
    have h1 := (Prod.ext_iff.mp h).2
    simp only [f] at h0 h1
    have key : ∀ i, ⌊(D : ℚ) * S.e.coord z i⌋ = ⌊(D : ℚ) * S.e.coord z' i⌋ →
        S.e.coord z i = S.e.coord z' i := by
      intro i hi
      have := congrArg (fun n : ℤ => (n : ℚ)) hi
      simp only [hfl] at this
      exact mul_left_cancel₀ hDq this
    fin_cases k
    · exact key 0 h0
    · exact key 1 h1
  have hfin : ((Set.Icc (-M) M) ×ˢ (Set.Icc (-M) M) : Set (ℤ × ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hfin.preimage hf.injOn).subset ?_
  rintro z ⟨⟨hw, hv0, hvρ⟩, hwlt⟩
  set v : ℝ := ((S.e.coord z 0 : ℚ) : ℝ) with hv
  set w : ℝ := ((S.e.coord z 1 : ℚ) : ℝ) with hwdef
  have hwB : |w| ≤ B := by
    rw [abs_le]
    constructor
    · have := neg_abs_le S.w1
      have := le_max_left |S.w1| |w1'|
      linarith
    · have := le_abs_self w1'
      have := le_max_right |S.w1| |w1'|
      linarith
  have hv0' : 0 ≤ v := by rw [hv]; exact_mod_cast hv0
  have hvB : |v| ≤ |ρ| * B ^ S.q := by
    rw [abs_of_nonneg hv0']
    calc v ≤ ρ * w ^ S.q := hvρ
      _ ≤ |ρ * w ^ S.q| := le_abs_self _
      _ = |ρ| * |w| ^ S.q := by rw [abs_mul, abs_pow]
      _ ≤ |ρ| * B ^ S.q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwB _) (abs_nonneg _)
  have hpowB : 0 ≤ |ρ| * B ^ S.q := by positivity
  have hbound : ∀ x : ℝ, |x| ≤ B + |ρ| * B ^ S.q → ∀ n : ℤ, (n : ℝ) = (D : ℝ) * x →
      n ∈ Set.Icc (-M) M := by
    intro x hx n hn
    have h1 : |(n : ℝ)| ≤ (D : ℝ) * (B + |ρ| * B ^ S.q) := by
      rw [hn, abs_mul, abs_of_nonneg hDr]
      exact mul_le_mul_of_nonneg_left hx hDr
    have h2 : (D : ℝ) * (B + |ρ| * B ^ S.q) ≤ (M : ℝ) := Int.le_ceil _
    have h3 := abs_le.mp (le_trans h1 h2)
    constructor
    · have : ((-M : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; exact h3.1
      exact_mod_cast this
    · exact_mod_cast h3.2
  have hcast : ∀ i, ((⌊(D : ℚ) * S.e.coord z i⌋ : ℤ) : ℝ)
      = (D : ℝ) * ((S.e.coord z i : ℚ) : ℝ) := by
    intro i
    have := congrArg (fun x : ℚ => (x : ℝ)) (hfl z i)
    simpa using this
  refine Set.mem_preimage.mpr (Set.mem_prod.mpr ⟨?_, ?_⟩)
  · exact hbound v (by linarith) _ (hcast 0)
  · exact hbound w (by linarith) _ (hcast 1)

/-- The region of a half-state is covered by a finite strip, finitely many rows, the set away
from the face roots, and the neighbourhoods of the finitely many positive face roots: if each
neighbourhood has a power-saving count, so does the whole region. -/
theorem HalfState.powerSaving_of_near (hN : NatValued P) (hI : InjOnQuadrant P)
    (S : HalfState P) (ε : ℕ → ℕ → ℝ → ℝ) (ρ V0 w1' : ℝ)
    (hout : PowerSaving P {z | z ∈ halfRegion S.e S.q ρ w1' ∧
      V0 ≤ ((S.e.coord z 0 : ℚ) : ℝ) ∧
      ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < S.q * p' → ∀ c : ℝ, 0 < c →
        evalR₁ (facePoly q' p' (S.e P)) c = 0 →
        ε q' p' c ≤ |((S.e.coord z 0 : ℚ) : ℝ) /
          ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c|})
    (hnear : ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < S.q * p' →
      ∀ c : ℝ, 0 < c → evalR₁ (facePoly q' p' (S.e P)) c = 0 →
      PowerSaving P {z | z ∈ halfRegion S.e S.q ρ w1' ∧
        |((S.e.coord z 0 : ℚ) : ℝ) /
          ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c| < ε q' p' c}) :
    PowerSaving P (halfRegion S.e S.q ρ S.w1) := by
  classical
  obtain ⟨L, hL⟩ := S.exists_finset_roots
  let Reg : ℕ × ℕ × ℝ → Set (ℕ × ℕ) := fun t =>
    {z | (0 < t.1 ∧ 0 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 < S.q * t.2.1 ∧ 0 < t.2.2 ∧
        evalR₁ (facePoly t.1 t.2.1 (S.e P)) t.2.2 = 0) ∧
      z ∈ halfRegion S.e S.q ρ w1' ∧
      |((S.e.coord z 0 : ℚ) : ℝ) /
        ((S.e.coord z 1 : ℚ) : ℝ) ^ ((t.1 : ℝ) / t.2.1) - t.2.2| < ε t.1 t.2.1 t.2.2}
  have hReg : ∀ t ∈ L, PowerSaving P (Reg t) := by
    rintro ⟨q', p', c⟩ -
    by_cases hcond : 0 < q' ∧ 0 < p' ∧ Nat.Coprime q' p' ∧ q' < S.q * p' ∧ 0 < c ∧
        evalR₁ (facePoly q' p' (S.e P)) c = 0
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcond
      exact (hnear q' p' h1 h2 h3 h4 c h5 h6).mono fun z hz => hz.2
    · exact PowerSaving.empty.mono fun z hz => (hcond hz.1).elim
  have hunion := (((PowerSaving.of_finite (P := P) (S.finite_strip ρ w1')).union
    (S.powerSaving_rows hN hI V0)).union hout).union (PowerSaving.biUnion L Reg hReg)
  refine hunion.mono ?_
  intro z hz
  obtain ⟨hw, hv0, hvρ⟩ := hz
  by_cases hstrip : ((S.e.coord z 1 : ℚ) : ℝ) < w1'
  · exact Or.inl (Or.inl (Or.inl ⟨⟨hw, hv0, hvρ⟩, hstrip⟩))
  have hw' : w1' ≤ ((S.e.coord z 1 : ℚ) : ℝ) := not_lt.mp hstrip
  by_cases hrow : ((S.e.coord z 0 : ℚ) : ℝ) ≤ V0
  · exact Or.inl (Or.inl (Or.inr ⟨hv0, hrow, hw⟩))
  have hV : V0 ≤ ((S.e.coord z 0 : ℚ) : ℝ) := (not_le.mp hrow).le
  by_cases hall : ∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < S.q * p' →
      ∀ c : ℝ, 0 < c → evalR₁ (facePoly q' p' (S.e P)) c = 0 →
      ε q' p' c ≤ |((S.e.coord z 0 : ℚ) : ℝ) /
        ((S.e.coord z 1 : ℚ) : ℝ) ^ ((q' : ℝ) / p') - c|
  · exact Or.inl (Or.inr ⟨⟨hw', hv0, hvρ⟩, hV, hall⟩)
  · right
    simp only [not_forall, not_le] at hall
    obtain ⟨q', p', h1, h2, h3, h4, c, h5, h6, h7⟩ := hall
    exact Set.mem_iUnion₂.mpr ⟨(q', p', c), hL q' p' h1 h2 h3 h4 c h5 h6,
      ⟨h1, h2, h3, h4, h5, h6⟩, ⟨hw', hv0, hvρ⟩, h7⟩

end FueterPolya

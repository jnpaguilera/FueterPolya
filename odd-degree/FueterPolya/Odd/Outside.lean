import FueterPolya.Odd.State

/-!
# Lower bound away from the weighted faces

Outside fixed neighbourhoods of the positive roots of the face polynomials, a bivariate polynomial
dominates each of its monomials on a region `V0 ≤ v ≤ ρ w ^ q`, `w1 ≤ w`.  A counting consequence
for points with bounded denominators is included.
-/

noncomputable section

namespace FueterPolya

open Filter Topology MvPolynomial

private theorem evalR_eq_sum (F : Poly2) (v w : ℝ) :
    evalR F v w = ∑ m ∈ F.support, (F.coeff m : ℝ) * (v ^ m 0 * w ^ m 1) := by
  simp [evalR, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

private theorem evalR₁_facePoly (q p : ℕ) (F : Poly2) (c : ℝ) :
    evalR₁ (facePoly q p F) c = ∑ m ∈ F.support, (F.coeff m : ℝ) *
      (if q * m 0 + p * m 1 = wdeg q p F then c ^ m 0 else 0) := by
  simp only [evalR₁, facePoly, map_sum, Polynomial.aeval_monomial]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- Along an ultrafilter on which the polynomial is negligible against its largest monomial, two
distinct monomials are comparable. -/
private theorem exists_two_monomials (F : Poly2) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) (v w : ℕ → ℝ) (hv : ∀ n, 0 < v n) (hw : ∀ n, 0 < w n)
    (hfail : ∀ n, ∃ m ∈ F.support,
      |evalR F (v n) (w n)| < 1 / ((n : ℝ) + 1) * (v n ^ m 0 * w n ^ m 1)) :
    ∃ m1 ∈ F.support, ∃ m2 ∈ F.support, m1 ≠ m2 ∧ ∃ l : ℝ, 0 < l ∧
      Tendsto (fun n => (v n ^ m2 0 * w n ^ m2 1) / (v n ^ m1 0 * w n ^ m1 1)) U (𝓝 l) := by
  classical
  set mono : (Fin 2 →₀ ℕ) → ℕ → ℝ := fun m n => v n ^ m 0 * w n ^ m 1 with hmono
  have hpos : ∀ m n, 0 < mono m n := fun m n => mul_pos (pow_pos (hv n) _) (pow_pos (hw n) _)
  have hmax : ∀ n, ∃ m1 ∈ F.support, ∀ m ∈ F.support, mono m n ≤ mono m1 n := by
    intro n
    obtain ⟨m, hm, -⟩ := hfail n
    exact Finset.exists_max_image F.support (fun m => mono m n) ⟨m, hm⟩
  have hpig : ∃ m1 ∈ F.support, ∀ᶠ n in (U : Filter ℕ), ∀ m ∈ F.support,
      mono m n ≤ mono m1 n := by
    by_contra h
    have h' : ∀ m1 ∈ F.support, ∀ᶠ n in (U : Filter ℕ),
        ¬ ∀ m ∈ F.support, mono m n ≤ mono m1 n :=
      fun m1 hm1 => Ultrafilter.eventually_not.mpr (fun hh => h ⟨m1, hm1, hh⟩)
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset F.support).mpr h').exists
    obtain ⟨m1, hm1, hm⟩ := hmax n
    exact hn m1 hm1 hm
  obtain ⟨m1, hm1, hm1max⟩ := hpig
  have hlim : ∀ m ∈ F.support, ∃ l : ℝ, 0 ≤ l ∧
      Tendsto (fun n => mono m n / mono m1 n) U (𝓝 l) := by
    intro m hm
    have hmem : ((U.map (fun n => mono m n / mono m1 n) : Ultrafilter ℝ) : Filter ℝ) ≤
        𝓟 (Set.Icc 0 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hm1max] with n hn
      exact ⟨(div_pos (hpos _ _) (hpos _ _)).le, (div_le_one (hpos _ _)).mpr (hn m hm)⟩
    obtain ⟨l, hl, hle⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
    exact ⟨l, hl.1, hle⟩
  choose! l hl0 hl using hlim
  have hsum : Tendsto (fun n => ∑ m ∈ F.support, (F.coeff m : ℝ) * (mono m n / mono m1 n)) U
      (𝓝 (∑ m ∈ F.support, (F.coeff m : ℝ) * l m)) :=
    tendsto_finsetSum _ fun m hm => (hl m hm).const_mul _
  have hzero : Tendsto (fun n => ∑ m ∈ F.support, (F.coeff m : ℝ) * (mono m n / mono m1 n)) U
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU)
    filter_upwards [hm1max] with n hn
    obtain ⟨m', hm', hlt⟩ := hfail n
    have h1 : ∑ m ∈ F.support, (F.coeff m : ℝ) * (mono m n / mono m1 n) =
        evalR F (v n) (w n) / mono m1 n := by
      rw [evalR_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => (mul_div_assoc _ _ _).symm
    rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos (hpos m1 n), div_le_iff₀ (hpos m1 n)]
    refine hlt.le.trans ?_
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (hn m' hm') this
  have hsum0 : ∑ m ∈ F.support, (F.coeff m : ℝ) * l m = 0 := tendsto_nhds_unique hsum hzero
  have hl1 : l m1 = 1 := by
    refine tendsto_nhds_unique (hl m1 hm1) ?_
    have : (fun n => mono m1 n / mono m1 n) = fun _ => (1 : ℝ) :=
      funext fun n => div_self (hpos m1 n).ne'
    rw [this]
    exact tendsto_const_nhds
  by_contra hno
  have hall : ∀ m ∈ F.support, m ≠ m1 → (F.coeff m : ℝ) * l m = 0 := by
    intro m hm hne
    have : l m = 0 := by
      by_contra h0
      exact hno ⟨m1, hm1, m, hm, hne.symm, l m, lt_of_le_of_ne (hl0 m hm) (Ne.symm h0), hl m hm⟩
    rw [this, mul_zero]
  rw [Finset.sum_eq_single_of_mem m1 hm1 hall, hl1, mul_one] at hsum0
  exact (MvPolynomial.mem_support_iff.mp hm1) (by exact_mod_cast hsum0)

private theorem tendsto_atTop_comb (U : Filter ℕ) (x y : ℕ → ℝ) (hx : Tendsto x U atTop)
    (hy : Tendsto y U atTop) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    Tendsto (fun n => α * x n + β * y n) U atTop := by
  have hmin : Tendsto (fun n => min (x n) (y n)) U atTop :=
    tendsto_atTop.mpr fun b =>
      ((tendsto_atTop.mp hx b).and (tendsto_atTop.mp hy b)).mono fun n hn => le_min hn.1 hn.2
  refine tendsto_atTop_mono (fun n => ?_) (hmin.const_mul_atTop hαβ)
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (x n) (y n)) hα
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (x n) (y n)) hβ
  linarith

private theorem slope_nat (U : Filter ℕ) [U.NeBot] (x y : ℕ → ℝ)
    (hy : Tendsto y U atTop) (q : ℕ) (κ : ℝ) (hreg : ∀ n, x n ≤ κ + q * y n)
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (t : ℝ)
    (ht : Tendsto (fun n => (A : ℝ) * x n - (B : ℝ) * y n) U (𝓝 t)) :
    ∃ q' p' : ℕ, 0 < q' ∧ 0 < p' ∧ Nat.Coprime q' p' ∧ q' ≤ q * p' ∧ ∃ t' : ℝ,
      Tendsto (fun n => x n - ((q' : ℝ) / p') * y n) U (𝓝 t') := by
  obtain ⟨p', q', hcop, hA', hB'⟩ := Nat.exists_coprime A B
  set g := Nat.gcd A B with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hp' : 0 < p' := by
    rcases Nat.eq_zero_or_pos p' with h | h
    · rw [h, zero_mul] at hA'; omega
    · exact h
  have hq' : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with h | h
    · rw [h, zero_mul] at hB'; omega
    · exact h
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hpr : (0 : ℝ) < p' := by exact_mod_cast hp'
  have hlim : Tendsto (fun n => x n - ((q' : ℝ) / p') * y n) U (𝓝 (t / A)) := by
    have h := ht.div_const (A : ℝ)
    refine h.congr fun n => ?_
    have hAc : (A : ℝ) = p' * g := by exact_mod_cast hA'
    have hBc : (B : ℝ) = q' * g := by exact_mod_cast hB'
    rw [hAc, hBc]
    field_simp
  refine ⟨q', p', hq', hp', hcop.symm, ?_, t / A, hlim⟩
  by_contra hlt
  have hlt' : q * p' < q' := lt_of_not_ge hlt
  have hδ : (0 : ℝ) < (q' : ℝ) / p' - q := by
    rw [sub_pos, lt_div_iff₀ hpr]
    exact_mod_cast hlt'
  have h1 : Tendsto (fun n => ((q' : ℝ) / p' - q) * y n) U atTop := hy.const_mul_atTop hδ
  have h2 : Tendsto (fun n => κ - (x n - ((q' : ℝ) / p') * y n)) U atTop :=
    tendsto_atTop_mono (fun n => by have := hreg n; linarith) h1
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ (hlim.const_sub κ)

private theorem slope_of_two (U : Filter ℕ) [U.NeBot] (x y : ℕ → ℝ) (hx : Tendsto x U atTop)
    (hy : Tendsto y U atTop) (q : ℕ) (κ : ℝ) (hreg : ∀ n, x n ≤ κ + q * y n)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (t : ℝ)
    (ht : Tendsto (fun n => (a : ℝ) * x n + (b : ℝ) * y n) U (𝓝 t)) :
    ∃ q' p' : ℕ, 0 < q' ∧ 0 < p' ∧ Nat.Coprime q' p' ∧ q' ≤ q * p' ∧ ∃ t' : ℝ,
      Tendsto (fun n => x n - ((q' : ℝ) / p') * y n) U (𝓝 t') := by
  by_cases h1 : 0 ≤ a ∧ 0 ≤ b
  · exfalso
    have hpos : (0 : ℝ) < (a : ℝ) + b := by
      have : 0 < a + b := by omega
      exact_mod_cast this
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_comb U x y hx hy a b (by exact_mod_cast h1.1) (by exact_mod_cast h1.2) hpos)
      _ ht
  by_cases h2 : a ≤ 0 ∧ b ≤ 0
  · exfalso
    have hpos : (0 : ℝ) < -(a : ℝ) + -(b : ℝ) := by
      have : 0 < -a + -b := by omega
      exact_mod_cast this
    have ha : (0 : ℝ) ≤ -(a : ℝ) := by
      have : 0 ≤ -a := by omega
      exact_mod_cast this
    have hb : (0 : ℝ) ≤ -(b : ℝ) := by
      have : 0 ≤ -b := by omega
      exact_mod_cast this
    refine not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_comb U x y hx hy _ _ ha hb hpos) (-t) ?_
    refine ht.neg.congr fun n => ?_
    ring
  by_cases h3 : 0 < a
  · have hb : b < 0 := by omega
    refine slope_nat U x y hy q κ hreg a.toNat (-b).toNat (by omega) (by omega) t ?_
    refine ht.congr fun n => ?_
    have e1 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h3.le
      exact_mod_cast this
    have e2 : (((-b).toNat : ℕ) : ℝ) = -(b : ℝ) := by
      have : (((-b).toNat : ℕ) : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e1, e2]
    ring
  · have ha : a < 0 := by omega
    have hb : 0 < b := by omega
    refine slope_nat U x y hy q κ hreg (-a).toNat b.toNat (by omega) (by omega) (-t) ?_
    refine ht.neg.congr fun n => ?_
    have e1 : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
      have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have e2 : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
      have : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
      exact_mod_cast this
    rw [e1, e2]
    ring

/-- If `v / w ^ (q' / p')` converges to `c` along a filter on which the polynomial is negligible
against its monomials, then `c` is a root of the face polynomial for the weights `(q', p')`. -/
private theorem face_limit (F : Poly2) (U : Filter ℕ) [U.NeBot] (hU : U ≤ atTop)
    (v w : ℕ → ℝ) (hv : ∀ n, 0 < v n) (hw : ∀ n, 0 < w n) (hwt : Tendsto w U atTop)
    (q' p' : ℕ) (hp' : 0 < p') (c : ℝ)
    (hc : Tendsto (fun n => v n / w n ^ ((q' : ℝ) / p')) U (𝓝 c))
    (hfail : ∀ n, ∃ m ∈ F.support,
      |evalR F (v n) (w n)| < 1 / ((n : ℝ) + 1) * (v n ^ m 0 * w n ^ m 1)) :
    evalR₁ (facePoly q' p' F) c = 0 := by
  classical
  have hpr : (0 : ℝ) < p' := by exact_mod_cast hp'
  set W := wdeg q' p' F with hW
  set E : ℝ := (W : ℝ) / p' with hE
  have key : ∀ (m : Fin 2 →₀ ℕ) (n : ℕ), v n ^ m 0 * w n ^ m 1 / w n ^ E =
      (v n / w n ^ ((q' : ℝ) / p')) ^ m 0 *
        w n ^ ((((q' * m 0 + p' * m 1 : ℕ) : ℝ) - W) / p') := by
    intro m n
    have hwn := hw n
    have e1 : (((q' * m 0 + p' * m 1 : ℕ) : ℝ) - W) / p' =
        ((q' : ℝ) / p') * (m 0 : ℕ) + (m 1 : ℕ) - E := by
      simp only [hE]
      push_cast
      field_simp
    have hpos1 : 0 < w n ^ ((q' : ℝ) / p') := Real.rpow_pos_of_pos hwn _
    have hpos2 : 0 < w n ^ E := Real.rpow_pos_of_pos hwn _
    rw [e1, Real.rpow_sub hwn, Real.rpow_add hwn, Real.rpow_mul hwn.le, Real.rpow_natCast,
      Real.rpow_natCast, div_pow]
    field_simp
  have hmlim : ∀ m ∈ F.support, Tendsto (fun n => v n ^ m 0 * w n ^ m 1 / w n ^ E) U
      (𝓝 (if q' * m 0 + p' * m 1 = W then c ^ m 0 else 0)) := by
    intro m hm
    rw [show (fun n => v n ^ m 0 * w n ^ m 1 / w n ^ E) = fun n =>
      (v n / w n ^ ((q' : ℝ) / p')) ^ m 0 *
        w n ^ ((((q' * m 0 + p' * m 1 : ℕ) : ℝ) - W) / p') from funext (key m)]
    split_ifs with h
    · rw [h]
      simpa using hc.pow (m 0)
    · have hlt : q' * m 0 + p' * m 1 < W :=
        lt_of_le_of_ne (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => q' * m 0 + p' * m 1) hm) h
      have hδ : (0 : ℝ) < ((W : ℝ) - ((q' * m 0 + p' * m 1 : ℕ) : ℝ)) / p' :=
        div_pos (sub_pos.mpr (by exact_mod_cast hlt)) hpr
      have h0 := (hc.pow (m 0)).mul ((tendsto_rpow_neg_atTop hδ).comp hwt)
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_
      simp only [Function.comp_apply]
      congr 2
      ring
  have hsum : Tendsto (fun n => evalR F (v n) (w n) / w n ^ E) U
      (𝓝 (evalR₁ (facePoly q' p' F) c)) := by
    rw [evalR₁_facePoly]
    have h := tendsto_finsetSum F.support fun m hm => (hmlim m hm).const_mul (F.coeff m : ℝ)
    refine h.congr fun n => ?_
    rw [evalR_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => (mul_div_assoc _ _ _).symm
  have hbound : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) *
      ∑ m ∈ F.support, v n ^ m 0 * w n ^ m 1 / w n ^ E) U (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU).mul
      (tendsto_finsetSum F.support fun m hm => hmlim m hm)
    rwa [zero_mul] at h
  have hzero : Tendsto (fun n => evalR F (v n) (w n) / w n ^ E) U (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hbound
    obtain ⟨m', hm', hlt⟩ := hfail n
    have hpos2 : 0 < w n ^ E := Real.rpow_pos_of_pos (hw n) _
    have hn1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos2, div_le_iff₀ hpos2, mul_assoc,
      Finset.sum_mul]
    refine hlt.le.trans (mul_le_mul_of_nonneg_left ?_ hn1)
    have hterm : ∀ m ∈ F.support,
        0 ≤ v n ^ m 0 * w n ^ m 1 / w n ^ E * w n ^ E := by
      intro m _
      rw [div_mul_cancel₀ _ hpos2.ne']
      exact mul_nonneg (pow_pos (hv n) _).le (pow_pos (hw n) _).le
    exact (le_of_eq (div_mul_cancel₀ _ hpos2.ne').symm).trans
      (Finset.single_le_sum hterm hm')
  exact tendsto_nhds_unique hsum hzero

/-- Outside fixed neighbourhoods of the positive roots of the face polynomials of slope less than
`q`, the polynomial `F` dominates each of its monomials on the region `V0 ≤ v ≤ ρ0 * w ^ q`,
`w1 ≤ w`, provided the face polynomial of slope `q` has no root in `(0, ρ0]`. -/
theorem exists_lower_bound_outside (F : Poly2) (_hF : F ≠ 0) (q : ℕ) (_hq : 1 ≤ q) (ρ0 : ℝ)
    (hρ0 : 0 < ρ0)
    (hface : ∀ z : ℝ, 0 < z → z ≤ ρ0 → evalR₁ (facePoly q 1 F) z ≠ 0)
    (ε : ℕ → ℕ → ℝ → ℝ) (hε : ∀ q' p' c, 0 < ε q' p' c) :
    ∃ V0 w1 c0 : ℝ, 1 ≤ V0 ∧ 1 ≤ w1 ∧ 0 < c0 ∧ ∀ v w : ℝ, w1 ≤ w → V0 ≤ v → v ≤ ρ0 * w ^ q →
      (∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < q * p' → ∀ c : ℝ, 0 < c →
        evalR₁ (facePoly q' p' F) c = 0 → ε q' p' c ≤ |v / w ^ ((q' : ℝ) / p') - c|) →
      ∀ m ∈ F.support, c0 * v ^ m 0 * w ^ m 1 ≤ |evalR F v w| := by
  classical
  by_contra hcon
  have hseq : ∀ n : ℕ, ∃ v w : ℝ, (n : ℝ) + 1 ≤ w ∧ (n : ℝ) + 1 ≤ v ∧ v ≤ ρ0 * w ^ q ∧
      (∀ q' p' : ℕ, 0 < q' → 0 < p' → Nat.Coprime q' p' → q' < q * p' → ∀ c : ℝ, 0 < c →
        evalR₁ (facePoly q' p' F) c = 0 → ε q' p' c ≤ |v / w ^ ((q' : ℝ) / p') - c|) ∧
      ∃ m ∈ F.support, |evalR F v w| < 1 / ((n : ℝ) + 1) * (v ^ m 0 * w ^ m 1) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨n + 1, n + 1, 1 / ((n : ℝ) + 1), by simp, by simp, by positivity,
      fun v w hw hv hreg hstar m hm => ?_⟩
    by_contra hlt
    refine hn ⟨v, w, hw, hv, hreg, hstar, m, hm, ?_⟩
    rw [← mul_assoc]
    exact lt_of_not_ge hlt
  choose v w hw hv hreg hstar hfail using hseq
  have hvpos : ∀ n, 0 < v n := fun n => lt_of_lt_of_le (by positivity) (hv n)
  have hwpos : ∀ n, 0 < w n := fun n => lt_of_lt_of_le (by positivity) (hw n)
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ with hUdef
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have hvt : Tendsto v U atTop :=
    (tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hv n))
      tendsto_natCast_atTop_atTop).mono_left hU
  have hwt : Tendsto w U atTop :=
    (tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hw n))
      tendsto_natCast_atTop_atTop).mono_left hU
  obtain ⟨m1, -, m2, -, hne, l, hl, hlim⟩ := exists_two_monomials F U hU v w hvpos hwpos hfail
  set x : ℕ → ℝ := fun n => Real.log (v n) with hx
  set y : ℕ → ℝ := fun n => Real.log (w n) with hy
  have hxt : Tendsto x U atTop := Real.tendsto_log_atTop.comp hvt
  have hyt : Tendsto y U atTop := Real.tendsto_log_atTop.comp hwt
  have hregl : ∀ n, x n ≤ Real.log ρ0 + q * y n := by
    intro n
    have h := Real.log_le_log (hvpos n) (hreg n)
    rwa [Real.log_mul hρ0.ne' (pow_pos (hwpos n) _).ne', Real.log_pow] at h
  have hab : ((m2 0 : ℤ) - m1 0) ≠ 0 ∨ ((m2 1 : ℤ) - m1 1) ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hne
    ext i
    fin_cases i
    · have := h.1
      simp only [Fin.zero_eta]
      omega
    · have := h.2
      simp only [Fin.mk_one]
      omega
  have hloglim : Tendsto (fun n => (((m2 0 : ℤ) - m1 0 : ℤ) : ℝ) * x n +
      (((m2 1 : ℤ) - m1 1 : ℤ) : ℝ) * y n) U (𝓝 (Real.log l)) := by
    refine ((Real.continuousAt_log hl.ne').tendsto.comp hlim).congr fun n => ?_
    have hv0 := (hvpos n).ne'
    have hw0 := (hwpos n).ne'
    simp only [Function.comp_apply, hx, hy]
    rw [Real.log_div (mul_ne_zero (pow_ne_zero _ hv0) (pow_ne_zero _ hw0))
      (mul_ne_zero (pow_ne_zero _ hv0) (pow_ne_zero _ hw0)),
      Real.log_mul (pow_ne_zero _ hv0) (pow_ne_zero _ hw0),
      Real.log_mul (pow_ne_zero _ hv0) (pow_ne_zero _ hw0),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨q', p', hq', hp', hcop, hle, t', ht'⟩ :=
    slope_of_two U x y hxt hyt q (Real.log ρ0) hregl _ _ hab _ hloglim
  have hz : Tendsto (fun n => v n / w n ^ ((q' : ℝ) / p')) U (𝓝 (Real.exp t')) := by
    refine ((Real.continuous_exp.tendsto t').comp ht').congr fun n => ?_
    simp only [Function.comp_apply, hx, hy]
    rw [Real.exp_sub, Real.exp_log (hvpos n), Real.rpow_def_of_pos (hwpos n), mul_comm]
  have hc0 : 0 < Real.exp t' := Real.exp_pos t'
  have hroot : evalR₁ (facePoly q' p' F) (Real.exp t') = 0 :=
    face_limit F U hU v w hvpos hwpos hwt q' p' hp' _ hz hfail
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hfar : ∀ n, ε q' p' (Real.exp t') ≤ |v n / w n ^ ((q' : ℝ) / p') - Real.exp t'| :=
      fun n => hstar n q' p' hq' hp' hcop hlt _ hc0 hroot
    have h0 : Tendsto (fun n => |v n / w n ^ ((q' : ℝ) / p') - Real.exp t'|) U (𝓝 0) := by
      have := (hz.sub_const (Real.exp t')).abs
      rwa [sub_self, abs_zero] at this
    obtain ⟨n, hn⟩ := ((tendsto_order.1 h0).2 _ (hε q' p' (Real.exp t'))).exists
    exact absurd (hfar n) (not_le.mpr hn)
  · have hp1 : p' = 1 := Nat.Coprime.eq_one_of_dvd hcop.symm ⟨q, by rw [heq, mul_comm]⟩
    subst hp1
    rw [mul_one] at heq
    subst heq
    refine hface _ hc0 ?_ hroot
    refine le_of_tendsto hz (Eventually.of_forall fun n => ?_)
    have hpw : w n ^ ((q' : ℝ) / ((1 : ℕ) : ℝ)) = w n ^ q' := by
      rw [Nat.cast_one, div_one, Real.rpow_natCast]
    rw [hpw, div_le_iff₀ (pow_pos (hwpos n) _)]
    exact hreg n

private theorem floor_mul_eq (D : ℕ) (u : ℝ) (hu : 0 ≤ u) (h : ∃ a : ℤ, (D : ℝ) * u = a) :
    ((⌊(D : ℝ) * u⌋₊ : ℕ) : ℝ) = (D : ℝ) * u := by
  obtain ⟨a, ha⟩ := h
  have ha0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ a := ha ▸ mul_nonneg (Nat.cast_nonneg D) hu
    exact_mod_cast this
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  rw [ha]
  simp

private theorem floor_succ_le (D : ℕ) (hD : 0 < D) (X e : ℝ) (hX : 1 ≤ X) (he : 0 ≤ e) :
    ((⌊(D : ℝ) * X ^ e⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * D * X ^ e := by
  have h1 : (1 : ℝ) ≤ X ^ e := Real.one_le_rpow hX he
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h2 : (1 : ℝ) ≤ D * X ^ e := one_le_mul_of_one_le_of_one_le hD1 h1
  have h3 : ((⌊(D : ℝ) * X ^ e⌋₊ : ℕ) : ℝ) ≤ D * X ^ e := Nat.floor_le (by positivity)
  push_cast
  linarith

/-- Counting consequence of the lower bound: points with denominators dividing `D` on which both
`c0 * w ^ 2` and `c0 * v ^ r * w ^ s` are at most `N` are `O(N ^ (5 / 6))` in number. -/
theorem card_outside_le (q r s : ℕ) (hq : 1 ≤ q) (_hr : 1 ≤ r) (hrs : 3 ≤ r + s)
    (hbig : 2 ≤ q → 2 ≤ r ∧ 1 ≤ s) (D : ℕ) (hD : 0 < D) (c0 V0 w1 : ℝ) (hc0 : 0 < c0)
    (hV0 : 1 ≤ V0) (hw1 : 1 ≤ w1) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℝ × ℝ)),
      (∀ z ∈ T, (∃ a : ℤ, (D : ℝ) * z.1 = a) ∧ (∃ b : ℤ, (D : ℝ) * z.2 = b) ∧ w1 ≤ z.2 ∧
        V0 ≤ z.1 ∧ c0 * z.2 ^ 2 ≤ N ∧ c0 * z.1 ^ r * z.2 ^ s ≤ N ∧ (q = 1 → z.1 ≤ z.2)) →
      (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) := by
  classical
  refine ⟨8 * (D : ℝ) ^ 2 * (c0⁻¹) ^ ((5 : ℝ) / 6), 1 / 6, by norm_num, fun N T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  set X : ℝ := (N : ℝ) / c0 with hXdef
  have hX1 : 1 ≤ X := by
    obtain ⟨-, -, h1, -, h2, -, -⟩ := hT z0 hz0
    rw [hXdef, le_div_iff₀ hc0]
    have : (1 : ℝ) ≤ z0.2 ^ 2 := one_le_pow₀ (hw1.trans h1)
    nlinarith
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  set e3 : ℝ := ((3 : ℕ) : ℝ)⁻¹ with he3
  set e2 : ℝ := ((2 : ℕ) : ℝ)⁻¹ with he2
  have hroot : ∀ (k : ℕ) (u : ℝ), k ≠ 0 → 0 ≤ u → u ^ k ≤ X → u ≤ X ^ ((k : ℝ)⁻¹) := by
    intro k u hk hu h
    calc u = (u ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hu hk).symm
      _ ≤ X ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hu k) h (by positivity)
  have hshape : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧
      ((z.1 ^ 3 ≤ X ∧ z.2 ^ 2 ≤ X) ∨ (z.2 ^ 3 ≤ X ∧ z.1 ^ 2 ≤ X)) := by
    intro z hz
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := hT z hz
    have hv1 : 1 ≤ z.1 := hV0.trans h2
    have hw1' : 1 ≤ z.2 := hw1.trans h1
    have hv0 : 0 ≤ z.1 := zero_le_one.trans hv1
    have hw0 : 0 ≤ z.2 := zero_le_one.trans hw1'
    have h3' : z.2 ^ 2 ≤ X := by
      rw [hXdef, le_div_iff₀ hc0]; linarith
    have h4' : z.1 ^ r * z.2 ^ s ≤ X := by
      rw [hXdef, le_div_iff₀ hc0]; linarith
    refine ⟨hv1, hw1', ?_⟩
    by_cases hvw : z.1 ≤ z.2
    · left
      refine ⟨?_, h3'⟩
      calc z.1 ^ 3 ≤ z.1 ^ (r + s) := pow_le_pow_right₀ hv1 hrs
        _ = z.1 ^ r * z.1 ^ s := pow_add _ _ _
        _ ≤ z.1 ^ r * z.2 ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvw s) (pow_nonneg hv0 r)
        _ ≤ X := h4'
    · right
      have hq2 : 2 ≤ q := by
        by_contra hq2
        exact hvw (h5 (by omega))
      obtain ⟨hr2, hs1⟩ := hbig hq2
      have hwv : z.2 ≤ z.1 := (lt_of_not_ge hvw).le
      constructor
      · calc z.2 ^ 3 ≤ z.2 ^ (r + s) := pow_le_pow_right₀ hw1' hrs
          _ = z.2 ^ r * z.2 ^ s := pow_add _ _ _
          _ ≤ z.1 ^ r * z.2 ^ s :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hwv r) (pow_nonneg hw0 s)
          _ ≤ X := h4'
      · calc z.1 ^ 2 ≤ z.1 ^ r := pow_le_pow_right₀ hv1 hr2
          _ ≤ z.1 ^ r * z.2 ^ s :=
            le_mul_of_one_le_right (pow_nonneg hv0 r) (one_le_pow₀ hw1')
          _ ≤ X := h4'
  set A : ℕ := ⌊(D : ℝ) * X ^ e3⌋₊ with hA
  set B : ℕ := ⌊(D : ℝ) * X ^ e2⌋₊ with hB
  set f : ℝ × ℝ → ℕ × ℕ := fun z => (⌊(D : ℝ) * z.1⌋₊, ⌊(D : ℝ) * z.2⌋₊) with hf
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hinj : Set.InjOn f (T : Set (ℝ × ℝ)) := by
    intro z hz z' hz' hzz
    have hz1 := hT z hz
    have hz2 := hT z' hz'
    have hs1 := hshape z hz
    have hs2 := hshape z' hz'
    have e1 := floor_mul_eq D z.1 (zero_le_one.trans hs1.1) hz1.1
    have e2' := floor_mul_eq D z.2 (zero_le_one.trans hs1.2.1) hz1.2.1
    have e3' := floor_mul_eq D z'.1 (zero_le_one.trans hs2.1) hz2.1
    have e4 := floor_mul_eq D z'.2 (zero_le_one.trans hs2.2.1) hz2.2.1
    have hfst : ⌊(D : ℝ) * z.1⌋₊ = ⌊(D : ℝ) * z'.1⌋₊ := congrArg Prod.fst hzz
    have hsnd : ⌊(D : ℝ) * z.2⌋₊ = ⌊(D : ℝ) * z'.2⌋₊ := congrArg Prod.snd hzz
    rw [hfst, e3'] at e1
    rw [hsnd, e4] at e2'
    exact Prod.ext (mul_left_cancel₀ hDr.ne' e1.symm) (mul_left_cancel₀ hDr.ne' e2'.symm)
  have hsub : T.image f ⊆ (Finset.range (A + 1) ×ˢ Finset.range (B + 1)) ∪
      (Finset.range (B + 1) ×ˢ Finset.range (A + 1)) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hv1, hw1', hcase⟩ := hshape z hz
    have hv0 : 0 ≤ z.1 := zero_le_one.trans hv1
    have hw0 : 0 ≤ z.2 := zero_le_one.trans hw1'
    have hfl : ∀ (u : ℝ) (e : ℝ), u ≤ X ^ e → ⌊(D : ℝ) * u⌋₊ < ⌊(D : ℝ) * X ^ e⌋₊ + 1 :=
      fun u e h => Nat.lt_succ_of_le
        (Nat.floor_le_floor (mul_le_mul_of_nonneg_left h hDr.le))
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    simp only [Finset.mem_range, hf]
    rcases hcase with ⟨h3, h2⟩ | ⟨h3, h2⟩
    · exact Or.inl ⟨hfl _ _ (hroot 3 _ (by norm_num) hv0 h3),
        hfl _ _ (hroot 2 _ (by norm_num) hw0 h2)⟩
    · exact Or.inr ⟨hfl _ _ (hroot 2 _ (by norm_num) hv0 h2),
        hfl _ _ (hroot 3 _ (by norm_num) hw0 h3)⟩
  have hcard : T.card ≤ 2 * ((A + 1) * (B + 1)) := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [mul_comm (B + 1) (A + 1)]
    omega
  have hA' : ((A + 1 : ℕ) : ℝ) ≤ 2 * D * X ^ e3 :=
    floor_succ_le D hD X e3 hX1 (by rw [he3]; positivity)
  have hB' : ((B + 1 : ℕ) : ℝ) ≤ 2 * D * X ^ e2 :=
    floor_succ_le D hD X e2 hX1 (by rw [he2]; positivity)
  have hXpow : X ^ e3 * X ^ e2 = X ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hX1)]
    congr 1
    rw [he3, he2]
    norm_num
  have hXle : X ^ ((5 : ℝ) / 6) ≤ (c0⁻¹) ^ ((5 : ℝ) / 6) * ((N : ℝ) + 1) ^ ((5 : ℝ) / 6) := by
    rw [← Real.mul_rpow (inv_nonneg.mpr hc0.le) (by positivity)]
    refine Real.rpow_le_rpow hX0 ?_ (by norm_num)
    rw [hXdef, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc0.le)
  have hfin : (T.card : ℝ) ≤ 2 * ((2 * D * X ^ e3) * (2 * D * X ^ e2)) := by
    have h1 : (T.card : ℝ) ≤ ((2 * ((A + 1) * (B + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard
    refine h1.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    have := mul_le_mul hA' hB' (Nat.cast_nonneg _) (by positivity)
    simpa using mul_le_mul_of_nonneg_left this (zero_le_two (α := ℝ))
  have h56 : (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
  rw [h56]
  calc (T.card : ℝ) ≤ 2 * ((2 * D * X ^ e3) * (2 * D * X ^ e2)) := hfin
    _ = 8 * (D : ℝ) ^ 2 * (X ^ e3 * X ^ e2) := by ring
    _ = 8 * (D : ℝ) ^ 2 * X ^ ((5 : ℝ) / 6) := by rw [hXpow]
    _ ≤ 8 * (D : ℝ) ^ 2 * ((c0⁻¹) ^ ((5 : ℝ) / 6) * ((N : ℝ) + 1) ^ ((5 : ℝ) / 6)) :=
      mul_le_mul_of_nonneg_left hXle (by positivity)
    _ = 8 * (D : ℝ) ^ 2 * (c0⁻¹) ^ ((5 : ℝ) / 6) * ((N : ℝ) + 1) ^ ((5 : ℝ) / 6) := by ring

end FueterPolya

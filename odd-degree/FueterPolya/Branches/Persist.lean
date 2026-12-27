import FueterPolya.Branches.Basic

/-!
# Local persistence of simple real roots

Local statements about the real zeros of `x ↦ Q(t, x)` as the parameter `t` varies:
a uniform bound, absence of escaping zeros, and persistence and uniqueness near a simple zero.
-/

namespace FueterPolya

open Polynomial Filter Topology

noncomputable section

/-- Near a parameter at which the leading coefficient does not vanish, the real zeros are
uniformly bounded. -/
theorem exists_root_bound {Q : Polynomial (Polynomial ℝ)} {t0 : ℝ}
    (hlc : Q.leadingCoeff.eval t0 ≠ 0) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 t0, ∀ x : ℝ, Q.evalEval t x = 0 → |x| ≤ M := by
  set n := Q.natDegree with hn
  set m : ℝ := |Q.leadingCoeff.eval t0| / 2 with hm
  have hm0 : 0 < m := by positivity
  have hmlt : m < |Q.leadingCoeff.eval t0| := by
    have : 0 < |Q.leadingCoeff.eval t0| := abs_pos.mpr hlc
    rw [hm]; linarith
  have hev1 : ∀ᶠ t in 𝓝 t0, m < |Q.leadingCoeff.eval t| :=
    (Q.leadingCoeff.continuous.abs.tendsto t0).eventually_const_lt hmlt
  have hev2 : ∀ᶠ t in 𝓝 t0, ∀ i ∈ Finset.range n,
      |(Q.coeff i).eval t| < |(Q.coeff i).eval t0| + 1 := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact ((Q.coeff i).continuous.abs.tendsto t0).eventually_lt_const (lt_add_one _)
  set S : ℝ := ∑ i ∈ Finset.range n, (|(Q.coeff i).eval t0| + 1) with hS
  refine ⟨max 1 (S / m), ?_⟩
  filter_upwards [hev1, hev2] with t ht1 ht2 x hx
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨hy1, hy2⟩ := hcon
  set y := |x| with hy
  have hy0 : 0 < y := lt_trans one_pos hy1
  have hyn : 0 < y ^ n := pow_pos hy0 n
  rw [div_lt_iff₀ hm0] at hy2
  rw [evalEval_eq_sum_range (Nat.lt_succ_self _), Finset.sum_range_succ] at hx
  have hlead : Q.leadingCoeff.eval t * x ^ n
      = -∑ i ∈ Finset.range n, (Q.coeff i).eval t * x ^ i := by
    rw [leadingCoeff]; linarith
  have hsum : |Q.leadingCoeff.eval t| * y ^ n ≤ S * (y ^ n / y) := by
    calc |Q.leadingCoeff.eval t| * y ^ n = |Q.leadingCoeff.eval t * x ^ n| := by
          rw [abs_mul, abs_pow]
      _ = |∑ i ∈ Finset.range n, (Q.coeff i).eval t * x ^ i| := by rw [hlead, abs_neg]
      _ ≤ ∑ i ∈ Finset.range n, |(Q.coeff i).eval t * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (|(Q.coeff i).eval t0| + 1) * (y ^ n / y) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          refine mul_le_mul (ht2 i hi).le ?_ (pow_nonneg hy0.le i) (by positivity)
          rw [le_div_iff₀ hy0, ← pow_succ]
          exact pow_le_pow_right₀ hy1.le (Finset.mem_range.mp hi)
      _ = S * (y ^ n / y) := by rw [hS, Finset.sum_mul]
  have h1 : m * y ^ n < S * (y ^ n / y) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right ht1 hyn) hsum
  have h2 : S * (y ^ n / y) = (S / y) * y ^ n := by field_simp
  rw [h2] at h1
  have h3 : m < S / y := lt_of_mul_lt_mul_right h1 hyn.le
  rw [lt_div_iff₀ hy0] at h3
  linarith

/-- Zeros at nearby parameters stay close to zeros at the base parameter. -/
theorem eventually_roots_near {Q : Polynomial (Polynomial ℝ)} {t0 : ℝ}
    (hlc : Q.leadingCoeff.eval t0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t0, ∀ x : ℝ, Q.evalEval t x = 0 →
      ∃ x0 : ℝ, Q.evalEval t0 x0 = 0 ∧ |x - x0| < ε := by
  obtain ⟨M, hM⟩ := exists_root_bound hlc
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ts, hts, hprop⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hM)
  have hprop' : ∀ k, ∃ x : ℝ, Q.evalEval (ts k) x = 0 ∧
      ∀ x0 : ℝ, Q.evalEval t0 x0 = 0 → ε ≤ |x - x0| := by
    intro k
    have := (hprop k).1
    push Not at this
    exact this
  choose xs hxs0 hxsfar using hprop'
  have hmem : ∀ k, xs k ∈ Set.Icc (-M) M := fun k => abs_le.mp ((hprop k).2 _ (hxs0 k))
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hpair : Tendsto (fun k => (ts (φ k), xs (φ k))) atTop (𝓝 (t0, a)) :=
    (hts.comp hφ.tendsto_atTop).prodMk_nhds hlim
  have hval : Tendsto (fun k => Q.evalEval (ts (φ k)) (xs (φ k))) atTop
      (𝓝 (Q.evalEval t0 a)) :=
    Tendsto.comp (f := fun k => (ts (φ k), xs (φ k)))
      (g := fun p : ℝ × ℝ => Q.evalEval p.1 p.2) ((continuous_evalEval Q).tendsto (t0, a)) hpair
  have hzero : Q.evalEval t0 a = 0 := by
    refine tendsto_nhds_unique hval ?_
    simp only [hxs0]
    exact tendsto_const_nhds
  have hdist : Tendsto (fun k => |xs (φ k) - a|) atTop (𝓝 0) := by
    have := (hlim.sub_const a).abs
    simpa using this
  have : ε ≤ 0 := ge_of_tendsto' hdist fun k => hxsfar (φ k) a hzero
  linarith

/-- Near a simple zero `(t0, x0)` there is, for all nearby parameters, exactly one zero in a
small closed interval around `x0`. -/
theorem eventually_unique_root_near {Q : Polynomial (Polynomial ℝ)} {t0 x0 : ℝ}
    (h0 : Q.evalEval t0 x0 = 0) (hx : (derivative Q).evalEval t0 x0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∀ᶠ t in 𝓝 t0, (∃ x : ℝ, |x - x0| ≤ r ∧ Q.evalEval t x = 0) ∧
      ∀ x y : ℝ, |x - x0| ≤ r → |y - x0| ≤ r → Q.evalEval t x = 0 → Q.evalEval t y = 0 →
        x = y := by
  have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (t0, x0), (derivative Q).evalEval p.1 p.2 ≠ 0 :=
    ((continuous_evalEval (derivative Q)).continuousAt (x := (t0, x0))).eventually_ne hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hne
  have hbox : ∀ t x : ℝ, |t - t0| < ρ → |x - x0| < ρ → (derivative Q).evalEval t x ≠ 0 := by
    intro t x ht hx'
    refine hball (t, x) ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨ht, hx'⟩
  set r := min ε (ρ / 2) with hr
  have hr0 : 0 < r := lt_min hε (by linarith)
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- injectivity in `x` on the interval, by Rolle
  have hlt : ∀ t : ℝ, |t - t0| < ρ → ∀ x y : ℝ, |x - x0| ≤ r → |y - x0| ≤ r → x < y →
      Q.evalEval t x ≠ Q.evalEval t y := by
    intro t ht x y hxr hyr hxy heq
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := fun z => Q.evalEval t z)
      (f' := fun z => (derivative Q).evalEval t z) hxy
      ((continuous_evalEval Q).comp (Continuous.prodMk_right t)).continuousOn heq
      (fun z _ => hasDerivAt_evalEval_snd Q t z)
    refine hbox t c ht ?_ hc0
    rw [abs_le] at hxr hyr
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  have hinj : ∀ t : ℝ, |t - t0| < ρ → ∀ x y : ℝ, |x - x0| ≤ r → |y - x0| ≤ r →
      Q.evalEval t x = Q.evalEval t y → x = y := by
    intro t ht x y hxr hyr heq
    rcases lt_trichotomy x y with h | h | h
    · exact absurd heq (hlt t ht x y hxr hyr h)
    · exact h
    · exact absurd heq.symm (hlt t ht y x hyr hxr h)
  have hIcc : ∀ x : ℝ, x ∈ Set.Icc (x0 - r) (x0 + r) ↔ |x - x0| ≤ r := by
    intro x
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hab : x0 - r ≤ x0 + r := by linarith
  have hcont : ∀ t : ℝ, ContinuousOn (fun z => Q.evalEval t z) (Set.Icc (x0 - r) (x0 + r)) :=
    fun t => ((continuous_evalEval Q).comp (Continuous.prodMk_right t)).continuousOn
  have hInj0 : Set.InjOn (fun z => Q.evalEval t0 z) (Set.Icc (x0 - r) (x0 + r)) := by
    intro x hx' y hy' heq
    exact hinj t0 (by simpa using hρ) x y ((hIcc x).mp hx') ((hIcc y).mp hy') heq
  have hcl : ∀ a : ℝ, ContinuousAt (fun t => Q.evalEval t a) t0 := fun a =>
    continuousAt_evalEval_comp Q (ξ := fun _ => a) continuousAt_const
  have hnear : ∀ᶠ t in 𝓝 t0, |t - t0| < ρ := by
    have := Metric.ball_mem_nhds t0 hρ
    filter_upwards [this] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have hleft : x0 - r ∈ Set.Icc (x0 - r) (x0 + r) := ⟨le_rfl, hab⟩
  have hright : x0 + r ∈ Set.Icc (x0 - r) (x0 + r) := ⟨hab, le_rfl⟩
  have hmid : x0 ∈ Set.Icc (x0 - r) (x0 + r) := ⟨by linarith, by linarith⟩
  refine ⟨r, hr0, min_le_left _ _, ?_⟩
  rcases (hcont t0).strictMonoOn_of_injOn_Icc' hab hInj0 with hmono | hanti
  · have hl : Q.evalEval t0 (x0 - r) < 0 := by
      have := hmono hleft hmid (by linarith)
      simpa [h0] using this
    have hrg : 0 < Q.evalEval t0 (x0 + r) := by
      have := hmono hmid hright (by linarith)
      simpa [h0] using this
    filter_upwards [hnear, (hcl (x0 - r)).tendsto.eventually_lt_const hl,
      (hcl (x0 + r)).tendsto.eventually_const_lt hrg] with t ht htl htr
    refine ⟨?_, fun x y hxr hyr hx0 hy0 => hinj t ht x y hxr hyr (by rw [hx0, hy0])⟩
    obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc hab (hcont t) ⟨htl.le, htr.le⟩
    exact ⟨x, (hIcc x).mp hxI, hx0⟩
  · have hl : 0 < Q.evalEval t0 (x0 - r) := by
      have := hanti hleft hmid (by linarith)
      simpa [h0] using this
    have hrg : Q.evalEval t0 (x0 + r) < 0 := by
      have := hanti hmid hright (by linarith)
      simpa [h0] using this
    filter_upwards [hnear, (hcl (x0 - r)).tendsto.eventually_const_lt hl,
      (hcl (x0 + r)).tendsto.eventually_lt_const hrg] with t ht htl htr
    refine ⟨?_, fun x y hxr hyr hx0 hy0 => hinj t ht x y hxr hyr (by rw [hx0, hy0])⟩
    obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc' hab (hcont t) ⟨htr.le, htl.le⟩
    exact ⟨x, (hIcc x).mp hxI, hx0⟩

end

end FueterPolya

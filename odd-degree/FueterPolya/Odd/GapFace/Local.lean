import FueterPolya.Odd.Face.Basic
import FueterPolya.Analysis.Sublevel

/-!
# Local estimates near a positive root of a face polynomial

For a bivariate rational polynomial `F` and weights `(q, p)`, let `c` be a real root of
multiplicity `r ≥ 1` of the face polynomial.  On the window `|n - c u ^ (q / p)| ≤ ρ u ^ (q / p)`
with `ρ` small and `u` large this file proves: a lower bound for the `r`-th derivative in the first
variable, lower bounds for `F` and its first derivative in terms of the distance to the root, a
bound for the number of points with bounded denominator in a sublevel set, and the fact that every
point of a small sublevel set is close to a zero of `F` or of its first derivative.

The estimates are first proved in a parameter `Y` with `u = Y ^ p` (`gapFace_local_param`), and
then restated with real powers of `u` (`gapFace_local`).
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-! ### Derivatives in the first variable -/

theorem hasDerivAt_evalR_fst (G : Poly2) (u t : ℝ) :
    HasDerivAt (fun x => evalR G x u) (evalR (pderiv (0 : Fin 2) G) t u) t := by
  have h1 := evalR_iterate_pderiv G 1 t u
  rw [Function.iterate_one] at h1
  rw [h1]
  have h0 : (fun x => evalR G x u) =
      fun x => ∑ m ∈ G.support, (G.coeff m : ℝ) * x ^ (m 0) * u ^ (m 1) := by
    funext x
    exact evalR_eq_sum G x u
  rw [h0]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have := ((hasDerivAt_pow (m 0) t).const_mul (G.coeff m : ℝ)).mul_const (u ^ (m 1))
  convert this using 1
  simp only [Nat.descFactorial_one]
  ring

theorem hasDerivAt_tower (F : Poly2) (u : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun x => evalR ((pderiv (0 : Fin 2))^[i] F) x u)
      (evalR ((pderiv (0 : Fin 2))^[i + 1] F) t u) t := by
  rw [Function.iterate_succ_apply']
  exact hasDerivAt_evalR_fst _ u t

/-! ### Real-analysis helpers -/

/-- Near a point, a nonzero real polynomial is bounded below by a multiple of the distance to the
point raised to the multiplicity. -/
theorem exists_pow_le_abs_eval (Q : Polynomial ℝ) (hQ : Q ≠ 0) (c : ℝ) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∃ g : ℝ, 0 < g ∧ ∀ z : ℝ, |z - c| ≤ ρ0 →
      g * |z - c| ^ (Q.rootMultiplicity c) ≤ |Q.eval z| := by
  have hfac := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q c
  have hGc := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero c hQ
  generalize Q /ₘ (Polynomial.X - Polynomial.C c) ^ Q.rootMultiplicity c = G at hfac hGc
  have hcont : ContinuousAt (fun z => G.eval z) c := G.continuous.continuousAt
  have hpos : 0 < |G.eval c| / 2 := half_pos (abs_pos.mpr hGc)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont _ hpos
  refine ⟨δ / 2, by positivity, |G.eval c| / 2, hpos, fun z hz => ?_⟩
  have h1 : |G.eval z - G.eval c| < |G.eval c| / 2 := by
    have := hδ' (x := z) (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have h2 : |G.eval c| / 2 ≤ |G.eval z| := by
    have := abs_sub_abs_le_abs_sub (G.eval c) (G.eval z)
    rw [abs_sub_comm] at this
    linarith
  have h3 : |Q.eval z| = |z - c| ^ (Q.rootMultiplicity c) * |G.eval z| := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, abs_mul, abs_pow]
  rw [h3, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem pos_of_ne_zero_of_pos {h : ℝ → ℝ} (hc : Continuous h) {L U : ℝ}
    (hne : ∀ x ∈ Set.Icc L U, h x ≠ 0) {n : ℝ} (hn : n ∈ Set.Icc L U) (hpos : 0 < h n) :
    ∀ x ∈ Set.Icc L U, 0 < h x := by
  intro x hx
  by_contra hcon
  have hlt : h x < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne x hx)
  have h0 : (0 : ℝ) ∈ Set.uIcc (h x) (h n) := Set.mem_uIcc.mpr (Or.inl ⟨hlt.le, hpos.le⟩)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hc.continuousOn h0
  exact hne y (Set.uIcc_subset_Icc hx hn hy) hy0

/-- A point of a sublevel set `|f| ≤ N` inside an interval at whose endpoints `|f| > N` is within
twice the maximal length of a sublevel interval of a zero of `f` or of its derivative. -/
theorem exists_near_zero_or_critical (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') (a b n N ε : ℝ) (hε : 0 < ε) (han : a ≤ n) (hnb : n ≤ b)
    (hN : |f n| ≤ N) (ha : N < |f a|) (hb : N < |f b|)
    (hlen : ∀ α β, a ≤ α → α ≤ β → β ≤ b → (∀ t ∈ Set.Icc α β, |f t| ≤ N) → β - α ≤ ε) :
    ∃ x ∈ Set.Icc a b, |n - x| ≤ 2 * ε ∧ (f x = 0 ∨ f' x = 0) := by
  obtain ⟨L, hL⟩ : ∃ L, L = max a (n - 2 * ε) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = min b (n + 2 * ε) := ⟨_, rfl⟩
  have hLn : L ≤ n := hL ▸ max_le han (by linarith)
  have hnU : n ≤ U := hU ▸ le_min hnb (by linarith)
  have haL : a ≤ L := hL ▸ le_max_left _ _
  have hUb : U ≤ b := hU ▸ min_le_left _ _
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  by_cases hex : ∃ x ∈ Set.Icc L U, f x * f' x = 0
  · obtain ⟨x, hx, hx0⟩ := hex
    refine ⟨x, ⟨haL.trans hx.1, hx.2.trans hUb⟩, ?_, mul_eq_zero.mp hx0⟩
    have h1 : n - 2 * ε ≤ x := (hL ▸ le_max_right _ _ : n - 2 * ε ≤ L).trans hx.1
    have h2 : x ≤ n + 2 * ε := hx.2.trans (hU ▸ min_le_right _ _ : U ≤ n + 2 * ε)
    rw [abs_le]
    constructor <;> linarith
  · exfalso
    push Not at hex
    have hnJ : n ∈ Set.Icc L U := ⟨hLn, hnU⟩
    have hg : ∀ t, HasDerivAt (fun t => f t * f t) (f' t * f t + f t * f' t) t :=
      fun t => (hf t).mul (hf t)
    have hgc : ContinuousOn (fun t => f t * f t) (Set.Icc L U) := (hfc.mul hfc).continuousOn
    have hgd : DifferentiableOn ℝ (fun t => f t * f t) (interior (Set.Icc L U)) :=
      fun t _ => (hg t).differentiableAt.differentiableWithinAt
    have hsub : ∀ t, f t * f t ≤ f n * f n → |f t| ≤ N := fun t ht =>
      (abs_le_iff_mul_self_le.mpr ht).trans hN
    rcases lt_or_gt_of_ne (hex n hnJ) with hneg | hpos
    · have hall : ∀ x ∈ Set.Icc L U, 0 < -(f x * f' x) :=
        pos_of_ne_zero_of_pos (h := fun x => -(f x * f' x)) (hfc.mul hf').neg
          (fun x hx => neg_ne_zero.mpr (hex x hx)) hnJ (by linarith)
      have hanti : AntitoneOn (fun t => f t * f t) (Set.Icc L U) :=
        antitoneOn_of_deriv_nonpos (convex_Icc L U) hgc hgd (fun x hx => by
          rw [(hg x).deriv]
          have := hall x (interior_subset hx)
          linarith)
      have h1 : U - n ≤ ε := hlen n U han hnU hUb
        (fun t ht => hsub t (hanti hnJ ⟨hLn.trans ht.1, ht.2⟩ ht.1))
      have hUeq : U = b := by
        rcases min_choice b (n + 2 * ε) with h | h
        · exact hU.trans h
        · have := hU.trans h
          linarith
      have h2 := hsub U (hanti hnJ ⟨hLn.trans hnU, le_rfl⟩ hnU)
      rw [hUeq] at h2
      linarith
    · have hall : ∀ x ∈ Set.Icc L U, 0 < f x * f' x :=
        pos_of_ne_zero_of_pos (h := fun x => f x * f' x) (hfc.mul hf') hex hnJ hpos
      have hmono : MonotoneOn (fun t => f t * f t) (Set.Icc L U) :=
        monotoneOn_of_deriv_nonneg (convex_Icc L U) hgc hgd (fun x hx => by
          rw [(hg x).deriv]
          have := hall x (interior_subset hx)
          linarith)
      have h1 : n - L ≤ ε := hlen L n haL hLn hnb
        (fun t ht => hsub t (hmono ⟨ht.1, ht.2.trans hnU⟩ hnJ ht.2))
      have hLeq : L = a := by
        rcases max_choice a (n - 2 * ε) with h | h
        · exact hL.trans h
        · have := hL.trans h
          linarith
      have h2 := hsub L (hmono ⟨le_rfl, hLn.trans hnU⟩ hnJ hLn)
      rw [hLeq] at h2
      linarith

theorem le_rpow_of_pow_le {x B Y : ℝ} {m : ℕ} (hm : m ≠ 0) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hY : 0 < Y) (h : x ^ m ≤ B / Y) :
    x ≤ B ^ ((1 : ℝ) / m) * Y ^ (-((1 : ℝ) / m)) := by
  calc x = (x ^ m) ^ ((m : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hm).symm
    _ ≤ (B / Y) ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = B ^ ((1 : ℝ) / m) * Y ^ (-((1 : ℝ) / m)) := by
        rw [one_div, Real.rpow_neg hY.le, ← div_eq_mul_inv, ← Real.div_rpow hB hY.le]

theorem le_rpow_of_scaled {g K Y x P : ℝ} {m : ℕ} (hm : m ≠ 0) (hg : 0 < g) (hK : 0 ≤ K)
    (hY : 0 < Y) (hP : 0 < P) (hx : 0 ≤ x) (h : g * (Y * P) * x ^ m - K * P ≤ 0) :
    x ≤ (K / g) ^ ((1 : ℝ) / m) * Y ^ (-((1 : ℝ) / m)) := by
  refine le_rpow_of_pow_le hm hx (by positivity) hY ?_
  rw [div_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hP
  linarith

theorem div_rpow_eq {N c1 P : ℝ} (e : ℝ) (hN : 0 ≤ N) (hc1 : 0 < c1) (hP : 0 < P) :
    (N / (c1 * P)) ^ e = N ^ e * P ^ (-e) / c1 ^ e := by
  have h1 := (Real.rpow_pos_of_pos hc1 e).ne'
  have h2 := (Real.rpow_pos_of_pos hP e).ne'
  rw [Real.div_rpow hN (by positivity), Real.mul_rpow hc1.le hP.le, Real.rpow_neg hP.le]
  field_simp

theorem window_iff {n c ρ X : ℝ} :
    |n - c * X| ≤ ρ * X ↔ n ∈ Set.Icc ((c - ρ) * X) ((c + ρ) * X) := by
  rw [abs_le, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem window_div {n c ρ X : ℝ} (hX : 0 < X) (h : |n - c * X| ≤ ρ * X) :
    |n / X - c| ≤ ρ ∧ n / X * X = n := by
  refine ⟨?_, div_mul_cancel₀ _ hX.ne'⟩
  have : n / X - c = (n - c * X) / X := by field_simp
  rw [this, abs_div, abs_of_pos hX, div_le_iff₀ hX]
  exact h

/-! ### Scaled lower bounds -/

/-- Lower bound along the weighted curve for an iterated derivative in the first variable, in
terms of the distance to a point raised to the multiplicity of the corresponding derivative of
the face polynomial. -/
theorem scaled_lower (q p : ℕ) (F : Poly2) (j : ℕ) (c : ℝ)
    (hQ : Polynomial.derivative^[j] ((facePoly q p F).map (algebraMap ℚ ℝ)) ≠ 0) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∃ g : ℝ, 0 < g ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z Y : ℝ, |z - c| ≤ ρ0 → 1 ≤ Y →
      g * Y ^ (wdeg q p F) * |z - c| ^
          ((Polynomial.derivative^[j] ((facePoly q p F).map (algebraMap ℚ ℝ))).rootMultiplicity c)
        - K * Y ^ (wdeg q p F - 1)
        ≤ |evalR ((pderiv (0 : Fin 2))^[j] F) (z * Y ^ q) (Y ^ p)| * Y ^ (q * j) := by
  obtain ⟨ρ0, hρ0, g, hg, hlow⟩ := exists_pow_le_abs_eval _ hQ c
  obtain ⟨K, hK, hsc⟩ := scaling_iterate_pderiv q p F j (|c| + ρ0)
  refine ⟨ρ0, hρ0, g, hg, K, hK, fun z Y hz hY => ?_⟩
  have hYpos : 0 < Y := by linarith
  have hzZ : |z| ≤ |c| + ρ0 := by
    have := abs_sub_abs_le_abs_sub z c
    linarith
  have h1 := hsc z Y hzZ hY
  have h2 := hlow z hz
  have he : evalR₁ (Polynomial.derivative^[j] (facePoly q p F)) z =
      (Polynomial.derivative^[j] ((facePoly q p F).map (algebraMap ℚ ℝ))).eval z := by
    rw [evalR₁_eq_eval_map, ← Polynomial.iterate_derivative_map]
  rw [← he] at h2
  rw [he] at h1
  rw [he] at h2
  generalize (Polynomial.derivative^[j] ((facePoly q p F).map (algebraMap ℚ ℝ))).eval z = v
    at h1 h2
  generalize evalR ((pderiv (0 : Fin 2))^[j] F) (z * Y ^ q) (Y ^ p) = E at h1 ⊢
  have hYW : 0 < Y ^ wdeg q p F := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hYW.le
  have h4 : |Y ^ wdeg q p F * v| = Y ^ wdeg q p F * |v| := by
    rw [abs_mul, abs_of_pos hYW]
  have h5 := abs_sub_abs_le_abs_sub (Y ^ wdeg q p F * v) (E * Y ^ (q * j))
  rw [abs_sub_comm] at h5
  have h6 : |E * Y ^ (q * j)| = |E| * Y ^ (q * j) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Y ^ (q * j))]
  rw [h4, h6] at h5
  linarith

/-- The multiplicity of a root of the face polynomial is bounded by the weighted degree. -/
theorem mul_rootMultiplicity_le_wdeg (F : Poly2) (hF : F ≠ 0) (q p : ℕ) (hp : 0 < p) (c : ℝ) :
    q * ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c ≤ wdeg q p F := by
  have hR0 : (facePoly q p F).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (facePoly_ne_zero hp hF)
  have h1 : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c
      ≤ (facePoly q p F).natDegree := by
    have hdvd := Polynomial.pow_rootMultiplicity_dvd ((facePoly q p F).map (algebraMap ℚ ℝ)) c
    have := Polynomial.natDegree_le_of_dvd hdvd hR0
    rw [Polynomial.natDegree_map] at this
    simpa using this
  have hcoeff : (facePoly q p F).coeff (facePoly q p F).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (facePoly_ne_zero hp hF)
  obtain ⟨m, _, hm0, hmw⟩ := exists_of_facePoly_coeff_ne_zero hcoeff
  calc q * ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c
      ≤ q * (facePoly q p F).natDegree := Nat.mul_le_mul_left q h1
    _ = q * m 0 := by rw [hm0]
    _ ≤ q * m 0 + p * m 1 := Nat.le_add_right _ _
    _ = wdeg q p F := hmw

/-! ### Counting and closeness from the derivative bound -/

theorem card_window_le (F : Poly2) (q p : ℕ) (c ρ c1 Y0 : ℝ) (r e : ℕ) (hr : 1 ≤ r)
    (hc1 : 0 < c1) (hY0 : 1 ≤ Y0)
    (h1 : ∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
      c1 * Y ^ e ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) n (Y ^ p)|)
    (D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Y : ℝ), Y0 ≤ Y → ∀ S : Finset ℝ,
      (∀ n ∈ S, (∃ k : ℤ, (D : ℝ) * n = k) ∧ |n - c * Y ^ q| ≤ ρ * Y ^ q ∧
        |evalR F n (Y ^ p)| ≤ N) →
      (S.card : ℝ) ≤ C * (1 + (N : ℝ) ^ ((1 : ℝ) / r) * (Y ^ e) ^ (-((1 : ℝ) / r))) := by
  obtain ⟨C0, hC0, HC⟩ := card_sublevel_le r hr
  have hce : 0 < c1 ^ ((1 : ℝ) / r) := Real.rpow_pos_of_pos hc1 _
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨C0 * max 1 (D / c1 ^ ((1 : ℝ) / r)), by positivity, ?_⟩
  intro N Y hY S hS
  have hYpos : 0 < Y := by linarith
  have hP : 0 < Y ^ e := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (1 : ℝ) / D ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨k, hk⟩ := (hS s hs).1
    obtain ⟨k', hk'⟩ := (hS t ht).1
    have hkk : k - k' ≠ 0 := by
      intro h0
      have h1 : k = k' := by omega
      rw [h1, ← hk'] at hk
      exact hst (mul_left_cancel₀ hD0.ne' hk)
    have h2 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hkk
    have h3 : (D : ℝ) * (s - t) = ((k - k' : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [← h3, abs_mul, abs_of_pos hD0] at h2
    rw [div_le_iff₀ hD0]
    linarith
  have key := HC (fun i t => evalR ((pderiv (0 : Fin 2))^[i] F) t (Y ^ p))
    ((c - ρ) * Y ^ q) ((c + ρ) * Y ^ q) (c1 * Y ^ e) N D (by positivity) hN hD
    (fun i _ t _ => hasDerivAt_tower F (Y ^ p) i t)
    (fun t ht => h1 Y t hY (window_iff.mpr ht)) S
    (fun t ht => ⟨window_iff.mp (hS t ht).2.1, (hS t ht).2.2⟩) hsep
  rw [div_rpow_eq _ hN hc1 hP] at key
  have hT0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / r) * (Y ^ e) ^ (-((1 : ℝ) / r)) := by positivity
  generalize (N : ℝ) ^ ((1 : ℝ) / r) * (Y ^ e) ^ (-((1 : ℝ) / r)) = T at key hT0 ⊢
  have hM1 : 1 ≤ max 1 ((D : ℝ) / c1 ^ ((1 : ℝ) / r)) := le_max_left _ _
  have hM2 : (D : ℝ) / c1 ^ ((1 : ℝ) / r) ≤ max 1 ((D : ℝ) / c1 ^ ((1 : ℝ) / r)) :=
    le_max_right _ _
  have hstep : C0 * (1 + (D : ℝ) * (T / c1 ^ ((1 : ℝ) / r)))
      ≤ C0 * (max 1 ((D : ℝ) / c1 ^ ((1 : ℝ) / r)) * (1 + T)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    have h2 : (D : ℝ) * (T / c1 ^ ((1 : ℝ) / r)) = (D : ℝ) / c1 ^ ((1 : ℝ) / r) * T := by ring
    have h3 := mul_le_mul_of_nonneg_right hM2 hT0
    rw [h2]
    linarith
  calc (S.card : ℝ) ≤ C0 * (1 + (D : ℝ) * (T / c1 ^ ((1 : ℝ) / r))) := key
    _ ≤ C0 * (max 1 ((D : ℝ) / c1 ^ ((1 : ℝ) / r)) * (1 + T)) := hstep
    _ = C0 * max 1 ((D : ℝ) / c1 ^ ((1 : ℝ) / r)) * (1 + T) := by ring

theorem near_critical_window (F : Poly2) (q p : ℕ) (c ρ c1 c3 Y0 : ℝ) (r e W : ℕ) (hr : 1 ≤ r)
    (hc1 : 0 < c1) (hY0 : 1 ≤ Y0)
    (h1 : ∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
      c1 * Y ^ e ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) n (Y ^ p)|)
    (ha : ∀ Y : ℝ, Y0 ≤ Y → c3 * Y ^ W ≤ |evalR F ((c + ρ) * Y ^ q) (Y ^ p)| ∧
      c3 * Y ^ W ≤ |evalR F ((c - ρ) * Y ^ q) (Y ^ p)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y n N : ℝ, Y0 ≤ Y → 0 ≤ N → N < c3 * Y ^ W →
      |n - c * Y ^ q| ≤ ρ * Y ^ q → |evalR F n (Y ^ p)| ≤ N →
      ∃ n' : ℝ, |n' - c * Y ^ q| ≤ ρ * Y ^ q ∧
        (evalR F n' (Y ^ p) = 0 ∨ evalR (pderiv (0 : Fin 2) F) n' (Y ^ p) = 0) ∧
        |n - n'| ≤ C * N ^ ((1 : ℝ) / r) * (Y ^ e) ^ (-((1 : ℝ) / r)) := by
  obtain ⟨C1, hC1, HL⟩ := length_sublevel_le r hr
  have hce : 0 < c1 ^ ((1 : ℝ) / r) := Real.rpow_pos_of_pos hc1 _
  refine ⟨2 * C1 / c1 ^ ((1 : ℝ) / r), by positivity, ?_⟩
  intro Y n N hY hN hNlt hwin hFn
  have hYpos : 0 < Y := by linarith
  have hP : 0 < Y ^ e := by positivity
  rcases hN.eq_or_lt with hN0 | hNpos
  · refine ⟨n, hwin, Or.inl ?_, ?_⟩
    · rw [← hN0] at hFn
      exact abs_nonpos_iff.mp hFn
    · rw [sub_self, abs_zero]
      positivity
  · have hmem := window_iff.mp hwin
    obtain ⟨ε, hε⟩ : ∃ ε, ε = C1 * (N / (c1 * Y ^ e)) ^ ((1 : ℝ) / r) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; positivity
    obtain ⟨x, hx, hxn, hx0⟩ := exists_near_zero_or_critical
      (fun t => evalR F t (Y ^ p)) (fun t => evalR (pderiv (0 : Fin 2) F) t (Y ^ p))
      (fun t => hasDerivAt_evalR_fst F (Y ^ p) t)
      (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_evalR_fst (pderiv (0 : Fin 2) F) (Y ^ p) t).continuousAt)
      ((c - ρ) * Y ^ q) ((c + ρ) * Y ^ q) n N ε hεpos hmem.1 hmem.2 hFn
      (lt_of_lt_of_le hNlt (ha Y hY).2) (lt_of_lt_of_le hNlt (ha Y hY).1)
      (fun α β hα hαβ hβ hsub => hε ▸
        HL (fun i t => evalR ((pderiv (0 : Fin 2))^[i] F) t (Y ^ p)) _ _ (c1 * Y ^ e) N α β
          (by positivity) hN (fun i _ t _ => hasDerivAt_tower F (Y ^ p) i t)
          (fun t ht => h1 Y t hY (window_iff.mpr ht)) hα hαβ hβ hsub)
    refine ⟨x, window_iff.mpr hx, hx0, hxn.trans (le_of_eq ?_)⟩
    rw [hε, div_rpow_eq _ hN hc1 hP]
    ring

/-! ### The local estimates in the parameter `Y` -/

/-- Pointwise estimates on the window, in the parameter `Y` with `u = Y ^ p`. -/
theorem gapFace_pointwise (F : Poly2) (hF : F ≠ 0) (q p : ℕ) (hq : 0 < q) (hp : 0 < p)
    (c : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hmult : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c = r) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
      ∃ Y0 c1 c2 c3 K K' : ℝ, 1 ≤ Y0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 ≤ K ∧ 0 ≤ K' ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c1 * Y ^ (wdeg q p F - q * r) ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) n (Y ^ p)|) ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c2 * Y ^ (wdeg q p F) * |n / Y ^ q - c| ^ r - K * Y ^ (wdeg q p F - 1)
          ≤ |evalR F n (Y ^ p)|) ∧
      (2 ≤ r → ∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c2 * Y ^ (wdeg q p F - q) * |n / Y ^ q - c| ^ (r - 1) - K * Y ^ (wdeg q p F - q - 1)
          ≤ |evalR (pderiv (0 : Fin 2) F) n (Y ^ p)|) ∧
      (∀ Y : ℝ, Y0 ≤ Y → c3 * Y ^ (wdeg q p F) ≤ |evalR F ((c + ρ) * Y ^ q) (Y ^ p)| ∧
        c3 * Y ^ (wdeg q p F) ≤ |evalR F ((c - ρ) * Y ^ q) (Y ^ p)|) ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        (evalR F n (Y ^ p) = 0 ∨ (2 ≤ r ∧ evalR (pderiv (0 : Fin 2) F) n (Y ^ p) = 0)) →
        |n - c * Y ^ q| ≤ K' * Y ^ q * Y ^ (-((1 : ℝ) / r))) := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = wdeg q p F := ⟨_, rfl⟩
  have hqr : q * r ≤ W := by
    rw [hWdef, ← hmult]
    exact mul_rootMultiplicity_le_wdeg F hF q p hp c
  have hW1 : 1 ≤ W := le_trans (Nat.mul_pos hq hr) hqr
  rw [← hWdef]
  obtain ⟨R, hRdef⟩ : ∃ R, R = (facePoly q p F).map (algebraMap ℚ ℝ) := ⟨_, rfl⟩
  rw [← hRdef] at hmult
  have hR0 : R ≠ 0 := hRdef ▸ Polynomial.map_ne_zero (facePoly_ne_zero hp hF)
  have hroot : R.IsRoot c := (Polynomial.rootMultiplicity_pos hR0).mp (by omega)
  have hder_r : ¬ (Polynomial.derivative^[r] R).IsRoot c := by
    intro h
    have : r < R.rootMultiplicity c :=
      (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hR0).mpr (fun m hm => by
        rcases hm.lt_or_eq with h' | h'
        · exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (hmult ▸ h')
        · rw [h']; exact h)
    omega
  have hQr : Polynomial.derivative^[r] R ≠ 0 := by
    intro h
    exact hder_r (by rw [h]; simp)
  have hQ1 : Polynomial.derivative R ≠ 0 := by
    intro h
    apply hQr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply, h, Polynomial.iterate_derivative_zero]
  have mult1 : (Polynomial.derivative R).rootMultiplicity c = r - 1 := by
    rw [Polynomial.derivative_rootMultiplicity_of_root hroot, hmult]
  obtain ⟨ρa, hρa, ga, hga, Ka, hKa, Ha⟩ := scaled_lower q p F 0 c
    (by rw [← hRdef]; simpa using hR0)
  obtain ⟨ρb, hρb, gb, hgb, Kb, hKb, Hb⟩ := scaled_lower q p F 1 c
    (by rw [← hRdef]; simpa using hQ1)
  obtain ⟨ρc, hρc, gc, hgc, Kc, hKc, Hc⟩ := scaled_lower q p F r c
    (by rw [← hRdef]; exact hQr)
  rw [← hRdef, ← hWdef] at Ha Hb Hc
  have Ha' : ∀ z Y : ℝ, |z - c| ≤ ρa → 1 ≤ Y →
      ga * Y ^ W * |z - c| ^ r - Ka * Y ^ (W - 1) ≤ |evalR F (z * Y ^ q) (Y ^ p)| := by
    intro z Y hz hY
    simpa [hmult] using Ha z Y hz hY
  have Hb' : ∀ z Y : ℝ, |z - c| ≤ ρb → 1 ≤ Y →
      gb * Y ^ W * |z - c| ^ (r - 1) - Kb * Y ^ (W - 1)
        ≤ |evalR (pderiv (0 : Fin 2) F) (z * Y ^ q) (Y ^ p)| * Y ^ q := by
    intro z Y hz hY
    simpa [mult1] using Hb z Y hz hY
  have Hc' : ∀ z Y : ℝ, |z - c| ≤ ρc → 1 ≤ Y →
      gc * Y ^ W - Kc * Y ^ (W - 1)
        ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) (z * Y ^ q) (Y ^ p)| * Y ^ (q * r) := by
    intro z Y hz hY
    simpa [Polynomial.rootMultiplicity_eq_zero hder_r] using Hc z Y hz hY
  clear Ha Hb Hc
  refine ⟨min ρa (min ρb ρc), by positivity, ?_⟩
  intro ρ hρ hρ0
  have hρa' : ρ ≤ ρa := hρ0.trans (min_le_left _ _)
  have hρb' : ρ ≤ ρb := hρ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρc' : ρ ≤ ρc := hρ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgρ : 0 < ga * ρ ^ r := by positivity
  obtain ⟨Y0, hY0def⟩ : ∃ Y0, Y0 = max 1 (max (2 * Kc / gc) (2 * Ka / (ga * ρ ^ r))) :=
    ⟨_, rfl⟩
  have hY01 : 1 ≤ Y0 := hY0def ▸ le_max_left _ _
  have hY0c : 2 * Kc / gc ≤ Y0 := hY0def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hY0a : 2 * Ka / (ga * ρ ^ r) ≤ Y0 :=
    hY0def ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K', hK'def⟩ : ∃ K', K' = max ((Ka / ga) ^ ((1 : ℝ) / r))
      ((Kb / gb) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hK'a : (Ka / ga) ^ ((1 : ℝ) / r) ≤ K' := hK'def ▸ le_max_left _ _
  have hK'b : (Kb / gb) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ K' := hK'def ▸ le_max_right _ _
  have hK'0 : 0 ≤ K' := le_trans (by positivity) hK'a
  have hc2a : min ga gb ≤ ga := min_le_left _ _
  have hc2b : min ga gb ≤ gb := min_le_right _ _
  have hKa' : Ka ≤ max Ka Kb := le_max_left _ _
  have hKb' : Kb ≤ max Ka Kb := le_max_right _ _
  -- estimates in the rescaled variable
  have Z1 : ∀ z Y : ℝ, |z - c| ≤ ρ → Y0 ≤ Y →
      gc / 2 * Y ^ (W - q * r) ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) (z * Y ^ q) (Y ^ p)| := by
    intro z Y hz hY
    have hY1 : 1 ≤ Y := hY01.trans hY
    have hYpos : 0 < Y := by linarith
    have h := Hc' z Y (hz.trans hρc') hY1
    have hYc : 2 * Kc ≤ Y * gc := (div_le_iff₀ hgc).mp (hY0c.trans hY)
    have hP : 0 < Y ^ (W - 1) := by positivity
    have hWs : Y ^ W = Y * Y ^ (W - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hsplit : Y ^ W = Y ^ (W - q * r) * Y ^ (q * r) := by
      rw [← pow_add]
      congr 1
      omega
    have hYqr : 0 < Y ^ (q * r) := by positivity
    refine le_of_mul_le_mul_right ?_ hYqr
    have h2 := mul_le_mul_of_nonneg_right hYc hP.le
    have h3 : gc / 2 * Y ^ (W - q * r) * Y ^ (q * r) = gc / 2 * Y ^ W := by
      rw [hsplit]; ring
    rw [h3]
    rw [hWs] at h ⊢
    linarith
  have Z2 : ∀ z Y : ℝ, |z - c| ≤ ρ → Y0 ≤ Y →
      min ga gb * Y ^ W * |z - c| ^ r - max Ka Kb * Y ^ (W - 1)
        ≤ |evalR F (z * Y ^ q) (Y ^ p)| := by
    intro z Y hz hY
    have hY1 : 1 ≤ Y := hY01.trans hY
    have hYpos : 0 < Y := by linarith
    have h := Ha' z Y (hz.trans hρa') hY1
    have hP : 0 < Y ^ (W - 1) := by positivity
    have hYW : 0 < Y ^ W := by positivity
    have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2a hYW.le)
      (by positivity : (0 : ℝ) ≤ |z - c| ^ r)
    have t2 := mul_le_mul_of_nonneg_right hKa' hP.le
    linarith
  have Z2' : 2 ≤ r → ∀ z Y : ℝ, |z - c| ≤ ρ → Y0 ≤ Y →
      min ga gb * Y ^ (W - q) * |z - c| ^ (r - 1) - max Ka Kb * Y ^ (W - q - 1)
        ≤ |evalR (pderiv (0 : Fin 2) F) (z * Y ^ q) (Y ^ p)| := by
    intro hr2 z Y hz hY
    have hY1 : 1 ≤ Y := hY01.trans hY
    have hYpos : 0 < Y := by linarith
    have h := Hb' z Y (hz.trans hρb') hY1
    have hq1 : q + 1 ≤ W := by nlinarith
    have e1 : Y ^ W = Y ^ (W - q) * Y ^ q := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : Y ^ (W - 1) = Y ^ (W - q - 1) * Y ^ q := by
      rw [← pow_add]
      congr 1
      omega
    have hYq : 0 < Y ^ q := by positivity
    have hA : 0 ≤ Y ^ (W - q) * Y ^ q := by positivity
    have hB : 0 ≤ Y ^ (W - q - 1) * Y ^ q := by positivity
    have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2b hA)
      (by positivity : (0 : ℝ) ≤ |z - c| ^ (r - 1))
    have t2 := mul_le_mul_of_nonneg_right hKb' hB
    refine le_of_mul_le_mul_right ?_ hYq
    rw [e1, e2] at h
    linarith
  have Za : ∀ z Y : ℝ, |z - c| = ρ → Y0 ≤ Y →
      ga * ρ ^ r / 2 * Y ^ W ≤ |evalR F (z * Y ^ q) (Y ^ p)| := by
    intro z Y hz hY
    have hY1 : 1 ≤ Y := hY01.trans hY
    have hYpos : 0 < Y := by linarith
    have h := Ha' z Y (hz.le.trans hρa') hY1
    rw [hz] at h
    have hYa : 2 * Ka ≤ Y * (ga * ρ ^ r) := (div_le_iff₀ hgρ).mp (hY0a.trans hY)
    have hP : 0 < Y ^ (W - 1) := by positivity
    have hWs : Y ^ W = Y * Y ^ (W - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 := mul_le_mul_of_nonneg_right hYa hP.le
    rw [hWs] at h ⊢
    linarith
  have Zb : ∀ z Y : ℝ, |z - c| ≤ ρ → Y0 ≤ Y →
      (evalR F (z * Y ^ q) (Y ^ p) = 0 ∨
        (2 ≤ r ∧ evalR (pderiv (0 : Fin 2) F) (z * Y ^ q) (Y ^ p) = 0)) →
      |z - c| ≤ K' * Y ^ (-((1 : ℝ) / r)) := by
    intro z Y hz hY h0
    have hY1 : 1 ≤ Y := hY01.trans hY
    have hYpos : 0 < Y := by linarith
    have hP : 0 < Y ^ (W - 1) := by positivity
    have hWs : Y ^ W = Y * Y ^ (W - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hYr : 0 ≤ Y ^ (-((1 : ℝ) / r)) := by positivity
    rcases h0 with h0 | ⟨hr2, h0⟩
    · have h := Ha' z Y (hz.trans hρa') hY1
      rw [h0, abs_zero, hWs] at h
      have := le_rpow_of_scaled (by omega : r ≠ 0) hga hKa hYpos hP (abs_nonneg (z - c)) h
      exact this.trans (mul_le_mul_of_nonneg_right hK'a hYr)
    · have h := Hb' z Y (hz.trans hρb') hY1
      rw [h0, abs_zero, zero_mul, hWs] at h
      have h3 := le_rpow_of_scaled (by omega : r - 1 ≠ 0) hgb hKb hYpos hP
        (abs_nonneg (z - c)) h
      have hcast : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < r - 1)
      have hle : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hexp : -((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ -((1 : ℝ) / r) :=
        neg_le_neg (one_div_le_one_div_of_le hcast hle)
      have h4 := Real.rpow_le_rpow_of_exponent_le hY1 hexp
      calc |z - c| ≤ (Kb / gb) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))
              * Y ^ (-((1 : ℝ) / ((r - 1 : ℕ) : ℝ))) := h3
        _ ≤ K' * Y ^ (-((1 : ℝ) / r)) :=
            mul_le_mul hK'b h4 (by positivity) hK'0
  refine ⟨Y0, gc / 2, min ga gb, ga * ρ ^ r / 2, max Ka Kb, K', hY01, by positivity,
    lt_min hga hgb, by positivity, hKa.trans hKa', hK'0, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y n hY hwin
    have hYq : 0 < Y ^ q := by have : 0 < Y := by linarith
                               positivity
    obtain ⟨hz, hzY⟩ := window_div hYq hwin
    have := Z1 (n / Y ^ q) Y hz hY
    rwa [hzY] at this
  · intro Y n hY hwin
    have hYq : 0 < Y ^ q := by have : 0 < Y := by linarith
                               positivity
    obtain ⟨hz, hzY⟩ := window_div hYq hwin
    have := Z2 (n / Y ^ q) Y hz hY
    rwa [hzY] at this
  · intro hr2 Y n hY hwin
    have hYq : 0 < Y ^ q := by have : 0 < Y := by linarith
                               positivity
    obtain ⟨hz, hzY⟩ := window_div hYq hwin
    have := Z2' hr2 (n / Y ^ q) Y hz hY
    rwa [hzY] at this
  · intro Y hY
    exact ⟨Za (c + ρ) Y (by rw [add_sub_cancel_left, abs_of_pos hρ]) hY,
      Za (c - ρ) Y (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ]) hY⟩
  · intro Y n hY hwin h0
    have hYq : 0 < Y ^ q := by have : 0 < Y := by linarith
                               positivity
    obtain ⟨hz, hzY⟩ := window_div hYq hwin
    have h := Zb (n / Y ^ q) Y hz hY (by rwa [hzY])
    have e : n - c * Y ^ q = (n / Y ^ q - c) * Y ^ q := by
      rw [sub_mul, hzY]
    rw [e, abs_mul, abs_of_pos hYq]
    calc |n / Y ^ q - c| * Y ^ q ≤ K' * Y ^ (-((1 : ℝ) / r)) * Y ^ q :=
          mul_le_mul_of_nonneg_right h hYq.le
      _ = K' * Y ^ q * Y ^ (-((1 : ℝ) / r)) := by ring

/-- The local estimates near a root of the face polynomial, in the parameter `Y` with
`u = Y ^ p` and `u ^ (q / p) = Y ^ q`. -/
theorem gapFace_local_param (F : Poly2) (hF : F ≠ 0) (q p : ℕ) (hq : 0 < q) (hp : 0 < p)
    (c : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hmult : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c = r) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
      ∃ Y0 c1 c2 c3 K K' : ℝ, 1 ≤ Y0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 ≤ K ∧ 0 ≤ K' ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c1 * Y ^ (wdeg q p F - q * r) ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) n (Y ^ p)|) ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c2 * Y ^ (wdeg q p F) * |n / Y ^ q - c| ^ r - K * Y ^ (wdeg q p F - 1)
          ≤ |evalR F n (Y ^ p)|) ∧
      (2 ≤ r → ∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        c2 * Y ^ (wdeg q p F - q) * |n / Y ^ q - c| ^ (r - 1) - K * Y ^ (wdeg q p F - q - 1)
          ≤ |evalR (pderiv (0 : Fin 2) F) n (Y ^ p)|) ∧
      (∀ Y : ℝ, Y0 ≤ Y → c3 * Y ^ (wdeg q p F) ≤ |evalR F ((c + ρ) * Y ^ q) (Y ^ p)| ∧
        c3 * Y ^ (wdeg q p F) ≤ |evalR F ((c - ρ) * Y ^ q) (Y ^ p)|) ∧
      (∀ Y n : ℝ, Y0 ≤ Y → |n - c * Y ^ q| ≤ ρ * Y ^ q →
        (evalR F n (Y ^ p) = 0 ∨ (2 ≤ r ∧ evalR (pderiv (0 : Fin 2) F) n (Y ^ p) = 0)) →
        |n - c * Y ^ q| ≤ K' * Y ^ q * Y ^ (-((1 : ℝ) / r))) ∧
      (∀ D : ℕ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Y : ℝ), Y0 ≤ Y → ∀ S : Finset ℝ,
        (∀ n ∈ S, (∃ k : ℤ, (D : ℝ) * n = k) ∧ |n - c * Y ^ q| ≤ ρ * Y ^ q ∧
          |evalR F n (Y ^ p)| ≤ N) →
        (S.card : ℝ) ≤ C * (1 + (N : ℝ) ^ ((1 : ℝ) / r)
          * (Y ^ (wdeg q p F - q * r)) ^ (-((1 : ℝ) / r)))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ Y n N : ℝ, Y0 ≤ Y → 0 ≤ N → N < c3 * Y ^ (wdeg q p F) →
        |n - c * Y ^ q| ≤ ρ * Y ^ q → |evalR F n (Y ^ p)| ≤ N →
        ∃ n' : ℝ, |n' - c * Y ^ q| ≤ ρ * Y ^ q ∧
          (evalR F n' (Y ^ p) = 0 ∨ evalR (pderiv (0 : Fin 2) F) n' (Y ^ p) = 0) ∧
          |n - n'| ≤ C * N ^ ((1 : ℝ) / r)
            * (Y ^ (wdeg q p F - q * r)) ^ (-((1 : ℝ) / r))) := by
  obtain ⟨ρ0, hρ0, H⟩ := gapFace_pointwise F hF q p hq hp c r hr hmult
  refine ⟨ρ0, hρ0, fun ρ hρ hρle => ?_⟩
  obtain ⟨Y0, c1, c2, c3, K, K', hY0, hc1, hc2, hc3, hK, hK', L1, L2, L2', La, Lb⟩ :=
    H ρ hρ hρle
  exact ⟨Y0, c1, c2, c3, K, K', hY0, hc1, hc2, hc3, hK, hK', L1, L2, L2', La, Lb,
    fun D hD => card_window_le F q p c ρ c1 Y0 r _ hr hc1 hY0 L1 D hD,
    near_critical_window F q p c ρ c1 c3 Y0 r _ _ hr hc1 hY0 L1 La⟩

/-! ### The local estimates with real powers of `u` -/

theorem exists_root_param (p : ℕ) (hp : 0 < p) (Y0 u : ℝ) (hY0 : 1 ≤ Y0) (hu : Y0 ^ p ≤ u) :
    ∃ Y : ℝ, Y0 ≤ Y ∧ Y ^ p = u ∧ (∀ k : ℕ, u ^ ((k : ℝ) / p) = Y ^ k) ∧
      ∀ (k : ℕ) (e : ℝ), (Y ^ k) ^ e = u ^ ((k : ℝ) / p * e) := by
  have h0 : 0 ≤ Y0 := by linarith
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hpow : ∀ k : ℕ, u ^ ((k : ℝ) / p) = (u ^ ((p : ℝ)⁻¹)) ^ k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
    congr 1
    ring
  have hYp : (u ^ ((p : ℝ)⁻¹)) ^ p = u := Real.rpow_inv_natCast_pow hu0 hp.ne'
  refine ⟨u ^ ((p : ℝ)⁻¹), ?_, hYp, hpow, fun k e => ?_⟩
  · by_contra hcon
    rw [not_le] at hcon
    have := pow_lt_pow_left₀ hcon (Real.rpow_nonneg hu0 _) hp.ne'
    rw [hYp] at this
    linarith
  · rw [← hpow, ← Real.rpow_mul hu0]

/-- Local estimates on the window `|n - c u ^ (q / p)| ≤ ρ u ^ (q / p)` around a root `c` of
multiplicity `r ≥ 1` of the face polynomial, for every sufficiently small `ρ` and all `u ≥ u0`:
the derivative lower bound, the size of `F` and of its first derivative away from the root, the
size at the endpoints, the localisation of zeros, the count of points with bounded denominator
in a sublevel set, and the closeness of sublevel points to zeros of `F` or of its derivative. -/
theorem gapFace_local (F : Poly2) (hF : F ≠ 0) (q p : ℕ) (hq : 0 < q) (hp : 0 < p)
    (c : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hmult : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c = r) :
    q * r ≤ wdeg q p F ∧
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
      ∃ u0 c1 c2 c3 K K' : ℝ, 1 ≤ u0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 ≤ K ∧ 0 ≤ K' ∧
      (∀ u n : ℝ, u0 ≤ u → |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
        c1 * u ^ (((wdeg q p F : ℝ) - q * r) / p)
          ≤ |evalR ((pderiv (0 : Fin 2))^[r] F) n u|) ∧
      (∀ u n : ℝ, u0 ≤ u → |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
        c2 * u ^ ((wdeg q p F : ℝ) / p) * |n / u ^ ((q : ℝ) / p) - c| ^ r
          - K * u ^ (((wdeg q p F : ℝ) - 1) / p) ≤ |evalR F n u|) ∧
      (2 ≤ r → ∀ u n : ℝ, u0 ≤ u → |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
        c2 * u ^ (((wdeg q p F : ℝ) - q) / p) * |n / u ^ ((q : ℝ) / p) - c| ^ (r - 1)
          - K * u ^ (((wdeg q p F : ℝ) - q - 1) / p) ≤ |evalR (pderiv (0 : Fin 2) F) n u|) ∧
      (∀ u : ℝ, u0 ≤ u →
        c3 * u ^ ((wdeg q p F : ℝ) / p) ≤ |evalR F ((c + ρ) * u ^ ((q : ℝ) / p)) u| ∧
        c3 * u ^ ((wdeg q p F : ℝ) / p) ≤ |evalR F ((c - ρ) * u ^ ((q : ℝ) / p)) u|) ∧
      (∀ u n : ℝ, u0 ≤ u → |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
        (evalR F n u = 0 ∨ (2 ≤ r ∧ evalR (pderiv (0 : Fin 2) F) n u = 0)) →
        |n - c * u ^ ((q : ℝ) / p)| ≤ K' * u ^ ((q : ℝ) / p - 1 / (p * r))) ∧
      (∀ D : ℕ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u : ℝ), u0 ≤ u → ∀ S : Finset ℝ,
        (∀ n ∈ S, (∃ k : ℤ, (D : ℝ) * n = k) ∧
          |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) ∧ |evalR F n u| ≤ N) →
        (S.card : ℝ) ≤ C * (1 + (N : ℝ) ^ ((1 : ℝ) / r)
          * u ^ (-(((wdeg q p F : ℝ) - q * r) / (p * r))))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u n N : ℝ, u0 ≤ u → 0 ≤ N → N < c3 * u ^ ((wdeg q p F : ℝ) / p) →
        |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) → |evalR F n u| ≤ N →
        ∃ n' : ℝ, |n' - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) ∧
          (evalR F n' u = 0 ∨ evalR (pderiv (0 : Fin 2) F) n' u = 0) ∧
          |n - n'| ≤ C * N ^ ((1 : ℝ) / r)
            * u ^ (-(((wdeg q p F : ℝ) - q * r) / (p * r)))) := by
  have hqr : q * r ≤ wdeg q p F := by
    rw [← hmult]
    exact mul_rootMultiplicity_le_wdeg F hF q p hp c
  refine ⟨hqr, ?_⟩
  obtain ⟨ρ0, hρ0, H⟩ := gapFace_local_param F hF q p hq hp c r hr hmult
  obtain ⟨W, hWdef⟩ : ∃ W, W = wdeg q p F := ⟨_, rfl⟩
  rw [← hWdef] at H hqr ⊢
  have hW1 : 1 ≤ W := le_trans (Nat.mul_pos hq hr) hqr
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : ((W : ℝ) - q * r) / p = ((W - q * r : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub hqr]
    push_cast
    ring
  have e2 : ((W : ℝ) - 1) / p = ((W - 1 : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub hW1]
    push_cast
    ring
  have hexp : ∀ u Y : ℝ, (∀ (k : ℕ) (e : ℝ), (Y ^ k) ^ e = u ^ ((k : ℝ) / p * e)) →
      u ^ (-(((W : ℝ) - q * r) / (p * r))) = (Y ^ (W - q * r)) ^ (-((1 : ℝ) / r)) := by
    intro u Y h
    rw [h]
    congr 1
    rw [Nat.cast_sub hqr]
    push_cast
    field_simp
  refine ⟨ρ0, hρ0, fun ρ hρ hρle => ?_⟩
  obtain ⟨Y0, c1, c2, c3, K, K', hY0, hc1, hc2, hc3, hK, hK', L1, L2, L2', La, Lb, L3, L4⟩ :=
    H ρ hρ hρle
  have hY0' : (0 : ℝ) ≤ Y0 := by linarith
  refine ⟨Y0 ^ p, c1, c2, c3, K, K', one_le_pow₀ hY0, hc1, hc2, hc3, hK, hK',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u n hu hwin
    obtain ⟨Y, hY, hYp, hpow, -⟩ := exists_root_param p hp Y0 u hY0 hu
    rw [hpow q] at hwin
    rw [e1, hpow]
    have := L1 Y n hY hwin
    rwa [hYp] at this
  · intro u n hu hwin
    obtain ⟨Y, hY, hYp, hpow, -⟩ := exists_root_param p hp Y0 u hY0 hu
    rw [hpow q] at hwin ⊢
    rw [e2, hpow, hpow]
    have := L2 Y n hY hwin
    rwa [hYp] at this
  · intro hr2 u n hu hwin
    obtain ⟨Y, hY, hYp, hpow, -⟩ := exists_root_param p hp Y0 u hY0 hu
    have hq1 : q + 1 ≤ W := by nlinarith
    have e3 : ((W : ℝ) - q) / p = ((W - q : ℕ) : ℝ) / p := by
      rw [Nat.cast_sub (by omega)]
    have e4 : ((W : ℝ) - q - 1) / p = ((W - q - 1 : ℕ) : ℝ) / p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hpow q] at hwin ⊢
    rw [e3, e4, hpow, hpow]
    have := L2' hr2 Y n hY hwin
    rwa [hYp] at this
  · intro u hu
    obtain ⟨Y, hY, hYp, hpow, -⟩ := exists_root_param p hp Y0 u hY0 hu
    rw [hpow q, hpow W]
    have := La Y hY
    rwa [hYp] at this
  · intro u n hu hwin h0
    obtain ⟨Y, hY, hYp, hpow, hpow'⟩ := exists_root_param p hp Y0 u hY0 hu
    have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hrew : u ^ ((q : ℝ) / p - 1 / (p * r)) = Y ^ q * Y ^ (-((1 : ℝ) / r)) := by
      have h1 := hpow' 1 (-((1 : ℝ) / r))
      rw [pow_one] at h1
      rw [h1, ← hpow q, ← Real.rpow_add hupos]
      congr 1
      push_cast
      field_simp
      ring
    rw [hpow q] at hwin ⊢
    rw [hrew, ← mul_assoc]
    rw [← hYp] at h0
    exact Lb Y n hY hwin h0
  · intro D hD
    obtain ⟨C, hC, HC⟩ := L3 D hD
    refine ⟨C, hC, fun N u hu S hS => ?_⟩
    obtain ⟨Y, hY, hYp, hpow, hpow'⟩ := exists_root_param p hp Y0 u hY0 hu
    rw [hexp u Y hpow']
    refine HC N Y hY S fun n hn => ?_
    have := hS n hn
    rw [hpow q] at this
    rwa [hYp]
  · obtain ⟨C, hC, HC⟩ := L4
    refine ⟨C, hC, fun u n N hu hN hNlt hwin hFn => ?_⟩
    obtain ⟨Y, hY, hYp, hpow, hpow'⟩ := exists_root_param p hp Y0 u hY0 hu
    rw [hpow q] at hwin ⊢
    rw [hpow W] at hNlt
    rw [hexp u Y hpow']
    have := HC Y n N hY hN hNlt hwin (by rwa [hYp])
    rwa [hYp] at this

end FueterPolya

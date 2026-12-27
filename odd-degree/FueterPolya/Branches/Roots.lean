import FueterPolya.Branches.Persist
import FueterPolya.Branches.Squarefree
import FueterPolya.Branches.Deriv

/-!
# Continuous real branches of a bivariate polynomial

For a nonzero `B` the real zeros of `x ↦ B(t, x)` are, for all large `t`, the values of
finitely many continuous functions, each of which is a simple zero of a fixed polynomial `B0`.
-/

namespace FueterPolya

open Polynomial Filter Topology

noncomputable section

theorem exists_pos_le_of_fintype {ι : Type*} [Finite ι] (r : ι → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ δ > 0, ∀ j, δ ≤ r j := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
  · obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r j0, hr j0, fun j => hj0 j (Finset.mem_univ j)⟩

/-- A finite set whose points lie, one each, in small intervals around the values of a
well-separated increasing family is enumerated in increasing order by the points in these
intervals. -/
theorem orderEmbOfFin_near {A' : Finset ℝ} {k : ℕ} {a r : Fin k → ℝ} {ε : ℝ}
    (hrε : ∀ j, r j ≤ ε) (hgap : ∀ i j, i < j → a i + 2 * ε < a j)
    (hex : ∀ j, ∃ x ∈ A', |x - a j| ≤ r j)
    (huniq : ∀ j, ∀ x ∈ A', ∀ y ∈ A', |x - a j| ≤ r j → |y - a j| ≤ r j → x = y)
    (hall : ∀ x ∈ A', ∃ j, |x - a j| ≤ r j) :
    ∃ h : A'.card = k, ∀ j, |A'.orderEmbOfFin h j - a j| ≤ ε := by
  choose f hfmem hfr using hex
  have hmono : StrictMono f := by
    intro i j hij
    have h1 := abs_le.mp (hfr i)
    have h2 := abs_le.mp (hfr j)
    have h3 := hgap i j hij
    have h4 := hrε i
    have h5 := hrε j
    linarith
  have himg : A' = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hall x hx
      exact ⟨j, huniq j _ (hfmem j) _ hx (hfr j) hj⟩
    · rintro ⟨j, rfl⟩
      exact hfmem j
  have hcard : A'.card = k := by
    rw [himg, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, fun j => ?_⟩
  rw [← Finset.orderEmbOfFin_unique hcard hfmem hmono]
  exact le_trans (hfr j) (hrε j)

/-- The finite set of real zeros of `x ↦ Q(t, x)`. -/
def rootSet (Q : Polynomial (Polynomial ℝ)) (t : ℝ) : Finset ℝ :=
  (specialize t Q).roots.toFinset

theorem mem_rootSet {Q : Polynomial (Polynomial ℝ)} {t : ℝ} (h : Q.leadingCoeff.eval t ≠ 0)
    {x : ℝ} : x ∈ rootSet Q t ↔ Q.evalEval t x = 0 := by
  rw [rootSet, Multiset.mem_toFinset, mem_roots (specialize_ne_zero h), IsRoot.def,
    evalEval_eq_eval_specialize]

/-- Local persistence of the ordered list of real zeros. -/
theorem eventually_rootSet_near {Q : Polynomial (Polynomial ℝ)} {t0 : ℝ}
    (hlc : Q.leadingCoeff.eval t0 ≠ 0)
    (hsimple : ∀ x : ℝ, Q.evalEval t0 x = 0 → (derivative Q).evalEval t0 x ≠ 0)
    {k : ℕ} (hk : (rootSet Q t0).card = k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t0, ∃ h : (rootSet Q t).card = k, ∀ j,
      |(rootSet Q t).orderEmbOfFin h j - (rootSet Q t0).orderEmbOfFin hk j| ≤ ε := by
  set a : Fin k → ℝ := fun j => (rootSet Q t0).orderEmbOfFin hk j with ha
  have hamono : StrictMono a := ((rootSet Q t0).orderEmbOfFin hk).strictMono
  have ha0 : ∀ j, Q.evalEval t0 (a j) = 0 := fun j =>
    (mem_rootSet hlc).mp (Finset.orderEmbOfFin_mem _ hk j)
  obtain ⟨γ, hγ, hγgap⟩ : ∃ γ > 0, ∀ i j, i < j → a i + γ ≤ a j := by
    obtain ⟨γ, hγ, h⟩ := exists_pos_le_of_fintype
      (fun p : {p : Fin k × Fin k // p.1 < p.2} => a p.1.2 - a p.1.1)
      (fun p => sub_pos.mpr (hamono p.2))
    refine ⟨γ, hγ, fun i j hij => ?_⟩
    have := h ⟨(i, j), hij⟩
    simp only at this
    linarith
  set ε0 := min ε (γ / 3) with hε0
  have hε0pos : 0 < ε0 := lt_min hε (by linarith)
  have hgap : ∀ i j, i < j → a i + 2 * ε0 < a j := by
    intro i j hij
    have h1 := hγgap i j hij
    have h2 : ε0 ≤ γ / 3 := min_le_right _ _
    linarith
  have hP1 := fun j => eventually_unique_root_near (ha0 j) (hsimple _ (ha0 j)) hε0pos
  choose r hr0 hrε hrev using hP1
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_le_of_fintype r hr0
  have hlc' : ∀ᶠ t in 𝓝 t0, Q.leadingCoeff.eval t ≠ 0 :=
    Q.leadingCoeff.continuous.continuousAt.eventually_ne hlc
  filter_upwards [hlc', Filter.eventually_all.mpr hrev, eventually_roots_near hlc hδ]
    with t ht1 ht2 ht3
  obtain ⟨h, hh⟩ := orderEmbOfFin_near (A' := rootSet Q t) (a := a) (r := r) hrε hgap
    (fun j => by
      obtain ⟨x, hx1, hx2⟩ := (ht2 j).1
      exact ⟨x, (mem_rootSet ht1).mpr hx2, hx1⟩)
    (fun j x hx y hy hxr hyr =>
      (ht2 j).2 x y hxr hyr ((mem_rootSet ht1).mp hx) ((mem_rootSet ht1).mp hy))
    (fun x hx => by
      obtain ⟨x0, hx0, hx0d⟩ := ht3 x ((mem_rootSet ht1).mp hx)
      obtain ⟨j, hj⟩ : ∃ j, a j = x0 := by
        have hmem : x0 ∈ Set.range ((rootSet Q t0).orderEmbOfFin hk) := by
          rw [Finset.range_orderEmbOfFin]
          exact (mem_rootSet hlc).mpr hx0
        exact hmem
      exact ⟨j, by rw [hj]; exact le_trans hx0d.le (hδr j)⟩)
  exact ⟨h, fun j => le_trans (hh j) (min_le_left _ _)⟩

/-- Global continuous enumeration of the real zeros on a half-line on which the leading
coefficient does not vanish and all real zeros are simple. -/
theorem exists_sorted_roots {Q : Polynomial (Polynomial ℝ)} {t1 : ℝ}
    (hlc : ∀ t ≥ t1, Q.leadingCoeff.eval t ≠ 0)
    (hsimple : ∀ t ≥ t1, ∀ x : ℝ, Q.evalEval t x = 0 → (derivative Q).evalEval t x ≠ 0) :
    ∃ (J : ℕ) (ξ : Fin J → ℝ → ℝ), (∀ j, ContinuousOn (ξ j) (Set.Ici t1)) ∧
      ∀ t ≥ t1, ∀ x : ℝ, Q.evalEval t x = 0 ↔ ∃ j, ξ j t = x := by
  have hN : ∀ t ≥ t1, (rootSet Q t).card = (rootSet Q t1).card := by
    intro t ht
    refine isPreconnected_Ici.constant (f := fun t => (rootSet Q t).card) (fun t0 ht0 => ?_)
      ht (Set.mem_Ici.mpr le_rfl)
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.congr (f := fun _ => (rootSet Q t0).card) ?_
    filter_upwards [eventually_rootSet_near (hlc t0 ht0) (hsimple t0 ht0) rfl one_pos]
      with s ⟨h, _⟩
    exact h.symm
  refine ⟨(rootSet Q t1).card,
    fun j t => if h : (rootSet Q t).card = (rootSet Q t1).card then
      (rootSet Q t).orderEmbOfFin h j else 0, fun j => ?_, fun t ht x => ?_⟩
  · intro t0 ht0
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_rootSet_near (hlc t0 ht0) (hsimple t0 ht0) (hN t0 ht0)
      (half_pos hε)] with s ⟨h, hh⟩
    rw [dite_eq_left h, dite_eq_left (hN t0 ht0), Real.dist_eq]
    exact lt_of_le_of_lt (hh j) (half_lt_self hε)
  · simp only [dite_eq_left (hN t ht)]
    rw [← mem_rootSet (hlc t ht), ← Finset.mem_coe,
      ← Finset.range_orderEmbOfFin (rootSet Q t) (hN t ht), Set.mem_range]

/-- **Continuous branches.**  The real zeros of a nonzero bivariate polynomial are, for large
parameter, given by finitely many continuous branches, each a simple zero of an auxiliary
polynomial `B0`. -/
theorem exists_branches {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    ∃ (t1 : ℝ) (J : ℕ) (ξ : Fin J → ℝ → ℝ) (B0 : Polynomial (Polynomial ℝ)),
      (∀ j, ContinuousOn (ξ j) (Set.Ici t1)) ∧
      (∀ t ≥ t1, ∀ x : ℝ, B.evalEval t x = 0 → ∃ j, ξ j t = x) ∧
      (∀ j, ∀ t ≥ t1, B0.evalEval t (ξ j t) = 0 ∧
        (derivative B0).evalEval t (ξ j t) ≠ 0 ∧ B.evalEval t (ξ j t) = 0) := by
  obtain ⟨B0, U, V, H, G, d, e, c, n, hB0, hd, he, hc, hUV, hH, hG⟩ := exists_squarefree_part hB
  have hprod : d * B0.leadingCoeff * e * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd (leadingCoeff_ne_zero.mpr hB0)) he) hc
  obtain ⟨t1, ht1⟩ := exists_forall_ge_eval_ne_zero hprod
  have hne : ∀ t ≥ t1, d.eval t ≠ 0 ∧ B0.leadingCoeff.eval t ≠ 0 ∧ e.eval t ≠ 0 ∧
      c.eval t ≠ 0 := by
    intro t ht
    have := ht1 t ht
    simp only [eval_mul, mul_ne_zero_iff] at this
    tauto
  have hsimple : ∀ t ≥ t1, ∀ x : ℝ, B0.evalEval t x = 0 →
      (derivative B0).evalEval t x ≠ 0 := by
    intro t ht x hx hx'
    have := congrArg (evalEval t x) hUV
    rw [evalEval_add, evalEval_mul, evalEval_mul, hx, hx', evalEval_C] at this
    exact (hne t ht).1 (by linarith)
  obtain ⟨J, ξ, hcont, hroots⟩ := exists_sorted_roots (fun t ht => (hne t ht).2.1) hsimple
  have hB0B : ∀ t ≥ t1, ∀ x : ℝ, B0.evalEval t x = 0 → B.evalEval t x = 0 := by
    intro t ht x hx
    have := congrArg (evalEval t x) hH
    rw [evalEval_mul, evalEval_mul, hx, evalEval_C, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (hne t ht).2.2.1
  have hBB0 : ∀ t ≥ t1, ∀ x : ℝ, B.evalEval t x = 0 → B0.evalEval t x = 0 := by
    intro t ht x hx
    have := congrArg (evalEval t x) hG
    rw [evalEval_mul, evalEval_mul, hx, evalEval_C, evalEval_pow, zero_mul] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (hne t ht).2.2.2)
  refine ⟨t1, J, ξ, B0, hcont, fun t ht x hx => (hroots t ht x).mp (hBB0 t ht x hx),
    fun j t ht => ?_⟩
  have h0 : B0.evalEval t (ξ j t) = 0 := (hroots t ht _).mpr ⟨j, rfl⟩
  exact ⟨h0, hsimple t ht _ h0, hB0B t ht _ h0⟩

/-- **Continuous branches with their derivative towers.** -/
theorem exists_branches_tower {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    ∃ (t1 : ℝ) (J : ℕ) (ξ : Fin J → ℝ → ℝ) (B0 : Polynomial (Polynomial ℝ)),
      (∀ j, ContinuousOn (ξ j) (Set.Ici t1)) ∧
      (∀ t ≥ t1, ∀ x : ℝ, B.evalEval t x = 0 → ∃ j, ξ j t = x) ∧
      (∀ j, ∀ t ≥ t1, B0.evalEval t (ξ j t) = 0 ∧
        (derivative B0).evalEval t (ξ j t) ≠ 0 ∧ B.evalEval t (ξ j t) = 0) ∧
      ∀ j, ∃ Ξ : ℕ → ℝ → ℝ, Ξ 0 = ξ j ∧ (∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t) ∧
        ∀ i, ∃ (S : Polynomial (Polynomial ℝ)) (k : ℕ), ∀ t > t1,
          Ξ i t = S.evalEval t (ξ j t) / (derivative B0).evalEval t (ξ j t) ^ k := by
  obtain ⟨t1, J, ξ, B0, hcont, hall, hbr⟩ := exists_branches hB
  exact ⟨t1, J, ξ, B0, hcont, hall, hbr, fun j =>
    exists_derivative_tower (hcont j) (fun t ht => (hbr j t ht).1) (fun t ht => (hbr j t ht).2.1)⟩

end

end FueterPolya

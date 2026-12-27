import FueterPolya.DegreeFive.Counting
import FueterPolya.DegreeFive.Coeffs
import FueterPolya.Progression

/-!
# Sign and row facts for admissible coefficient tables

Consequences of the admissibility package: the restriction to a polynomial curve lying in the
cone has a nonnegative leading coefficient; the top form is nonnegative on the slope interval of
the cone; the first nonvanishing coefficient of the top form at the axis is positive (and sits in
an even position when both sides of the axis are available); every allowed row is a polynomial of
degree at least two with positive leading coefficient, which gives a power saving on finitely many
rows; the same degree and sign information holds along parabolic level curves; and several sign
statements for individual coefficients.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {s₀ δ₀ : ℝ} {os : Bool}

/-! ## Auxiliary facts -/

/-- Real evaluation of a rational polynomial at a rational point. -/
theorem aeval_ratCast_eq (p : ℚ[X]) (r : ℚ) : aeval (r : ℝ) p = ((p.eval r : ℚ) : ℝ) := by
  rw [← eq_ratCast (algebraMap ℚ ℝ) r, aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]

/-- Real evaluation of the restriction to a curve. -/
theorem aeval_pcomp (a : Coeffs) (A B : ℚ[X]) (x : ℝ) :
    aeval x (pcomp a A B) = pval a (aeval x A) (aeval x B) := by
  simp [pcomp, pval]

/-- Real evaluation of a dehomogenised form as an explicit sum. -/
theorem aeval_form (a : Coeffs) (k : ℕ) (s : ℝ) :
    aeval s (form a k) = ∑ i ∈ range (k + 1), (a (k - i) i : ℝ) * s ^ i := by
  simp [form]

/-- Rational evaluation of a row coefficient polynomial as an explicit sum. -/
theorem eval_co (a : Coeffs) (j : ℕ) (u : ℚ) :
    (co a j).eval u = ∑ i ∈ range (6 - j), a j i * u ^ i := by
  simp [co, eval_finsetSum]

/-- The coefficients of a row polynomial. -/
theorem coeff_pcomp_row (a : Coeffs) (u : ℚ) (k : ℕ) :
    (pcomp a X (C u)).coeff k = if k < 6 then (co a k).eval u else 0 := by
  rw [pcomp_row, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- A degree bound for a row polynomial from the vanishing of its upper coefficients. -/
theorem natDegree_pcomp_row_le (a : Coeffs) (u : ℚ) (d : ℕ)
    (hz : ∀ k, d < k → k < 6 → (co a k).eval u = 0) : (pcomp a X (C u)).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_pcomp_row]
  split_ifs with h6
  · exact hz N hN h6
  · rfl

/-- If the leading coefficient is nonnegative, so is the coefficient at any degree bound. -/
theorem coeff_nonneg_of_leadingCoeff_nonneg (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (hl : 0 ≤ p.leadingCoeff) : 0 ≤ p.coeff d := by
  rcases hd.eq_or_lt with h | h
  · rw [← h]; exact hl
  · rw [coeff_eq_zero_of_natDegree_lt h]

/-- A continuous function positive at the origin is positive near the origin. -/
theorem pos_near_zero (G : ℝ → ℝ) (hG : Continuous G) (h0 : 0 < G 0) :
    ∃ η > 0, ∀ s : ℝ, |s| < η → 0 < G s := by
  have hopen : IsOpen {x : ℝ | 0 < G x} := isOpen_lt continuous_const hG
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨η, hη, fun s hs => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact hs

/-- A finite union of sets with a power saving has a power saving. -/
theorem powerSaving_biUnion {ι β : Type*} {F : ι → ℝ} (s : Finset β) (T : β → Set ι)
    (h : ∀ b ∈ s, PowerSaving F (T b)) : PowerSaving F (⋃ b ∈ s, T b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PowerSaving.empty (F := F))
  | insert b s hb ih =>
    rw [Finset.set_biUnion_insert]
    exact (h b (Finset.mem_insert_self b s)).union
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- A rational quadratic with positive leading coefficient eventually dominates any fixed
multiple of the absolute value of its argument, in both directions. -/
theorem quad_dominates (g : ℚ[X]) (hg : g.natDegree = 2) (hlead : 0 < g.leadingCoeff) (δ : ℚ)
    (hδ : 0 < δ) : ∃ M : ℚ, 1 ≤ M ∧ ∀ x : ℚ, M ≤ |x| → |x| ≤ δ * g.eval x := by
  have hc2 : 0 < g.coeff 2 := by rwa [leadingCoeff, hg] at hlead
  have hev : ∀ x, g.eval x = g.coeff 0 + g.coeff 1 * x + g.coeff 2 * x ^ 2 := by
    intro x
    rw [eval_eq_sum_range, hg]
    simp [Finset.sum_range_succ]
  have hq : 0 ≤ (|g.coeff 1| + |g.coeff 0| + δ⁻¹) / g.coeff 2 := by positivity
  refine ⟨(|g.coeff 1| + |g.coeff 0| + δ⁻¹) / g.coeff 2 + 1, by linarith, fun x hx => ?_⟩
  have hy1 : 1 ≤ |x| := by linarith
  have hy0 : 0 ≤ |x| := abs_nonneg x
  have h1 : |g.coeff 1| + |g.coeff 0| + δ⁻¹ ≤ g.coeff 2 * (|x| - 1) := by
    have : (|g.coeff 1| + |g.coeff 0| + δ⁻¹) / g.coeff 2 ≤ |x| - 1 := by linarith
    rw [div_le_iff₀ hc2] at this
    linarith
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h2 : -(|g.coeff 1| * |x|) ≤ g.coeff 1 * x := by
    rw [← abs_mul]; exact neg_abs_le _
  have h3 : -|g.coeff 0| ≤ g.coeff 0 := neg_abs_le _
  have h5 := mul_le_mul_of_nonneg_right h1 hy0
  have h6 : 0 ≤ g.coeff 2 * |x| := mul_nonneg hc2.le hy0
  have h7 : |g.coeff 0| ≤ |g.coeff 0| * |x| := le_mul_of_one_le_right (abs_nonneg _) hy1
  have h4 : δ⁻¹ * |x| ≤ g.eval x := by
    rw [hev, hx2]
    nlinarith
  calc |x| = δ * (δ⁻¹ * |x|) := by field_simp
    _ ≤ δ * g.eval x := mul_le_mul_of_nonneg_left h4 hδ.le

/-! ## Leading coefficients along curves -/

/-- Along a polynomial curve that eventually lies in the cone, the restricted polynomial has a
nonnegative leading coefficient. -/
theorem Adm.leadingCoeff_nonneg (h : Adm a s₀ δ₀ os) (A B : ℚ[X])
    (hc : ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone s₀ δ₀ os,
      A.eval (t : ℚ) = (z.1 : ℚ) ∧ B.eval (t : ℚ) = (z.2 : ℚ)) :
    0 ≤ (pcomp a A B).leadingCoeff := by
  have hev : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ (pcomp a A B).eval (t : ℚ) := by
    filter_upwards [hc] with t ht
    obtain ⟨z, hz, h1, h2⟩ := ht
    have h0 := h.nonneg z hz
    have e : pv a z = ((pvalQ a (z.1 : ℚ) (z.2 : ℚ) : ℚ) : ℝ) := by
      rw [← pval_ratCast]; simp [pv]
    rw [e] at h0
    rw [eval_pcomp, h1, h2]
    exact_mod_cast h0
  by_contra hneg
  rw [not_le] at hneg
  by_cases hdeg : 0 < (pcomp a A B).degree
  · have ht := ((pcomp a A B).tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    obtain ⟨t, h1, h2⟩ := ((ht.eventually (Filter.eventually_lt_atBot 0)).and hev).exists
    exact absurd h1 (not_lt.2 h2)
  · have hC := eq_C_of_degree_le_zero (not_lt.1 hdeg)
    obtain ⟨t, ht⟩ := hev.exists
    rw [hC, eval_C] at ht
    rw [hC, leadingCoeff_C] at hneg
    exact absurd hneg (not_lt.2 ht)

/-- The top form is nonnegative at every rational slope of the cone. -/
theorem Adm.form5_nonneg_rat (h : Adm a s₀ δ₀ os) (r : ℚ) (hr : |(r : ℝ) - s₀| ≤ δ₀)
    (hos : os = true → 0 ≤ r) : 0 ≤ (form a 5).eval r := by
  have hn0 : 0 < r.den := r.den_pos
  have hur : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
  have hurR : (r.num : ℝ) = r * r.den := by exact_mod_cast hur
  have hc : ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone s₀ δ₀ os,
      (C (r.den : ℚ) * X ^ 1).eval (t : ℚ) = (z.1 : ℚ) ∧
        (C (r.num : ℚ) * X ^ 1).eval (t : ℚ) = (z.2 : ℚ) := by
    refine Filter.eventually_atTop.2 ⟨1, fun t ht =>
      ⟨((r.den : ℤ) * t, r.num * t), ⟨?_, ?_, ?_⟩, by simp, by simp⟩⟩
    · exact mul_pos (by exact_mod_cast hn0) (by exact_mod_cast ht)
    · have hnt : (0 : ℝ) ≤ (r.den : ℝ) * t := by positivity
      have e : ((r.num * (t : ℤ) : ℤ) : ℝ) - s₀ * (((r.den : ℤ) * (t : ℤ) : ℤ) : ℝ)
          = ((r : ℝ) - s₀) * ((r.den : ℝ) * t) := by
        push_cast; rw [hurR]; ring
      have e' : δ₀ * (((r.den : ℤ) * (t : ℤ) : ℤ) : ℝ) = δ₀ * ((r.den : ℝ) * t) := by
        push_cast; ring
      show |((r.num * (t : ℤ) : ℤ) : ℝ) - s₀ * (((r.den : ℤ) * (t : ℤ) : ℤ) : ℝ)|
        ≤ δ₀ * (((r.den : ℤ) * (t : ℤ) : ℤ) : ℝ)
      rw [e, e', abs_mul, abs_of_nonneg hnt]
      exact mul_le_mul_of_nonneg_right hr hnt
    · intro ho
      exact mul_nonneg (Rat.num_nonneg.2 (hos ho)) (Int.natCast_nonneg t)
  have hl := h.leadingCoeff_nonneg _ _ hc
  have hPe := pcomp_monomial a (r.den : ℚ) (r.num : ℚ) 1 1
  have hdeg : (pcomp a (C (r.den : ℚ) * X ^ 1) (C (r.num : ℚ) * X ^ 1)).natDegree ≤ 5 := by
    rw [hPe]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj =>
      natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  have h5 := coeff_nonneg_of_leadingCoeff_nonneg _ 5 hdeg hl
  have hcoef : (pcomp a (C (r.den : ℚ) * X ^ 1) (C (r.num : ℚ) * X ^ 1)).coeff 5
      = (r.den : ℚ) ^ 5 * (form a 5).eval r := by
    rw [hPe]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, form, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [hur]
    ring
  rw [hcoef] at h5
  have hpos : (0 : ℚ) < (r.den : ℚ) ^ 5 := by positivity
  by_contra hneg
  exact absurd h5 (not_le.2 (mul_neg_of_pos_of_neg hpos (not_le.1 hneg)))

/-- The top form is nonnegative at every real slope of the cone. -/
theorem Adm.form5_nonneg (h : Adm a s₀ δ₀ os) (s : ℝ) (hs : |s - s₀| ≤ δ₀)
    (hos : os = true → 0 ≤ s) : 0 ≤ aeval s (form a 5) := by
  by_contra hneg
  rw [not_le] at hneg
  have hcont : Continuous fun x : ℝ => aeval x (form a 5) := Polynomial.continuous_aeval _
  have hopen : IsOpen {x : ℝ | aeval x (form a 5) < 0} := isOpen_lt hcont continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen s hneg
  have hδ := h.pos
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have key : ∃ r : ℚ, |(r : ℝ) - s| < ε ∧ |(r : ℝ) - s₀| ≤ δ₀ ∧ (os = true → (0 : ℝ) ≤ r) := by
    rcases lt_or_ge (s - s₀) δ₀ with hlt | hge
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s < min (s + ε) (s₀ + δ₀) from
        lt_min (by linarith) (by linarith))
      have hr3 := lt_of_lt_of_le hr2 (min_le_left _ _)
      have hr4 := lt_of_lt_of_le hr2 (min_le_right _ _)
      refine ⟨r, ?_, ?_, fun ho => ?_⟩
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · linarith [hos ho]
    · by_cases hs0 : s = 0
      · refine ⟨0, ?_, ?_, fun _ => ?_⟩
        · simpa [hs0] using hε
        · rw [hs0] at hs; simpa using hs
        · simp
      · have hpos : os = true → 0 < s := fun ho => lt_of_le_of_ne (hos ho) (Ne.symm hs0)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
          (show max (max (s - ε) (s₀ - δ₀)) (if os = true then 0 else s - 1) < s from
            max_lt (max_lt (by linarith) (by linarith)) (by
              split_ifs with ho
              · exact hpos ho
              · linarith))
        have hr3 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hr1
        have hr4 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hr1
        have hr5 := lt_of_le_of_lt (le_max_right _ _) hr1
        refine ⟨r, ?_, ?_, fun ho => ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · simp only [ho, ↓reduceIte] at hr5; exact hr5.le
  obtain ⟨r, h1, h2, h3⟩ := key
  have hnn := h.form5_nonneg_rat r h2 (fun ho => by exact_mod_cast h3 ho)
  have hlt : aeval (r : ℝ) (form a 5) < 0 :=
    hball (show (r : ℝ) ∈ Metric.ball s ε by rwa [Metric.mem_ball, Real.dist_eq])
  rw [aeval_ratCast_eq] at hlt
  have : ((0 : ℚ) : ℝ) ≤ (((form a 5).eval r : ℚ) : ℝ) := by exact_mod_cast hnn
  rw [Rat.cast_zero] at this
  exact absurd hlt (not_lt.2 this)

/-- At the axis, the first nonvanishing coefficient of the top form is positive, and when both
sides of the axis belong to the cone it sits in an even position. -/
theorem Adm.top_sign (h : Adm a 0 δ₀ os) (m : ℕ) (hm : m ≤ 5)
    (hz : ∀ i < m, a (5 - i) i = 0) (hne : a (5 - m) m ≠ 0) :
    0 < a (5 - m) m ∧ (os = false → Even m) := by
  set G : ℝ → ℝ := fun s =>
    ∑ i ∈ range 6, (if m ≤ i then (a (5 - i) i : ℝ) else 0) * s ^ (i - m) with hGdef
  have hfac : ∀ s : ℝ, aeval s (form a 5) = s ^ m * G s := by
    intro s
    rw [aeval_form]
    simp only [hGdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : m ≤ i
    · simp only [hi, ↓reduceIte]
      have : s ^ i = s ^ m * s ^ (i - m) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · simp only [hi, ↓reduceIte, hz i (not_le.1 hi)]; simp
  have hG0 : G 0 = (a (5 - m) m : ℝ) := by
    simp only [hGdef]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi
      by_cases hmi : m ≤ i
      · have : i - m ≠ 0 := by omega
        simp [zero_pow this]
      · simp [hmi]
    · intro hm'
      exact absurd (Finset.mem_range.2 (by omega)) hm'
  have hGc : Continuous G := by
    simp only [hGdef]
    fun_prop
  have hδ := h.pos
  have hge : (0 : ℝ) ≤ a (5 - m) m := by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨η, hη, hηs⟩ := pos_near_zero (fun s => -G s) hGc.neg (by simpa [hG0] using hneg)
    have hs0 : 0 < min (η / 2) δ₀ := lt_min (by linarith) hδ
    have hsη : |min (η / 2) δ₀| < η := by
      rw [abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := h.form5_nonneg (min (η / 2) δ₀)
      (by rw [sub_zero, abs_of_pos hs0]; exact min_le_right _ _) (fun _ => hs0.le)
    rw [hfac] at h1
    have h2 := hηs _ hsη
    have h3 : 0 < min (η / 2) δ₀ ^ m := pow_pos hs0 m
    nlinarith
  have hpos : (0 : ℝ) < a (5 - m) m :=
    lt_of_le_of_ne hge (Ne.symm (by exact_mod_cast hne))
  refine ⟨by exact_mod_cast hpos, fun ho => ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨η, hη, hηs⟩ := pos_near_zero G hGc (by rw [hG0]; exact hpos)
  have hs0 : 0 < min (η / 2) δ₀ := lt_min (by linarith) hδ
  have hsη : |(-min (η / 2) δ₀)| < η := by
    rw [abs_neg, abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := h.form5_nonneg (-min (η / 2) δ₀)
    (by rw [sub_zero, abs_neg, abs_of_pos hs0]; exact min_le_right _ _)
    (fun ho' => by rw [ho] at ho'; cases ho')
  rw [hfac] at h1
  have h2 := hηs _ hsη
  have h3 : (-min (η / 2) δ₀) ^ m < 0 := hodd.pow_neg (by linarith)
  nlinarith

/-! ## Rows -/

/-- Every allowed row is a polynomial in the height of degree at least two with positive leading
coefficient. -/
theorem Adm.row (h : Adm a 0 δ₀ os) (u : ℤ) (hu : os = true → 0 ≤ u) :
    2 ≤ (pcomp a X (C (u : ℚ))).natDegree ∧ 0 < (pcomp a X (C (u : ℚ))).leadingCoeff := by
  have hc : ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone 0 δ₀ os,
      (X : ℚ[X]).eval (t : ℚ) = (z.1 : ℚ) ∧ (C (u : ℚ)).eval (t : ℚ) = (z.2 : ℚ) := by
    obtain ⟨T, hT⟩ := exists_nat_gt (|(u : ℝ)| / δ₀)
    refine Filter.eventually_atTop.2 ⟨T + 1, fun t ht =>
      ⟨((t : ℤ), u), ⟨?_, ?_, hu⟩, by simp, by simp⟩⟩
    · show (0 : ℤ) < (t : ℤ)
      omega
    · have h1 : |(u : ℝ)| / δ₀ < t := hT.trans_le (by exact_mod_cast (by omega : T ≤ t))
      rw [div_lt_iff₀ h.pos] at h1
      show |(u : ℝ) - 0 * ((t : ℤ) : ℝ)| ≤ δ₀ * ((t : ℤ) : ℝ)
      rw [zero_mul, sub_zero, Int.cast_natCast]
      linarith
  have hdeg := h.curve X (C (u : ℚ)) (by simp) hc
  have hl := h.leadingCoeff_nonneg X (C (u : ℚ)) hc
  refine ⟨hdeg, lt_of_le_of_ne hl (Ne.symm ?_)⟩
  rw [Ne, leadingCoeff_eq_zero]
  intro h0
  rw [h0] at hdeg
  simp at hdeg

/-- A single row of the cone has a power saving. -/
theorem Adm.powerSaving_row (h : Adm a 0 δ₀ os) (u : ℤ) :
    PowerSaving (pv a) {z | z ∈ cone 0 δ₀ os ∧ z.2 = u} := by
  by_cases hu : os = true → 0 ≤ u
  · obtain ⟨hdeg, hl⟩ := h.row u hu
    obtain ⟨c, hc, K, hK⟩ := poly_ge_sq _ hdeg hl 0
    refine powerSaving_of_rows_swap (fun _ => 0) c (K + c * |(u : ℝ)| ^ 3) hc 3 2
      (by norm_num) (by norm_num) (by norm_num) ?_
    rintro ⟨n, v⟩ ⟨⟨hn, -, -⟩, hv⟩
    have hv' : v = u := hv
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast (le_of_lt hn : (0 : ℤ) ≤ n)
    have h1 := hK n (by linarith)
    rw [aeval_pcomp] at h1
    have e : pv a (n, v) = pval a n u := by rw [hv']; rfl
    have e' : pval a (aeval (n : ℝ) (X : ℚ[X])) (aeval (n : ℝ) (C (u : ℚ))) = pval a n u := by
      simp
    rw [e'] at h1
    have h2 : 0 ≤ c * (n : ℝ) ^ 2 := by positivity
    have h3 : 0 ≤ c * |(u : ℝ)| ^ 3 := by positivity
    rw [e]
    constructor
    · show c * |(v : ℝ)| ^ 3 - (K + c * |(u : ℝ)| ^ 3) ≤ pval a n u
      rw [hv']; linarith
    · show c * |(n : ℝ) - 0| ^ 2 - (K + c * |(u : ℝ)| ^ 3) ≤ pval a n u
      rw [sub_zero, sq_abs]; linarith
  · refine PowerSaving.empty.mono ?_
    rintro z ⟨⟨-, -, hz⟩, hv⟩
    exact hu fun ho => by
      have hv' : z.2 = u := hv
      rw [← hv']; exact hz ho

/-- Finitely many rows of the cone have a power saving. -/
theorem Adm.powerSaving_rows (h : Adm a 0 δ₀ os) (U : ℕ) :
    PowerSaving (pv a) {z | z ∈ cone 0 δ₀ os ∧ |z.2| ≤ U} := by
  refine (powerSaving_biUnion (Finset.Icc (-(U : ℤ)) U)
    (fun u => {z | z ∈ cone 0 δ₀ os ∧ z.2 = u}) fun u _ => h.powerSaving_row u).mono ?_
  rintro z ⟨hz, hU⟩
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
  exact ⟨z.2, abs_le.1 hU, hz, rfl⟩

/-! ## Level curves -/

/-- An arithmetic progression of transverse coordinates, in either direction, along which a
parabola through a lattice point stays in the lattice and eventually in the cone. -/
theorem Adm.level_curve (h : Adm a 0 δ₀ os) (g : ℚ[X]) (hg : g.natDegree = 2)
    (hlead : 0 < g.leadingCoeff) (n₁ u₁ : ℤ) (hpt : g.eval (u₁ : ℚ) = n₁) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hos : os = true → σ = 1) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ t : ℕ in Filter.atTop, ∃ z ∈ cone 0 δ₀ os,
      (g.comp (C ((σ : ℚ) * D) * X + C (u₁ : ℚ))).eval (t : ℚ) = (z.1 : ℚ) ∧
      ((X : ℚ[X]).comp (C ((σ : ℚ) * D) * X + C (u₁ : ℚ))).eval (t : ℚ) = (z.2 : ℚ) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn h.pos
  have hδ0' : (0 : ℚ) < δ := by exact_mod_cast hδ0
  obtain ⟨M, hM1, hM⟩ := quad_dominates g hg hlead δ hδ0'
  obtain ⟨D, hD, hprog⟩ := exists_progression_int (g.comp (C (σ : ℚ) * X + C (u₁ : ℚ)))
  refine ⟨D, hD, Filter.eventually_atTop.2 ⟨⌈M⌉₊ + u₁.natAbs, fun t ht => ?_⟩⟩
  obtain ⟨k, hk⟩ := hprog 0 t
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, Nat.cast_zero, zero_add,
    mul_zero] at hk
  rw [hpt] at hk
  have hvq : ((σ * D * t + u₁ : ℤ) : ℚ) = (σ : ℚ) * (D * t) + u₁ := by push_cast; ring
  have hgv : g.eval ((σ * D * t + u₁ : ℤ) : ℚ) = ((n₁ + k : ℤ) : ℚ) := by
    rw [hvq, hk]; push_cast; ring
  have hDt : (t : ℤ) ≤ D * t := by exact_mod_cast Nat.le_mul_of_pos_left t hD
  have ht' : ((⌈M⌉₊ : ℕ) : ℤ) + |u₁| ≤ t := by
    rw [← Int.natCast_natAbs]; exact_mod_cast ht
  have hlow : (D : ℤ) * t - |u₁| ≤ |σ * D * t + u₁| := by
    rcases hσ with rfl | rfl
    · have := neg_abs_le u₁
      have := le_abs_self (1 * (D : ℤ) * t + u₁)
      linarith
    · have := le_abs_self u₁
      have := neg_abs_le (-1 * (D : ℤ) * t + u₁)
      linarith
  have hMv : M ≤ |((σ * D * t + u₁ : ℤ) : ℚ)| := by
    have h1 : ((⌈M⌉₊ : ℕ) : ℤ) ≤ |σ * D * t + u₁| := by linarith
    have h2 : (((⌈M⌉₊ : ℕ) : ℤ) : ℚ) ≤ ((|σ * D * t + u₁| : ℤ) : ℚ) := by exact_mod_cast h1
    rw [Int.cast_abs, Int.cast_natCast] at h2
    exact (Nat.le_ceil M).trans h2
  have hdom := hM _ hMv
  rw [hgv] at hdom
  have hposq : (0 : ℚ) < ((n₁ + k : ℤ) : ℚ) := by
    have : (0 : ℚ) < δ * ((n₁ + k : ℤ) : ℚ) := by linarith
    exact (mul_pos_iff_of_pos_left hδ0').1 this
  have hpos : (0 : ℤ) < n₁ + k := by exact_mod_cast hposq
  refine ⟨(n₁ + k, σ * D * t + u₁), ⟨hpos, ?_, ?_⟩, ?_, ?_⟩
  · have hposR : (0 : ℝ) < ((n₁ + k : ℤ) : ℝ) := by exact_mod_cast hpos
    have hdomR : |((σ * D * t + u₁ : ℤ) : ℝ)| ≤ (δ : ℝ) * ((n₁ + k : ℤ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 hdom
      push_cast at this ⊢
      exact this
    show |((σ * D * t + u₁ : ℤ) : ℝ) - 0 * ((n₁ + k : ℤ) : ℝ)| ≤ δ₀ * ((n₁ + k : ℤ) : ℝ)
    rw [zero_mul, sub_zero]
    exact hdomR.trans (mul_le_mul_of_nonneg_right hδ.le hposR.le)
  · intro ho
    show (0 : ℤ) ≤ σ * D * t + u₁
    rw [hos ho]
    have := neg_abs_le u₁
    have := abs_nonneg u₁
    have : (0 : ℤ) ≤ (⌈M⌉₊ : ℕ) := Int.natCast_nonneg _
    linarith
  · show (g.comp (C ((σ : ℚ) * D) * X + C (u₁ : ℚ))).eval (t : ℚ) = ((n₁ + k : ℤ) : ℚ)
    rw [← hgv, hvq]
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1; ring
  · show ((X : ℚ[X]).comp (C ((σ : ℚ) * D) * X + C (u₁ : ℚ))).eval (t : ℚ)
      = ((σ * D * t + u₁ : ℤ) : ℚ)
    rw [hvq]
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    ring

/-- Along a parabolic level curve through a lattice point, the restricted polynomial has degree
at least two and a nonnegative leading coefficient at the positive end, and also at the negative
end when both sides of the axis belong to the cone. -/
theorem Adm.level (h : Adm a 0 δ₀ os) (g : ℚ[X]) (hg : g.natDegree = 2)
    (hlead : 0 < g.leadingCoeff) (n₁ u₁ : ℤ) (hpt : g.eval (u₁ : ℚ) = n₁) :
    2 ≤ (pcomp a g X).natDegree ∧ 0 ≤ (pcomp a g X).leadingCoeff ∧
      (os = false → 0 ≤ ((pcomp a g X).comp (-X)).leadingCoeff) := by
  have aux : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → (os = true → σ = 1) →
      2 ≤ (pcomp a g X).natDegree ∧
        0 ≤ (pcomp a g X).leadingCoeff * (σ : ℚ) ^ (pcomp a g X).natDegree := by
    intro σ hσ hos
    obtain ⟨D, hD, hc⟩ := h.level_curve g hg hlead n₁ u₁ hpt σ hσ hos
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    have hσ0 : (σ : ℚ) * D ≠ 0 := by
      rcases hσ with rfl | rfl <;> simp [hD'.ne']
    have hLdeg : (C ((σ : ℚ) * D) * X + C (u₁ : ℚ)).natDegree = 1 := natDegree_linear hσ0
    have hLlead : (C ((σ : ℚ) * D) * X + C (u₁ : ℚ)).leadingCoeff = (σ : ℚ) * D :=
      leadingCoeff_linear hσ0
    have hcurve := h.curve _ _ (by rw [X_comp, hLdeg]; simp) hc
    have hlc := h.leadingCoeff_nonneg _ _ hc
    rw [pcomp_comp] at hcurve hlc
    rw [natDegree_comp, hLdeg, mul_one] at hcurve
    rw [leadingCoeff_comp (by rw [hLdeg]; exact one_ne_zero), hLlead, mul_pow, ← mul_assoc]
      at hlc
    refine ⟨hcurve, ?_⟩
    have hDpos : (0 : ℚ) < (D : ℚ) ^ (pcomp a g X).natDegree := by positivity
    by_contra hneg
    exact absurd hlc (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hneg) hDpos))
  obtain ⟨hdeg, h1⟩ := aux 1 (Or.inl rfl) (fun _ => rfl)
  refine ⟨hdeg, by simpa using h1, fun ho => ?_⟩
  obtain ⟨-, h2⟩ := aux (-1) (Or.inr rfl) (fun ho' => by rw [ho] at ho'; cases ho')
  rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
    leadingCoeff_neg, leadingCoeff_X]
  simpa using h2

/-! ## Coefficient corollaries -/

/-- If the coefficient of `n ^ 5` vanishes, the coefficient of `n ^ 4` is nonnegative. -/
theorem Adm.n4_coeff_nonneg (h : Adm a 0 δ₀ os) (h50 : a 5 0 = 0) : 0 ≤ a 4 0 := by
  obtain ⟨-, hl⟩ := h.row 0 (fun _ => le_rfl)
  have hd : (pcomp a X (C ((0 : ℤ) : ℚ))).natDegree ≤ 4 := by
    refine natDegree_pcomp_row_le a _ 4 fun k hk hk6 => ?_
    have : k = 5 := by omega
    subst this
    simp [eval_co, h50]
  have h4 := coeff_nonneg_of_leadingCoeff_nonneg _ 4 hd hl.le
  rw [coeff_pcomp_row] at h4
  simpa [eval_co, Finset.sum_range_succ] using h4

/-- If the coefficients of `n ^ 5` and `n ^ 4` vanish identically, the coefficient of `n ^ 3`
is nonnegative on every allowed row. -/
theorem Adm.n3_coeff_nonneg (h : Adm a 0 δ₀ os) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0)
    (h41 : a 4 1 = 0) (h32 : a 3 2 = 0) (u : ℤ) (hu : os = true → 0 ≤ u) :
    0 ≤ a 3 1 * u + a 3 0 := by
  obtain ⟨-, hl⟩ := h.row u hu
  have hd : (pcomp a X (C (u : ℚ))).natDegree ≤ 3 := by
    refine natDegree_pcomp_row_le a _ 3 fun k hk hk6 => ?_
    interval_cases k
    · simp [eval_co, Finset.sum_range_succ, h40, h41]
    · simp [eval_co, h50]
  have h3 := coeff_nonneg_of_leadingCoeff_nonneg _ 3 hd hl.le
  rw [coeff_pcomp_row] at h3
  simp [eval_co, Finset.sum_range_succ, h32] at h3
  linarith

/-- When both sides of the axis belong to the cone, the linear part of the coefficient of
`n ^ 3` vanishes. -/
theorem Adm.n3_lin_eq_zero (h : Adm a 0 δ₀ false) (h50 : a 5 0 = 0) (h40 : a 4 0 = 0)
    (h41 : a 4 1 = 0) (h32 : a 3 2 = 0) : a 3 1 = 0 := by
  by_contra hne
  have hp : 0 < |a 3 1| := abs_pos.2 hne
  obtain ⟨k, hk⟩ := exists_nat_gt (a 3 0 / |a 3 1|)
  rw [div_lt_iff₀ hp] at hk
  have h1 := h.n3_coeff_nonneg h50 h40 h41 h32 (k : ℤ) (by simp)
  have h2 := h.n3_coeff_nonneg h50 h40 h41 h32 (-(k : ℤ)) (by simp)
  push_cast at h1 h2
  rcases abs_cases (a 3 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hk <;> nlinarith

/-- In high multiplicity with vanishing coefficient of `n ^ 3`, the coefficient of `n ^ 2` is
positive on every allowed row. -/
theorem Adm.co2_pos (h : Adm a 0 δ₀ os) (hm : HighMult a) (hd : a 3 1 = 0) (he : a 3 0 = 0)
    (u : ℤ) (hu : os = true → 0 ≤ u) : 0 < (co a 2).eval (u : ℚ) := by
  obtain ⟨hdeg, hl⟩ := h.row u hu
  have hle : (pcomp a X (C (u : ℚ))).natDegree ≤ 2 := by
    refine natDegree_pcomp_row_le a _ 2 fun k hk hk6 => ?_
    interval_cases k
    · simp [eval_co, Finset.sum_range_succ, hd, he, hm.h32]
    · simp [eval_co, Finset.sum_range_succ, hm.h40, hm.h41]
    · simp [eval_co, hm.h50]
  have heq : (pcomp a X (C (u : ℚ))).natDegree = 2 := le_antisymm hle hdeg
  rw [leadingCoeff, heq, coeff_pcomp_row] at hl
  simpa using hl

/-- In the situation of `Adm.co2_pos` the coefficient of `n ^ 2` is bounded below on allowed
rows by the reciprocal of a common denominator. -/
theorem Adm.co2_ge (h : Adm a 0 δ₀ os) (hm : HighMult a) (hd : a 3 1 = 0) (he : a 3 0 = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ u : ℤ, (os = true → 0 ≤ u) → (1 : ℚ) / D ≤ (co a 2).eval (u : ℚ) := by
  obtain ⟨D, fz, hD, hfz⟩ := exists_int_multiple_poly (co a 2)
  refine ⟨D, hD, fun u hu => ?_⟩
  have hpos := h.co2_pos hm hd he u hu
  have key : (D : ℚ) * (co a 2).eval (u : ℚ) = ((fz.eval u : ℤ) : ℚ) := by
    have h1 := congrArg (Polynomial.eval (u : ℚ)) hfz
    rw [eval_mul, eval_C] at h1
    rw [← h1, ← eq_intCast (Int.castRingHom ℚ) u, eval_map, eval₂_at_apply]
    simp
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have h0 : (0 : ℚ) < ((fz.eval u : ℤ) : ℚ) := by rw [← key]; positivity
  have h1 : (1 : ℚ) ≤ ((fz.eval u : ℤ) : ℚ) := by
    have : (0 : ℤ) < fz.eval u := by exact_mod_cast h0
    exact_mod_cast (by omega : (1 : ℤ) ≤ fz.eval u)
  rw [div_le_iff₀ hD']
  linarith

end FueterPolya.DegreeFive

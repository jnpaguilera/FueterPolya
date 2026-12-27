import FueterPolya.Progression
import FueterPolya.Odd.ChartOps

/-!
# Polynomial curves and rows in a chart

The restriction of an injective natural-valued polynomial to a nonconstant polynomial curve of
a chart through lattice points has degree at least two.  Consequently the rows of a half-state
have power-saving counts, and the polynomial of a half-state contains a monomial of degree at
least two in the second variable.
-/

noncomputable section

namespace FueterPolya

open Polynomial

/-- Restriction to a constant curve is a constant polynomial. -/
theorem aeval_C_pair (Q : Poly2) (α β : ℚ) :
    MvPolynomial.aeval ![(C α : ℚ[X]), C β] Q = C (MvPolynomial.eval ![α, β] Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    fin_cases i <;> simp

/-- Restriction to a curve given in chart coordinates. -/
theorem aeval_chart_pair (e : Chart) (a b : ℚ[X]) (Q : Poly2) :
    MvPolynomial.aeval ![MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 0)),
      MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 1))] Q = MvPolynomial.aeval ![a, b] (e Q) := by
  have h : (MvPolynomial.aeval ![a, b] : Poly2 →ₐ[ℚ] ℚ[X]).comp (e : Poly2 →ₐ[ℚ] Poly2)
      = MvPolynomial.aeval ![MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 0)),
          MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 1))] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact (DFunLike.congr_fun h Q).symm

/-- The restriction of an injective natural-valued polynomial to a nonconstant polynomial curve
of a chart through quadrant lattice points has degree at least two. -/
theorem two_le_natDegree_aeval_chart {P : Poly2} (hN : NatValued P) (hI : InjOnQuadrant P)
    (e : Chart) (a b : ℚ[X]) (hab : ¬ (a.natDegree = 0 ∧ b.natDegree = 0))
    (h : ∀ᶠ t : ℕ in Filter.atTop, ∃ x y : ℕ,
      e.toPt ![a.eval (t : ℚ), b.eval (t : ℚ)] = pt ℚ x y) :
    2 ≤ (MvPolynomial.aeval ![a, b] (e P)).natDegree := by
  set A : ℚ[X] := MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 0)) with hA
  set B : ℚ[X] := MvPolynomial.aeval ![a, b] (e (MvPolynomial.X 1)) with hB
  have hcomp : ∀ Q : Poly2, MvPolynomial.aeval ![A, B] Q = MvPolynomial.aeval ![a, b] (e Q) :=
    aeval_chart_pair e a b
  rw [← hcomp P]
  refine two_le_natDegree_aeval P hN hI A B ?_ ?_
  · rintro ⟨hA0, hB0⟩
    apply hab
    have ha : a = MvPolynomial.aeval ![A, B] (e.symm (MvPolynomial.X 0)) := by
      rw [hcomp]; simp
    have hb : b = MvPolynomial.aeval ![A, B] (e.symm (MvPolynomial.X 1)) := by
      rw [hcomp]; simp
    rw [eq_C_of_natDegree_eq_zero hA0, eq_C_of_natDegree_eq_zero hB0, aeval_C_pair] at ha hb
    constructor
    · rw [ha, natDegree_C]
    · rw [hb, natDegree_C]
  · filter_upwards [h] with t ht
    obtain ⟨x, y, hxy⟩ := ht
    refine ⟨x, y, ?_, ?_⟩
    · rw [hA, eval_aeval_pair]
      simpa [pt, Chart.toPt] using congrFun hxy 0
    · rw [hB, eval_aeval_pair]
      simpa [pt, Chart.toPt] using congrFun hxy 1

/-! ### Rows -/

/-- The restriction of `F` to the row `v = v0`, as a polynomial in `w`. -/
def rowPoly (F : Poly2) (v0 : ℚ) : ℚ[X] := MvPolynomial.aeval ![(C v0 : ℚ[X]), X] F

theorem eval_rowPoly (F : Poly2) (v0 w : ℚ) :
    (rowPoly F v0).eval w = MvPolynomial.eval ![v0, w] F := by
  simp [rowPoly, eval_aeval_pair]

/-- The degree of a row polynomial is bounded by the exponents of the second variable. -/
theorem natDegree_rowPoly_le (F : Poly2) (v0 : ℚ) (n : ℕ) (h : ∀ m ∈ F.support, m 1 ≤ n) :
    (rowPoly F v0).natDegree ≤ n := by
  rw [rowPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← C_pow, algebraMap_eq]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow_le _).trans (h m hm)))

/-- A rational polynomial of degree at least two with positive leading coefficient eventually
dominates a positive multiple of the square. -/
theorem exists_sq_le_eval (f : ℚ[X]) (h2 : 2 ≤ f.natDegree) (hl : 0 < f.leadingCoeff) :
    ∃ c M : ℚ, 0 < c ∧ 1 ≤ M ∧ ∀ x : ℚ, M ≤ x → c * x ^ 2 ≤ f.eval x := by
  set n := f.natDegree with hn
  set g : ℚ[X] := f - C (f.leadingCoeff / 2) * X ^ n with hg
  have hcoeff : g.coeff n = f.leadingCoeff / 2 := by
    rw [hg, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, hn, coeff_natDegree]
    ring
  have hle : g.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le le_rfl (natDegree_C_mul_X_pow_le _ _))
  have hne : g.coeff n ≠ 0 := by rw [hcoeff]; positivity
  have hdeg : g.natDegree = n := le_antisymm hle (le_natDegree_of_ne_zero hne)
  have hlead : 0 ≤ g.leadingCoeff := by
    rw [leadingCoeff, hdeg, hcoeff]; positivity
  have hpos : 0 < g.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  have ht := g.tendsto_atTop_of_leadingCoeff_nonneg hpos hlead
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  refine ⟨f.leadingCoeff / 2, max M 1, by positivity, le_max_right _ _, fun x hx => ?_⟩
  have h1 : (1 : ℚ) ≤ x := (le_max_right _ _).trans hx
  have h3 := hM x ((le_max_left _ _).trans hx)
  rw [hg, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h3
  have h4 : x ^ 2 ≤ x ^ n := pow_le_pow_right₀ h1 h2
  have h5 : f.leadingCoeff / 2 * x ^ 2 ≤ f.leadingCoeff / 2 * x ^ n :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

variable {P : Poly2}

/-- A row of a half-state through a lattice point far enough along the row: the row polynomial
has degree at least two and positive leading coefficient. -/
theorem HalfState.row_core (hN : NatValued P) (hI : InjOnQuadrant P) (S : HalfState P)
    (v0 w0 : ℚ) (hv0 : 0 ≤ v0) (hw1 : S.w1 ≤ (w0 : ℝ)) (h1 : 1 ≤ w0)
    (hκ : (v0 : ℝ) ≤ S.κ₀ * (w0 : ℝ)) (hadm : ∀ k, ∃ n : ℤ, S.e.toPt ![v0, w0] k = n) :
    2 ≤ (rowPoly (S.e P) v0).natDegree ∧ 0 < (rowPoly (S.e P) v0).leadingCoeff := by
  obtain ⟨D, hD, hper⟩ := S.e.exists_lattice_period
  have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  -- lattice points along the row
  have hpts : ∀ j : ℕ, ∃ x y : ℕ, S.e.toPt ![v0, w0 + D * j] = pt ℚ x y := by
    intro j
    have hint := hper ![v0, w0] hadm 0 j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, mul_zero, add_zero,
      Int.cast_natCast] at hint
    have hwj : w0 ≤ w0 + D * j := by
      have : (0 : ℚ) ≤ (D : ℚ) * j := by positivity
      linarith
    have hwjR : (w0 : ℝ) ≤ ((w0 + D * j : ℚ) : ℝ) := by exact_mod_cast hwj
    have h1R : (1 : ℝ) ≤ ((w0 + D * j : ℚ) : ℝ) := by
      have : (1 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast h1
      linarith
    have hpow : ((w0 + D * j : ℚ) : ℝ) ≤ ((w0 + D * j : ℚ) : ℝ) ^ S.q :=
      le_self_pow₀ h1R (by have := S.one_le_q; omega)
    have hmaps := S.maps (v0 : ℝ) ((w0 + D * j : ℚ) : ℝ) (hw1.trans hwjR)
      (by exact_mod_cast hv0)
      (hκ.trans (mul_le_mul_of_nonneg_left (hwjR.trans hpow) S.κ₀_pos.le))
    have hnn : ∀ k, 0 ≤ S.e.toPt ![v0, w0 + D * j] k := by
      intro k
      have h2 := S.e.cast_toPt ![v0, w0 + D * j] k
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      have h3 : (0 : ℝ) ≤ ((S.e.toPt ![v0, w0 + D * j] k : ℚ) : ℝ) := by
        rw [h2]
        fin_cases k
        · exact hmaps.1
        · exact hmaps.2
      exact_mod_cast h3
    obtain ⟨n0, hn0⟩ := hint 0
    obtain ⟨n1, hn1⟩ := hint 1
    have h00 := hnn 0
    have h01 := hnn 1
    rw [hn0] at h00
    rw [hn1] at h01
    have h00' : 0 ≤ n0 := by exact_mod_cast h00
    have h01' : 0 ≤ n1 := by exact_mod_cast h01
    refine ⟨n0.toNat, n1.toNat, ?_⟩
    funext k
    fin_cases k
    · show S.e.toPt ![v0, w0 + D * j] 0 = ((n0.toNat : ℕ) : ℚ)
      rw [hn0]
      have : ((n0.toNat : ℕ) : ℤ) = n0 := Int.toNat_of_nonneg h00'
      exact_mod_cast this.symm
    · show S.e.toPt ![v0, w0 + D * j] 1 = ((n1.toNat : ℕ) : ℚ)
      rw [hn1]
      have : ((n1.toNat : ℕ) : ℤ) = n1 := Int.toNat_of_nonneg h01'
      exact_mod_cast this.symm
  -- values of the row polynomial at these points
  have hval : ∀ j : ℕ, 0 ≤ (rowPoly (S.e P) v0).eval (w0 + D * j) := by
    intro j
    obtain ⟨x, y, hxy⟩ := hpts j
    obtain ⟨n, hn⟩ := hN x y
    rw [eval_rowPoly, Chart.eval_apply, hxy, hn]
    positivity
  -- the degree
  set L : ℚ[X] := C (D : ℚ) * X + C w0 with hL
  have hLdeg : L.natDegree = 1 := natDegree_linear (by positivity)
  have hcurve : ∀ᶠ t : ℕ in Filter.atTop, ∃ x y : ℕ,
      S.e.toPt ![(C v0 : ℚ[X]).eval (t : ℚ), L.eval (t : ℚ)] = pt ℚ x y := by
    refine Filter.Eventually.of_forall fun t => ?_
    obtain ⟨x, y, hxy⟩ := hpts t
    refine ⟨x, y, ?_⟩
    rw [← hxy, hL]
    simp [add_comm]
  have hdeg := two_le_natDegree_aeval_chart hN hI S.e (C v0) L
    (fun h => by rw [hLdeg] at h; exact absurd h.2 one_ne_zero) hcurve
  have hcomp := aeval_comp_pair (S.e P) (C v0) X L
  simp only [C_comp, X_comp] at hcomp
  rw [hcomp, natDegree_comp, hLdeg, mul_one] at hdeg
  refine ⟨hdeg, ?_⟩
  -- the leading coefficient
  by_contra hlc
  have hlc' : (rowPoly (S.e P) v0).leadingCoeff ≤ 0 := not_lt.1 hlc
  have hpos : 0 < (rowPoly (S.e P) v0).degree :=
    natDegree_pos_iff_degree_pos.1 (by unfold rowPoly; omega)
  have ht := (rowPoly (S.e P) v0).tendsto_atBot_of_leadingCoeff_nonpos hpos hlc'
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_atBot 0)
  have hge : M ≤ w0 + D * (⌈M⌉₊ : ℕ) := by
    have h3 : M ≤ (⌈M⌉₊ : ℚ) := Nat.le_ceil M
    have h4 : (0 : ℚ) ≤ (⌈M⌉₊ : ℚ) := Nat.cast_nonneg _
    nlinarith
  exact absurd (hM _ hge) (not_lt.2 (hval ⌈M⌉₊))

/-- Each row of a half-state has a power-saving count. -/
theorem HalfState.powerSaving_row (hN : NatValued P) (hI : InjOnQuadrant P) (S : HalfState P)
    (v0 : ℚ) (hv0 : 0 ≤ v0) :
    PowerSaving P {z | S.e.coord z 0 = v0 ∧ S.w1 ≤ ((S.e.coord z 1 : ℚ) : ℝ)} := by
  obtain ⟨D, hD, hden⟩ := S.e.exists_den_coord
  set Row : Set (ℕ × ℕ) := {z | S.e.coord z 0 = v0 ∧ S.w1 ≤ ((S.e.coord z 1 : ℚ) : ℝ)}
    with hRow
  have hcoord : ∀ z ∈ Row, S.e.coord z = ![v0, S.e.coord z 1] := by
    intro z hz
    funext k
    fin_cases k
    · exact hz.1
    · rfl
  -- the integer coordinate along the row
  have hfz : ∀ z : ℕ × ℕ, ((⌊(D : ℚ) * S.e.coord z 1⌋ : ℤ) : ℚ) = (D : ℚ) * S.e.coord z 1 := by
    intro z
    obtain ⟨n, hn⟩ := hden z 1
    rw [hn, Int.floor_intCast]
  have hfzR : ∀ z : ℕ × ℕ,
      ((⌊(D : ℚ) * S.e.coord z 1⌋ : ℤ) : ℝ) = (D : ℝ) * ((S.e.coord z 1 : ℚ) : ℝ) := by
    intro z
    have := hfz z
    exact_mod_cast this
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hinj : Set.InjOn (fun z : ℕ × ℕ => ⌊(D : ℚ) * S.e.coord z 1⌋) Row := by
    intro z hz z' hz' hzz
    have h1 : (D : ℚ) * S.e.coord z 1 = (D : ℚ) * S.e.coord z' 1 := by
      rw [← hfz z, ← hfz z']
      exact congrArg (fun n : ℤ => (n : ℚ)) hzz
    have h2 : S.e.coord z 1 = S.e.coord z' 1 := mul_left_cancel₀ hDq h1
    apply S.e.coord_injective
    rw [hcoord z hz, hcoord z' hz', h2]
  -- a quadratic bound for the second coordinate
  have hbound : ∃ K : ℝ, ∀ (N : ℕ) (z : ℕ × ℕ), z ∈ Row →
      MvPolynomial.eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) →
      ((S.e.coord z 1 : ℚ) : ℝ) ^ 2 ≤ K * ((N : ℝ) + 1) := by
    by_cases hex : ∃ z ∈ Row, max 1 ((v0 : ℝ) / S.κ₀) ≤ ((S.e.coord z 1 : ℚ) : ℝ)
    · obtain ⟨z0, hz0, hz0B⟩ := hex
      have h1 : (1 : ℚ) ≤ S.e.coord z0 1 := by
        have : (1 : ℝ) ≤ ((S.e.coord z0 1 : ℚ) : ℝ) := (le_max_left _ _).trans hz0B
        exact_mod_cast this
      have hκ : (v0 : ℝ) ≤ S.κ₀ * ((S.e.coord z0 1 : ℚ) : ℝ) := by
        have := (div_le_iff₀ S.κ₀_pos).1 ((le_max_right _ _).trans hz0B)
        linarith
      have hadm : ∀ k, ∃ n : ℤ, S.e.toPt ![v0, S.e.coord z0 1] k = n := by
        intro k
        rw [← hcoord z0 hz0, S.e.toPt_coord]
        fin_cases k
        · exact ⟨(z0.1 : ℤ), by simp [pt]⟩
        · exact ⟨(z0.2 : ℤ), by simp [pt]⟩
      obtain ⟨hdeg, hlc⟩ := S.row_core hN hI v0 (S.e.coord z0 1) hv0 hz0.2 h1 hκ hadm
      obtain ⟨c, M, hc, hM1, hcM⟩ := exists_sq_le_eval _ hdeg hlc
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      refine ⟨S.w1 ^ 2 + (M : ℝ) ^ 2 + 1 / (c : ℝ), fun N z hz hzN => ?_⟩
      have hx := one_le_natCast_add_one N
      set w : ℚ := S.e.coord z 1 with hw
      have hK1 : (0 : ℝ) ≤ S.w1 ^ 2 := sq_nonneg _
      have hK2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
      have hK3 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
      rcases le_or_gt M w with hMw | hMw
      · have h3 := hcM w hMw
        rw [eval_rowPoly, ← hcoord z hz, Chart.eval_coord] at h3
        have h4 : c * w ^ 2 ≤ (N : ℚ) := h3.trans hzN
        have h5 : (c : ℝ) * (w : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h4
        have h6 : (w : ℝ) ^ 2 ≤ 1 / (c : ℝ) * ((N : ℝ) + 1) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hcR]
          linarith
        nlinarith
      · have hMwR : (w : ℝ) < (M : ℝ) := by exact_mod_cast hMw
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have hw1 : S.w1 ≤ (w : ℝ) := hz.2
        have h6 : (w : ℝ) ^ 2 ≤ S.w1 ^ 2 + (M : ℝ) ^ 2 := by
          rcases le_or_gt 0 (w : ℝ) with h0 | h0
          · nlinarith
          · nlinarith
        nlinarith
    · push Not at hex
      refine ⟨S.w1 ^ 2 + (max 1 ((v0 : ℝ) / S.κ₀)) ^ 2, fun N z hz _ => ?_⟩
      have hx := one_le_natCast_add_one N
      set B : ℝ := max 1 ((v0 : ℝ) / S.κ₀) with hB
      have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
      have hwB := hex z hz
      have hw1 : S.w1 ≤ ((S.e.coord z 1 : ℚ) : ℝ) := hz.2
      have hK1 : (0 : ℝ) ≤ S.w1 ^ 2 := sq_nonneg _
      have hK2 : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _
      have h6 : ((S.e.coord z 1 : ℚ) : ℝ) ^ 2 ≤ S.w1 ^ 2 + B ^ 2 := by
        rcases le_or_gt 0 ((S.e.coord z 1 : ℚ) : ℝ) with h0 | h0
        · nlinarith
        · nlinarith
      nlinarith
  obtain ⟨K, hK⟩ := hbound
  refine PowerSaving.of_int_sq_bound _ hinj ((D : ℝ) ^ 2 * K) fun N z hz hzN => ?_
  have h1 := hK N z hz hzN
  rw [hfzR z, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The rows of a half-state with bounded first coordinate have a power-saving count. -/
theorem HalfState.powerSaving_rows (hN : NatValued P) (hI : InjOnQuadrant P) (S : HalfState P)
    (V0 : ℝ) :
    PowerSaving P {z | 0 ≤ S.e.coord z 0 ∧ ((S.e.coord z 0 : ℚ) : ℝ) ≤ V0 ∧
      S.w1 ≤ ((S.e.coord z 1 : ℚ) : ℝ)} := by
  obtain ⟨D, hD, hden⟩ := S.e.exists_den_coord
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine (PowerSaving.biUnion (Finset.range (⌈(D : ℝ) * V0⌉₊ + 1))
    (fun n : ℕ => {z | S.e.coord z 0 = (n : ℚ) / D ∧ S.w1 ≤ ((S.e.coord z 1 : ℚ) : ℝ)})
    fun n _ => S.powerSaving_row hN hI ((n : ℚ) / D) (by positivity)).mono ?_
  rintro z ⟨hz0, hzV, hzw⟩
  obtain ⟨m, hm⟩ := hden z 0
  have hm0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ (m : ℚ) := by rw [← hm]; positivity
    exact_mod_cast this
  have hmn : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
  refine ⟨m.toNat, ?_, ?_, hzw⟩
  · have h1 : ((m.toNat : ℕ) : ℝ) = (D : ℝ) * ((S.e.coord z 0 : ℚ) : ℝ) := by
      have : ((m.toNat : ℕ) : ℚ) = (D : ℚ) * S.e.coord z 0 := by rw [hmn, hm]
      exact_mod_cast this
    have h2 : ((m.toNat : ℕ) : ℝ) ≤ (D : ℝ) * V0 := by
      rw [h1]; exact mul_le_mul_of_nonneg_left hzV hDr.le
    have h3 : m.toNat ≤ ⌈(D : ℝ) * V0⌉₊ := by
      have := h2.trans (Nat.le_ceil _)
      exact_mod_cast this
    omega
  · rw [hmn, ← hm]
    field_simp

/-- In a half-state the polynomial contains a monomial of degree at least two in the second
variable. -/
theorem HalfState.exists_support_two_le (hN : NatValued P) (hI : InjOnQuadrant P)
    (S : HalfState P) : ∃ m ∈ (S.e P).support, 2 ≤ m 1 := by
  obtain ⟨D, hD, hper⟩ := S.e.exists_lattice_period
  have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  set a : Fin 2 → ℚ := S.e.coord (0, 0) with ha
  have hadm0 : ∀ k, ∃ n : ℤ, S.e.toPt a k = n := by
    intro k
    rw [ha, S.e.toPt_coord]
    exact ⟨0, by fin_cases k <;> simp [pt]⟩
  -- a row with nonnegative first coordinate
  set i : ℕ := ⌈|a 0|⌉₊ with hi
  set v0 : ℚ := a 0 + D * ((i : ℤ) : ℚ) with hv0def
  have hv0 : 0 ≤ v0 := by
    have h1 : |a 0| ≤ (i : ℚ) := Nat.le_ceil _
    have h2 : -|a 0| ≤ a 0 := neg_abs_le _
    have h3 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg _
    rw [hv0def]
    push_cast
    nlinarith
  -- a point far along this row
  set j : ℕ := ⌈|((a 1 : ℚ) : ℝ)| + max 1 (max S.w1 ((v0 : ℝ) / S.κ₀))⌉₊ with hj
  set w0 : ℚ := a 1 + D * ((j : ℤ) : ℚ) with hw0def
  have hw0R : |((a 1 : ℚ) : ℝ)| + max 1 (max S.w1 ((v0 : ℝ) / S.κ₀)) ≤ (j : ℝ) :=
    Nat.le_ceil _
  have hw0 : max 1 (max S.w1 ((v0 : ℝ) / S.κ₀)) ≤ (w0 : ℝ) := by
    have h2 : -|((a 1 : ℚ) : ℝ)| ≤ ((a 1 : ℚ) : ℝ) := neg_abs_le _
    have h3 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    rw [hw0def]
    push_cast
    nlinarith
  have h1 : (1 : ℚ) ≤ w0 := by
    have : (1 : ℝ) ≤ (w0 : ℝ) := (le_max_left _ _).trans hw0
    exact_mod_cast this
  have hw1 : S.w1 ≤ (w0 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hw0
  have hκ : (v0 : ℝ) ≤ S.κ₀ * (w0 : ℝ) := by
    have := (div_le_iff₀ S.κ₀_pos).1
      (((le_max_right _ _).trans (le_max_right _ _)).trans hw0)
    linarith
  have hadm : ∀ k, ∃ n : ℤ, S.e.toPt ![v0, w0] k = n := hper a hadm0 i j
  obtain ⟨hdeg, -⟩ := S.row_core hN hI v0 w0 hv0 hw1 h1 hκ hadm
  by_contra hno
  push Not at hno
  have := natDegree_rowPoly_le (S.e P) v0 1 fun m hm => by
    have := hno m hm
    omega
  omega

end FueterPolya

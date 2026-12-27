import FueterPolya.Odd.Statements
import FueterPolya.Odd.ChartOps
import FueterPolya.Odd.Face.Basic
import FueterPolya.Odd.Face.Roots

/-!
# Unimodular linear charts: sectors, degrees and nonnegativity of the top face

A sector of a linear chart is the set of lattice points whose chart coordinates `(v, w)` satisfy
`w ≥ 1` and `|v - α w| ≤ ρ w`.  This file relates narrow cones of directions of the quadrant to
sectors, shows that linear charts preserve the total degree, and shows that the top face
polynomial is nonnegative along rays of lattice points.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- The lattice points whose chart coordinates `(v, w)` satisfy `w ≥ 1` and
`|v - α w| ≤ ρ w`. -/
def sector (e : Chart) (α ρ : ℝ) : Set (ℕ × ℕ) :=
  {z | 1 ≤ ((e.coord z 1 : ℚ) : ℝ) ∧
    |((e.coord z 0 : ℚ) : ℝ) - α * ((e.coord z 1 : ℚ) : ℝ)| ≤ ρ * ((e.coord z 1 : ℚ) : ℝ)}

/-- The lattice points whose direction `y / (x + y)` is within `δ` of `τ`. -/
def cone (τ δ : ℝ) : Set (ℕ × ℕ) :=
  {z | |(z.2 : ℝ) - τ * ((z.1 : ℝ) + z.2)| ≤ δ * ((z.1 : ℝ) + z.2)}

/-! ### Total degree -/

theorem totalDegree_aeval_le_of_linear (f : Fin 2 → Poly2) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (F : Poly2) : (aeval f F).totalDegree ≤ F.totalDegree := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (f i ^ m i).totalDegree ≤ m i := fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h2
  exact h2

theorem Chart.totalDegree_le_of_linear (e : Chart) (he : ∀ i, (e (X i)).totalDegree ≤ 1)
    (F : Poly2) : (e F).totalDegree ≤ F.totalDegree := by
  have h : (e : Poly2 →ₐ[ℚ] Poly2) = aeval (fun i => e (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have h' : e F = aeval (fun i => e (X i)) F := congrArg (fun φ : Poly2 →ₐ[ℚ] Poly2 => φ F) h
  rw [h']
  exact totalDegree_aeval_le_of_linear _ he F

theorem totalDegree_linear_form_le (r s : ℚ) :
    (C r * X 0 + C s * X 1 : Poly2).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

section Linear

variable (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1)

theorem Chart.linear_totalDegree (F : Poly2) :
    (Chart.linear a b c d h F).totalDegree = F.totalDegree := by
  apply le_antisymm
  · apply Chart.totalDegree_le_of_linear
    intro i
    fin_cases i
    · simpa using totalDegree_linear_form_le a b
    · simpa using totalDegree_linear_form_le c d
  · have h1 := Chart.totalDegree_le_of_linear (Chart.linear a b c d h).symm (by
      intro i
      fin_cases i
      · have := totalDegree_linear_form_le (((a : ℚ) * d - b * c) * d)
          (-(((a : ℚ) * d - b * c) * b))
        simpa [sub_eq_add_neg] using this
      · have := totalDegree_linear_form_le (-(((a : ℚ) * d - b * c) * c))
          ((((a : ℚ) * d - b * c) * a))
        simpa [sub_eq_add_neg, add_comm] using this) (Chart.linear a b c d h F)
    simpa using h1

theorem Chart.linear_wdeg (F : Poly2) :
    wdeg 1 1 (Chart.linear a b c d h F) = F.totalDegree := by
  rw [wdeg_one_one, Chart.linear_totalDegree]

/-- The original coordinates of a lattice point in terms of its chart coordinates. -/
theorem Chart.linear_coord_real (z : ℕ × ℕ) :
    (z.1 : ℝ) = a * (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ)
        + b * (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) ∧
    (z.2 : ℝ) = c * (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ)
        + d * (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) := by
  have h0 := Chart.toPt_coord (Chart.linear a b c d h) z
  rw [Chart.linear_toPt] at h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 1
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  constructor
  · have := congrArg (fun r : ℚ => (r : ℝ)) h1
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at this
    exact this.symm
  · have := congrArg (fun r : ℚ => (r : ℝ)) h2
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at this
    exact this.symm

/-- The second chart coordinate of a lattice point is an integer. -/
theorem Chart.linear_coord_int (z : ℕ × ℕ) (i : Fin 2) :
    ∃ n : ℤ, (((Chart.linear a b c d h).coord z i : ℚ) : ℝ) = n := by
  obtain ⟨n, hn⟩ := Chart.linear_invPt_int a b c d h ![(z.1 : ℤ), (z.2 : ℤ)] i
  refine ⟨n, ?_⟩
  have hpt : pt ℚ z.1 z.2 = fun k => ((![(z.1 : ℤ), (z.2 : ℤ)] k : ℤ) : ℚ) := by
    funext k
    fin_cases k <;> simp [pt]
  rw [Chart.coord, hpt, hn]
  simp

theorem Chart.linear_evalR_X0 (v w : ℝ) :
    evalR (Chart.linear a b c d h (X 0)) v w = a * v + b * w := by
  simp [evalR]

theorem Chart.linear_evalR_X1 (v w : ℝ) :
    evalR (Chart.linear a b c d h (X 1)) v w = c * v + d * w := by
  simp [evalR]

/-- A narrow cone of directions around the direction of the ray `v = α w` of a linear chart is
contained, apart from the origin, in a sector of the chart. -/
theorem cone_subset_sector (α : ℝ) (hs : 0 < ((a : ℝ) + c) * α + b + d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℕ × ℕ,
      z ∈ cone (((c : ℝ) * α + d) / (((a : ℝ) + c) * α + b + d)) δ →
      z = (0, 0) ∨ z ∈ sector (Chart.linear a b c d h) α ρ := by
  set s : ℝ := ((a : ℝ) + c) * α + b + d with hsdef
  set A : ℝ := |(a : ℝ) + c| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  refine ⟨min (1 / (2 * s * (A + 1))) (ρ / (2 * s ^ 2)), by positivity, ?_⟩
  intro z hz
  obtain ⟨hx, hy⟩ := Chart.linear_coord_real a b c d h z
  obtain ⟨n, hn⟩ := Chart.linear_coord_int a b c d h z 1
  set δ : ℝ := min (1 / (2 * s * (A + 1))) (ρ / (2 * s ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  set v : ℝ := (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) with hv
  set w : ℝ := (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) with hw
  set u : ℝ := v - α * w with hu
  set t : ℝ := s * δ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t * (A + 1) ≤ 1 / 2 := by
    have : δ ≤ 1 / (2 * s * (A + 1)) := min_le_left _ _
    calc t * (A + 1) ≤ s * (1 / (2 * s * (A + 1))) * (A + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs.le) (by positivity)
      _ = 1 / 2 := by field_simp
  have ht2 : t * s ≤ ρ / 2 := by
    have : δ ≤ ρ / (2 * s ^ 2) := min_le_right _ _
    calc t * s ≤ s * (ρ / (2 * s ^ 2)) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs.le) hs.le
      _ = ρ / 2 := by field_simp
  have hdet : |((b : ℝ) * c - a * d)| = 1 := by
    rcases h with h | h
    · have : ((b : ℝ) * c - a * d) = -1 := by
        have := congrArg (fun r : ℤ => (r : ℝ)) h
        push_cast at this
        linarith
      rw [this]; simp
    · have : ((b : ℝ) * c - a * d) = 1 := by
        have := congrArg (fun r : ℤ => (r : ℝ)) h
        push_cast at this
        linarith
      rw [this]; simp
  have hσ0 : (0 : ℝ) ≤ (z.1 : ℝ) + z.2 := by positivity
  have hkey : s * ((z.2 : ℝ) - ((c : ℝ) * α + d) / s * ((z.1 : ℝ) + z.2))
      = ((b : ℝ) * c - a * d) * u := by
    have : s * ((z.2 : ℝ) - ((c : ℝ) * α + d) / s * ((z.1 : ℝ) + z.2))
        = s * (z.2 : ℝ) - ((c : ℝ) * α + d) * ((z.1 : ℝ) + z.2) := by
      field_simp
    rw [this, hx, hy, hu, hsdef]
    ring
  have hu1 : |u| ≤ t * ((z.1 : ℝ) + z.2) := by
    have h1 : |u| = s * |(z.2 : ℝ) - ((c : ℝ) * α + d) / s * ((z.1 : ℝ) + z.2)| := by
      rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, hkey, abs_mul, hdet, one_mul]
    rw [h1, ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz hs.le
  have hσ : (z.1 : ℝ) + z.2 = ((a : ℝ) + c) * u + s * w := by
    rw [hx, hy, hu, hsdef]; ring
  have hσ' : (z.1 : ℝ) + z.2 ≤ A * |u| + s * w := by
    rw [hσ]
    have : ((a : ℝ) + c) * u ≤ A * |u| := by
      rw [hA, ← abs_mul]; exact le_abs_self _
    linarith
  have hu2 : |u| ≤ t * A * |u| + t * s * w := by
    calc |u| ≤ t * ((z.1 : ℝ) + z.2) := hu1
      _ ≤ t * (A * |u| + s * w) := mul_le_mul_of_nonneg_left hσ' ht0.le
      _ = t * A * |u| + t * s * w := by ring
  have hu3 : t * A * |u| ≤ 1 / 2 * |u| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith
  have hu4 : |u| / 2 ≤ t * s * w := by linarith
  have hts : 0 < t * s := by positivity
  have hw0 : 0 ≤ w := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg hts hneg
    have := abs_nonneg u
    linarith
  have hu5 : |u| ≤ ρ * w := by
    have : t * s * w ≤ ρ / 2 * w := mul_le_mul_of_nonneg_right ht2 hw0
    linarith
  rcases hw0.lt_or_eq with hpos | hzero
  · right
    refine ⟨?_, hu5⟩
    change (1 : ℝ) ≤ w
    rw [hn] at hpos ⊢
    exact_mod_cast hpos
  · left
    have hu0 : u = 0 := by
      have : |u| ≤ 0 := by rw [← hzero] at hu5; simpa using hu5
      exact abs_nonpos_iff.1 this
    have hv0 : v = 0 := by
      have : v = u + α * w := by rw [hu]; ring
      rw [this, hu0, ← hzero]; ring
    have hx0 : (z.1 : ℝ) = 0 := by rw [hx, hv0, ← hzero]; ring
    have hy0 : (z.2 : ℝ) = 0 := by rw [hy, hv0, ← hzero]; ring
    exact Prod.ext (by exact_mod_cast hx0) (by exact_mod_cast hy0)

end Linear

/-! ### Nonnegativity of the top face polynomial -/

variable {P : Poly2}

/-- If the chart points `n (s, t)` are lattice points of the quadrant, the top face polynomial is
nonnegative at `s / t`. -/
theorem facePoly_nonneg_of_ray (hN : NatValued P) (e : Chart) (hW : 1 ≤ wdeg 1 1 (e P))
    (s t : ℕ) (ht : 0 < t)
    (hray : ∀ n : ℕ, ∃ x y : ℕ, e.toPt ![(n : ℚ) * s, (n : ℚ) * t] = pt ℚ x y) :
    0 ≤ evalR₁ (facePoly 1 1 (e P)) ((s : ℝ) / t) := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, hK, hsc⟩ := scaling 1 1 (e P) |(s : ℝ) / t|
  set r : ℝ := evalR₁ (facePoly 1 1 (e P)) ((s : ℝ) / t) with hr
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (-r))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hK (by linarith)) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_cast.2 (by exact_mod_cast hn0)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set Y : ℝ := (n : ℝ) * t with hY
  have hY1 : 1 ≤ Y := by nlinarith
  have hYn : (n : ℝ) ≤ Y := by nlinarith
  have hval : 0 ≤ evalR (e P) ((n : ℝ) * s) ((n : ℝ) * t) := by
    obtain ⟨x, y, hxy⟩ := hray n
    obtain ⟨m, hm⟩ := hN x y
    have := cast_eval_pair (e P) ((n : ℚ) * s) ((n : ℚ) * t)
    rw [Chart.eval_apply, hxy, hm] at this
    push_cast at this
    rw [← this]
    positivity
  have hb := hsc ((s : ℝ) / t) Y le_rfl hY1
  have e1 : (s : ℝ) / t * Y ^ 1 = (n : ℝ) * s := by
    rw [hY, pow_one]; field_simp
  rw [e1, pow_one] at hb
  obtain ⟨W', hW'⟩ : ∃ W', wdeg 1 1 (e P) = W' + 1 := ⟨wdeg 1 1 (e P) - 1, by omega⟩
  rw [hW'] at hb
  simp only [Nat.add_sub_cancel] at hb
  have hb' := (abs_le.1 hb).2
  have hYW : 0 < Y ^ W' := by positivity
  have h1 : 0 ≤ Y ^ W' * (Y * r + K) := by
    have : Y ^ (W' + 1) * r = Y ^ W' * (Y * r) := by ring
    nlinarith
  have h2 : 0 ≤ Y * r + K := nonneg_of_mul_nonneg_right h1 hYW
  have h3 : K / (-r) < Y := lt_of_lt_of_le hn hYn
  rw [div_lt_iff₀ (by linarith)] at h3
  linarith

end FueterPolya

import FueterPolya.Odd.Top.Linear

/-!
# Local power savings near a direction

For a unimodular linear chart, a sector around a ray has a power-saving count in each of three
situations: the top face polynomial is positive at the ray; the ray is `v = 0` and the face
polynomial vanishes there (through the tree statement applied to the two half-states on either
side of the ray); the ray has irrational slope and the face polynomial vanishes there (through
the gap-face statement).
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {P : Poly2}

theorem Chart.cast_eval_coord (e : Chart) (z : ℕ × ℕ) (P : Poly2) :
    ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ)
      = evalR (e P) ((e.coord z 0 : ℚ) : ℝ) ((e.coord z 1 : ℚ) : ℝ) := by
  rw [← Chart.eval_coord e z P, cast_eval]

theorem facePoly_natDegree_le (F : Poly2) : (facePoly 1 1 F).natDegree ≤ wdeg 1 1 F := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  by_contra hne
  obtain ⟨m, -, hm0, hm⟩ := exists_of_facePoly_coeff_ne_zero hne
  omega

theorem rootMultiplicity_le_natDegree {R : Polynomial ℚ} (hR : R ≠ 0) (x : ℚ) :
    R.rootMultiplicity x ≤ R.natDegree := by
  have h1 := Polynomial.pow_rootMultiplicity_dvd R x
  have h2 := Polynomial.natDegree_le_of_dvd h1 hR
  rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h2

theorem evalR₁_zero (R : Polynomial ℚ) : evalR₁ R 0 = ((R.coeff 0 : ℚ) : ℝ) := by
  rw [evalR₁, ← Polynomial.coeff_zero_eq_aeval_zero']
  simp

theorem isRoot_zero_iff (R : Polynomial ℚ) : R.IsRoot 0 ↔ evalR₁ R 0 = 0 := by
  rw [evalR₁_zero, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- Two charts in which the polynomial has the same degree and the same values along the ray
`v = 0` have the same value of the top face polynomial at `0`. -/
theorem facePoly_eval_zero_congr (e e' : Chart) (hW : wdeg 1 1 (e P) = wdeg 1 1 (e' P))
    (hW1 : 1 ≤ wdeg 1 1 (e P)) (hval : ∀ Y : ℝ, evalR (e P) 0 Y = evalR (e' P) 0 Y) :
    evalR₁ (facePoly 1 1 (e P)) 0 = evalR₁ (facePoly 1 1 (e' P)) 0 := by
  obtain ⟨K, hK, hsc⟩ := scaling 1 1 (e P) 0
  obtain ⟨K', hK', hsc'⟩ := scaling 1 1 (e' P) 0
  by_contra hne
  have hpos : 0 < |evalR₁ (facePoly 1 1 (e P)) 0 - evalR₁ (facePoly 1 1 (e' P)) 0| :=
    abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (K + K') /
      |evalR₁ (facePoly 1 1 (e P)) 0 - evalR₁ (facePoly 1 1 (e' P)) 0| + 1 := ⟨_, rfl⟩
  have hY : 1 ≤ Y := by
    have : 0 ≤ (K + K') /
      |evalR₁ (facePoly 1 1 (e P)) 0 - evalR₁ (facePoly 1 1 (e' P)) 0| := by positivity
    linarith
  have h1 := hsc 0 Y (by simp) hY
  have h2 := hsc' 0 Y (by simp) hY
  rw [zero_mul, pow_one] at h1 h2
  rw [← hW, ← hval Y] at h2
  obtain ⟨W', hW'⟩ : ∃ W', wdeg 1 1 (e P) = W' + 1 := ⟨wdeg 1 1 (e P) - 1, by omega⟩
  rw [hW'] at h1 h2
  simp only [Nat.add_sub_cancel] at h1 h2
  generalize evalR₁ (facePoly 1 1 (e P)) 0 = r at *
  generalize evalR₁ (facePoly 1 1 (e' P)) 0 = r' at *
  generalize evalR (e P) 0 Y = E at *
  have hYW : 0 < Y ^ W' := by positivity
  have h3 : |Y ^ (W' + 1) * r - Y ^ (W' + 1) * r'| ≤ (K + K') * Y ^ W' := by
    have := abs_sub_le (Y ^ (W' + 1) * r) E (Y ^ (W' + 1) * r')
    rw [abs_sub_comm (Y ^ (W' + 1) * r) E] at this
    linarith
  have h4 : Y ^ (W' + 1) * r - Y ^ (W' + 1) * r' = Y ^ W' * (Y * (r - r')) := by ring
  rw [h4, abs_mul, abs_of_pos hYW, mul_comm (K + K')] at h3
  have h5 : |Y * (r - r')| ≤ K + K' := le_of_mul_le_mul_left h3 hYW
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Y)] at h5
  have h6 : Y * |r - r'| = K + K' + |r - r'| := by
    rw [hYdef]; field_simp
  linarith

section Linear

variable (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1)

/-- Positive case: where the top face polynomial is positive the polynomial grows like the
`W`-th power of the height, and the count is `O(N ^ (2 / 3))`. -/
theorem powerSaving_sector_of_pos (hW : 3 ≤ wdeg 1 1 (Chart.linear a b c d h P)) (α : ℝ)
    (hpos : 0 < evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) α) :
    ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (sector (Chart.linear a b c d h) α ρ) := by
  have hcont : Continuous fun z : ℝ => evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) z := by
    have : (fun z : ℝ => evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) z)
        = fun z => ((facePoly 1 1 (Chart.linear a b c d h P)).map (algebraMap ℚ ℝ)).eval z := by
      funext z; exact evalR₁_eq_eval_map _ z
    rw [this]; exact Polynomial.continuous _
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ,
      c0 = evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) α / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c0 := by rw [hc0def]; positivity
  obtain ⟨ε, hε, hεb⟩ := Metric.continuous_iff.1 hcont α c0 hc0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  refine ⟨ρ, hρ, ?_⟩
  have hlow : ∀ z : ℝ, |z - α| ≤ ρ →
      c0 ≤ evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) z := by
    intro z hz
    have h1 := hεb z (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.1 h1).1
    linarith
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = |α| + ρ := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  obtain ⟨K, hK, hsc⟩ := scaling 1 1 (Chart.linear a b c d h P) Z
  have hp1 : 0 ≤ 2 / c0 := by positivity
  have hp2 : 0 ≤ (2 * K / c0) ^ 3 := by positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 / c0 + (2 * K / c0) ^ 3 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (|(a : ℝ)| + |(c : ℝ)|) * Z + |(b : ℝ)| + |(d : ℝ)| :=
    ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  have key : ∀ z ∈ sector (Chart.linear a b c d h) α ρ, ∀ N : ℕ,
      eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) →
      ∃ w : ℝ, 0 ≤ w ∧ w ^ 3 ≤ A * ((N : ℝ) + 1) ∧ (z.1 : ℝ) ≤ L * w ∧ (z.2 : ℝ) ≤ L * w := by
    intro z hz N hzN
    obtain ⟨hw1, hvw⟩ := hz
    obtain ⟨hx, hy⟩ := Chart.linear_coord_real a b c d h z
    have hval := Chart.cast_eval_coord (Chart.linear a b c d h) z P
    generalize (((Chart.linear a b c d h).coord z 0 : ℚ) : ℝ) = v at *
    generalize (((Chart.linear a b c d h).coord z 1 : ℚ) : ℝ) = w at *
    have hw0 : 0 < w := by linarith
    have hzz : |v / w - α| ≤ ρ := by
      have : v / w - α = (v - α * w) / w := by field_simp
      rw [this, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]; exact hvw
    have hzZ : |v / w| ≤ Z := by
      have : v / w = (v / w - α) + α := by ring
      rw [this, hZdef]
      exact (abs_add_le _ _).trans (by linarith)
    have hvZ : |v| ≤ Z * w := by
      have : |v| = |v / w| * w := by
        rw [abs_div, abs_of_pos hw0, div_mul_cancel₀ _ hw0.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hzZ hw0.le
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine ⟨w, hw0.le, ?_, ?_, ?_⟩
    · have hb := hsc (v / w) w hzZ hw1
      rw [pow_one, div_mul_cancel₀ _ hw0.ne'] at hb
      have hvalN : evalR (Chart.linear a b c d h P) v w ≤ N := by
        rw [← hval]; exact_mod_cast hzN
      obtain ⟨W', hW'⟩ : ∃ W', wdeg 1 1 (Chart.linear a b c d h P) = W' + 3 :=
        ⟨wdeg 1 1 (Chart.linear a b c d h P) - 3, by omega⟩
      rw [hW'] at hb
      have hsimp : W' + 3 - 1 = W' + 2 := by omega
      rw [hsimp] at hb
      have hb1 := (abs_le.1 hb).1
      have hRz := hlow _ hzz
      have h1 : w ^ (W' + 3) * c0 ≤ N + K * w ^ (W' + 2) := by
        have : w ^ (W' + 3) * c0
            ≤ w ^ (W' + 3) * evalR₁ (facePoly 1 1 (Chart.linear a b c d h P)) (v / w) :=
          mul_le_mul_of_nonneg_left hRz (by positivity)
        linarith
      have hAexp : A * ((N : ℝ) + 1)
          = 2 / c0 * N + 2 / c0 + (2 * K / c0) ^ 3 * N + (2 * K / c0) ^ 3 := by
        rw [hAdef]; ring
      have hp2N : 0 ≤ (2 * K / c0) ^ 3 * (N : ℝ) := mul_nonneg hp2 hN0
      by_cases hcase : 2 * K / c0 ≤ w
      · have hK' : K ≤ c0 * w / 2 := by
          rw [div_le_iff₀ hc0] at hcase; linarith
        have h2 : K * w ^ (W' + 2) ≤ c0 * w / 2 * w ^ (W' + 2) :=
          mul_le_mul_of_nonneg_right hK' (by positivity)
        have h3 : w ^ (W' + 3) = w * w ^ (W' + 2) := by ring
        have h4 : c0 * w ^ (W' + 3) ≤ 2 * N := by
          have : c0 * w / 2 * w ^ (W' + 2) = c0 * w ^ (W' + 3) / 2 := by rw [h3]; ring
          linarith
        have h5 : w ^ 3 ≤ w ^ (W' + 3) := pow_le_pow_right₀ hw1 (by omega)
        have h6 : w ^ 3 ≤ 2 / c0 * N := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
          have := mul_le_mul_of_nonneg_left h5 hc0.le
          linarith
        linarith
      · have hw' : w ≤ 2 * K / c0 := le_of_not_ge hcase
        have : w ^ 3 ≤ (2 * K / c0) ^ 3 := pow_le_pow_left₀ hw0.le hw' 3
        have hp1N : 0 ≤ 2 / c0 * (N : ℝ) := mul_nonneg hp1 hN0
        linarith
    · have h1 : (a : ℝ) * v ≤ |(a : ℝ)| * (Z * w) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvZ (abs_nonneg _))
      have h2 : (b : ℝ) * w ≤ |(b : ℝ)| * w :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le
      have h3 : 0 ≤ |(c : ℝ)| * (Z * w) := by positivity
      have h4 : 0 ≤ |(d : ℝ)| * w := by positivity
      rw [hx, hLdef]
      nlinarith
    · have h1 : (c : ℝ) * v ≤ |(c : ℝ)| * (Z * w) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvZ (abs_nonneg _))
      have h2 : (d : ℝ) * w ≤ |(d : ℝ)| * w :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hw0.le
      have h3 : 0 ≤ |(a : ℝ)| * (Z * w) := by positivity
      have h4 : 0 ≤ |(b : ℝ)| * w := by positivity
      rw [hy, hLdef]
      nlinarith
  refine ⟨(L * A ^ ((1 : ℝ) / 3) + 1) ^ 2, 1 / 3, by norm_num, ?_⟩
  intro N T hT
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := one_le_natCast_add_one N
  have hAN : 0 ≤ A * ((N : ℝ) + 1) := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (A * ((N : ℝ) + 1)) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact Real.rpow_nonneg hAN _
  have hB3 : B ^ 3 = A * ((N : ℝ) + 1) := by
    rw [hBdef, ← Real.rpow_natCast, ← Real.rpow_mul hAN]; norm_num
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hBeq : B = A ^ ((1 : ℝ) / 3) * X := by
    rw [hBdef, hXdef]; exact Real.mul_rpow hA.le (by linarith)
  have hsub : T ⊆ Finset.range (⌊L * B⌋₊ + 1) ×ˢ Finset.range (⌊L * B⌋₊ + 1) := by
    intro z hz
    obtain ⟨hzR, hzN⟩ := hT z hz
    obtain ⟨w, hw0, hw3, hx, hy⟩ := key z hzR N hzN
    have hwB : w ≤ B := by
      by_contra hlt
      rw [not_le] at hlt
      have := pow_lt_pow_left₀ hlt hB0 (by norm_num : 3 ≠ 0)
      linarith
    have hLw : L * w ≤ L * B := mul_le_mul_of_nonneg_left hwB hL
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Nat.le_floor (hx.trans hLw), Nat.le_floor (hy.trans hLw)⟩
  have hcard : (T.card : ℝ) ≤ ((⌊L * B⌋₊ : ℝ) + 1) ^ 2 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range] at h1
    have h2 : (T.card : ℝ) ≤ ((⌊L * B⌋₊ + 1) * (⌊L * B⌋₊ + 1) : ℕ) := by exact_mod_cast h1
    push_cast at h2
    rw [sq]; exact h2
  have hm : (⌊L * B⌋₊ : ℝ) ≤ L * B := Nat.floor_le (by positivity)
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Real.one_le_rpow hN1 (by norm_num)
  have hX2 : X ^ 2 = ((N : ℝ) + 1) ^ (1 - (1 : ℝ) / 3) := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h1 : (⌊L * B⌋₊ : ℝ) + 1 ≤ (L * A ^ ((1 : ℝ) / 3) + 1) * X := by
    rw [hBeq] at hm ⊢
    linarith
  calc (T.card : ℝ) ≤ ((⌊L * B⌋₊ : ℝ) + 1) ^ 2 := hcard
    _ ≤ ((L * A ^ ((1 : ℝ) / 3) + 1) * X) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (L * A ^ ((1 : ℝ) / 3) + 1) ^ 2 * ((N : ℝ) + 1) ^ (1 - (1 : ℝ) / 3) := by
        rw [mul_pow, hX2]

end Linear

end FueterPolya

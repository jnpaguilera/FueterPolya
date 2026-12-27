import FueterPolya.DegreeFive.Irrational.Reduce.Stages

/-!
# The affine case at an irrational zero direction

When both the cubic and the quadratic remainders of a representation have been removed, the table
is, on each level `F = k` of the shifted quadratic form, an affine function of the lattice point.
Its coefficient in the direction of the height is a quadratic polynomial in `k` with positive
leading coefficient.  Orbits show that this quadratic is positive on every level represented by a
high point of a narrow cone; since the levels lie in a lattice, positivity is uniform, and the
table dominates the height times one plus the square of the form.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

namespace Reduce

/-- The polynomial in the slope which multiplies the height on the level `k`. -/
def lev (l b g₁ : ℚ[X]) (k : ℚ) : ℚ[X] := C (k ^ 2) * l + C k * b + g₁

theorem natDegree_lev_le {l b g₁ : ℚ[X]} (hl : l.natDegree ≤ 1) (hb : b.natDegree ≤ 1)
    (hg₁ : g₁.natDegree ≤ 1) (k : ℚ) : (lev l b g₁ k).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hl)
      ((natDegree_C_mul_le _ _).trans hb)) hg₁

theorem aeval_lev (l b g₁ : ℚ[X]) (k : ℚ) (s : ℝ) :
    aeval s (lev l b g₁ k) = aeval s l * (k : ℝ) ^ 2 + aeval s b * k + aeval s g₁ := by
  simp only [lev, map_add, map_mul, aeval_C, eq_ratCast]
  push_cast
  ring

theorem coeff_lev (l b g₁ : ℚ[X]) (k : ℚ) :
    ((lev l b g₁ k).coeff 1 : ℝ)
      = (l.coeff 1 : ℝ) * (k : ℝ) ^ 2 + (b.coeff 1 : ℝ) * k + (g₁.coeff 1 : ℝ) := by
  simp only [lev, coeff_add, coeff_C_mul]
  push_cast
  ring

/-- On a level of the form the table is affine in the lattice point. -/
theorem affine_rep {qa qb qc : ℤ} {l m b : ℚ[X]} {τ d : ℚ} {g₁ g₀ : ℚ[X]}
    (hl : l.natDegree ≤ 1) (hb : b.natDegree ≤ 1) (hg₁ : g₁.natDegree ≤ 1)
    (hg₀ : g₀.natDegree ≤ 0) (hR : Rep a qa qb qc l m b τ d 0 0 g₁ g₀) (α : ℝ) (z : ℤ × ℤ)
    (hz : 0 < z.1) (k : ℚ) (hk : Fq qa qb qc (m.coeff 1) (m.coeff 0) z = k) :
    pv a z = (z.1 : ℝ) * aeval α (lev l b g₁ k)
      + ((lev l b g₁ k).coeff 1 : ℝ) * ((z.2 : ℝ) - α * z.1)
      + ((τ : ℝ) * (k : ℝ) ^ 2 + (d : ℝ) * k + (g₀.coeff 0 : ℝ)) := by
  have hy := height_ne hz
  rw [hR z hz, hk]
  have h0 : aeval ((z.2 : ℝ) / z.1) g₀ = (g₀.coeff 0 : ℝ) := by
    rw [aeval_eq_sum g₀ 0 hg₀]; simp
  have h1 := affine_lin (lev l b g₁ k) (natDegree_lev_le hl hb hg₁ k) α ((z.2 : ℝ) / z.1)
  have h2 := aeval_lev l b g₁ k ((z.2 : ℝ) / z.1)
  have h3 : (z.1 : ℝ) * ((z.2 : ℝ) / z.1 - α) = (z.2 : ℝ) - α * z.1 := by field_simp
  have hz0 : aeval ((z.2 : ℝ) / z.1) (0 : ℚ[X]) = 0 := map_zero _
  rw [hz0, h0, ← h3, fpart]
  linear_combination (z.1 : ℝ) * h1 - (z.1 : ℝ) * h2

/-- Along an orbit on the level `k`, the height coefficient is positive. -/
theorem level_pos {α : ℝ} (h : Adm a α δ₀ false) (hirr : Irrational α) {qa qb qc : ℤ}
    {l m b : ℚ[X]} {τ d : ℚ} {g₁ g₀ : ℚ[X]}
    (hl : l.natDegree ≤ 1) (hb : b.natDegree ≤ 1) (hg₁ : g₁.natDegree ≤ 1)
    (hg₀ : g₀.natDegree ≤ 0) (hR : Rep a qa qb qc l m b τ d 0 0 g₁ g₀)
    (ws : ℕ → ℤ × ℤ) (B : ℝ) (hmono : StrictMono fun j => (ws j).1)
    (hB : ∀ j, |((ws j).2 : ℝ) - α * (ws j).1| ≤ B) (k : ℚ)
    (hF : ∀ j, Fq qa qb qc (m.coeff 1) (m.coeff 0) (ws j) = k) :
    0 < aeval α (lev l b g₁ k) := by
  have hrep := fun j (hj : 0 < (ws j).1) => affine_rep hl hb hg₁ hg₀ hR α (ws j) hj k (hF j)
  have hnn : 0 ≤ aeval α (lev l b g₁ k) := by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨i, hY, hpos, hcone⟩ := (orbit_eventually_cone ws hmono hB h.pos
      ((|((lev l b g₁ k).coeff 1 : ℝ)| * B
        + |(τ : ℝ) * (k : ℝ) ^ 2 + (d : ℝ) * k + (g₀.coeff 0 : ℝ)|)
          / (-aeval α (lev l b g₁ k)) + 1)).exists
    have h0 := h.nonneg _ (mem_cone hpos hcone)
    rw [hrep i hpos] at h0
    have h1 : ((lev l b g₁ k).coeff 1 : ℝ) * (((ws i).2 : ℝ) - α * (ws i).1)
        ≤ |((lev l b g₁ k).coeff 1 : ℝ)| * B := by
      calc ((lev l b g₁ k).coeff 1 : ℝ) * (((ws i).2 : ℝ) - α * (ws i).1)
          ≤ |((lev l b g₁ k).coeff 1 : ℝ) * (((ws i).2 : ℝ) - α * (ws i).1)| := le_abs_self _
        _ = |((lev l b g₁ k).coeff 1 : ℝ)| * |((ws i).2 : ℝ) - α * (ws i).1| := abs_mul _ _
        _ ≤ |((lev l b g₁ k).coeff 1 : ℝ)| * B :=
            mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
    have h2 : (|((lev l b g₁ k).coeff 1 : ℝ)| * B
        + |(τ : ℝ) * (k : ℝ) ^ 2 + (d : ℝ) * k + (g₀.coeff 0 : ℝ)|)
          / (-aeval α (lev l b g₁ k)) ≤ ((ws i).1 : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by linarith)] at h2
    linarith [le_abs_self ((τ : ℝ) * (k : ℝ) ^ 2 + (d : ℝ) * k + (g₀.coeff 0 : ℝ))]
  rcases hnn.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hP : lev l b g₁ k = 0 :=
      eq_zero_of_irrational_root _ (natDegree_lev_le hl hb hg₁ k) hirr heq.symm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (orbit_eventually_cone ws hmono hB h.pos 0)
    obtain ⟨-, hp0, hc0⟩ := hN N le_rfl
    obtain ⟨-, hp1, hc1⟩ := hN (N + 1) (Nat.le_succ N)
    have e : pv a (ws N) = pv a (ws (N + 1)) := by
      rw [hrep N hp0, hrep (N + 1) hp1, hP]
      simp
    have e' := h.inj (mem_cone hp0 hc0) (mem_cone hp1 hc1) e
    have hlt := hmono (Nat.lt_succ_self N)
    simp only [e'] at hlt
    exact lt_irrefl _ hlt

/-- The affine case: the table dominates the height times one plus the square of the form. -/
theorem affine_case {α : ℝ} (h : Adm a α δ₀ false) (qa qb qc : ℤ) (hqa : 0 < qa)
    (hroot : (qa : ℝ) * α ^ 2 + qb * α + qc = 0) (hirr : Irrational α)
    {l m b : ℚ[X]} {τ d : ℚ} {g₁ g₀ : ℚ[X]}
    (hl : l.natDegree ≤ 1) (hb : b.natDegree ≤ 1) (hg₁ : g₁.natDegree ≤ 1)
    (hg₀ : g₀.natDegree ≤ 0) (hR : Rep a qa qb qc l m b τ d 0 0 g₁ g₀)
    (hlpos : 0 < aeval α l) :
    ∃ (c K δ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ z ∈ cone α δ false,
      c * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2) - K ≤ pv a z := by
  obtain ⟨Y₀, δo, hδo, horb⟩ :=
    exists_orbit_start qa qb qc hqa α hroot hirr (m.coeff 1) (m.coeff 0)
  -- the levels represented by points from which an orbit starts
  set S : Set ℝ := {t | ∃ z : ℤ × ℤ, Y₀ ≤ z.1 ∧ |(z.2 : ℝ) - α * z.1| ≤ δo * z.1 ∧
    t = ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ)} with hSdef
  have hS : ∀ t ∈ S, ∃ n : ℤ,
      t = (n : ℝ) / (((m.coeff 1).den * (m.coeff 0).den : ℕ) : ℝ) := by
    rintro t ⟨z, -, -, rfl⟩
    exact Fq_lattice qa qb qc _ _ z
  have hpos : ∀ t ∈ S, 0 < aeval α l * t ^ 2 + aeval α b * t + aeval α g₁ := by
    rintro t ⟨z, hzY, hzc, rfl⟩
    obtain ⟨ws, B, -, hmono, hB, hF⟩ := horb z hzY hzc
    rw [← aeval_lev]
    exact level_pos h hirr hl hb hg₁ hg₀ hR ws B hmono hB _ hF
  obtain ⟨η, hη, hηS⟩ := quad_pos_on_lattice (aeval α l) (aeval α b) (aeval α g₁) hlpos
    ((m.coeff 1).den * (m.coeff 0).den) (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) S hS hpos
  set C₁ : ℝ := |(l.coeff 1 : ℝ)| + |(b.coeff 1 : ℝ)| + |(g₁.coeff 1 : ℝ)| with hC₁
  set C₀ : ℝ := |(τ : ℝ)| + |(d : ℝ)| + |(g₀.coeff 0 : ℝ)| with hC₀
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set ε : ℝ := η / (4 * (C₁ + 1)) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεC : C₁ * ε ≤ η / 4 := by
    have : ε * (C₁ + 1) = η / 4 := by rw [hε]; field_simp
    linarith
  have high : ∀ z ∈ cone α (min δo ε) false, max (max Y₀ 1) (4 * C₀ / η) ≤ z.1 →
      η / 2 * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2) ≤ pv a z := by
    intro z hz hY
    have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    have hy0 : (0 : ℝ) ≤ z.1 := by linarith
    have hkS : ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) ∈ S :=
      ⟨z, (le_max_left _ _).trans ((le_max_left _ _).trans hY),
        (cone_mono (min_le_left _ _) hz).2.1, rfl⟩
    have e := hηS _ hkS
    rw [affine_rep hl hb hg₁ hg₀ hR α z hz.1 _ rfl, aeval_lev]
    set k : ℝ := ((Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℚ) : ℝ) with hk
    have hk0 : 0 ≤ 1 + k ^ 2 := by positivity
    have e1 : |((lev l b g₁ (Fq qa qb qc (m.coeff 1) (m.coeff 0) z)).coeff 1 : ℝ)|
        ≤ C₁ * (1 + k ^ 2) := by
      rw [coeff_lev]; exact quad_abs_le _ _ _ _
    have e0 := quad_abs_le (τ : ℝ) (d : ℝ) (g₀.coeff 0 : ℝ) k
    have e2 : |(z.2 : ℝ) - α * z.1| ≤ ε * z.1 :=
      (cone_mono (min_le_right _ _) hz).2.1
    have e3 : |((lev l b g₁ (Fq qa qb qc (m.coeff 1) (m.coeff 0) z)).coeff 1 : ℝ)
        * ((z.2 : ℝ) - α * z.1)| ≤ η / 4 * z.1 * (1 + k ^ 2) := by
      rw [abs_mul]
      calc _ ≤ C₁ * (1 + k ^ 2) * (ε * z.1) :=
            mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ = C₁ * ε * (z.1 * (1 + k ^ 2)) := by ring
        _ ≤ η / 4 * (z.1 * (1 + k ^ 2)) := mul_le_mul_of_nonneg_right hεC (by positivity)
        _ = η / 4 * z.1 * (1 + k ^ 2) := by ring
    have e4 : C₀ ≤ η / 4 * (z.1 : ℝ) := by
      have := (le_max_right _ _).trans hY
      rw [div_le_iff₀ hη] at this
      linarith
    have e5 : C₀ * (1 + k ^ 2) ≤ η / 4 * z.1 * (1 + k ^ 2) :=
      mul_le_mul_of_nonneg_right e4 hk0
    have e6 : (z.1 : ℝ) * (η * (1 + k ^ 2))
        ≤ z.1 * (aeval α l * k ^ 2 + aeval α b * k + aeval α g₁) :=
      mul_le_mul_of_nonneg_left e hy0
    linarith [(abs_le.mp e3).1, (abs_le.mp e0).1]
  obtain ⟨K, hK⟩ := absorb α (min δo ε) (max (max Y₀ 1) (4 * C₀ / η)) (pv a)
    (fun z => η / 2 * z.1 * (1 + (Fq qa qb qc (m.coeff 1) (m.coeff 0) z : ℝ) ^ 2)) high
  exact ⟨_, K, _, by positivity, lt_min hδo hε0, hK⟩

end Reduce

end FueterPolya.DegreeFive

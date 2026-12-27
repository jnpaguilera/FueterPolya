import FueterPolya.Odd.ChartOps
import FueterPolya.Odd.Statements
import FueterPolya.Odd.Face.Roots
import FueterPolya.Auxiliary.AuxPoly

/-!
# The gap-face count for large second coordinate

Near a positive root of a face polynomial, the lattice points whose second chart coordinate is
at least `(N + 1) ^ (1 + δ)` and whose value is at most `N` lie on a fixed curve, up to finitely
many exceptions; the count on a fixed curve then gives a power saving.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- The fixed-curve count for `P`, as a proposition. -/
def FixedCurveStatement (P : Poly2) : Prop :=
  ∀ G : Poly2, G ≠ 0 → PowerSaving P {z : ℕ × ℕ | eval (pt ℚ z.1 z.2) G = 0}

theorem ne_zero_of_injOnQuadrant {P : Poly2} (hI : InjOnQuadrant P) : P ≠ 0 := by
  rintro rfl
  have := (hI 0 0 1 0 (by simp)).1
  exact absurd this (by norm_num)

/-- The gap-face count in the range of large second coordinate, assuming the fixed-curve
count. -/
theorem gapFace_large_of_fixedCurve (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hFC : FixedCurveStatement P)
    (e : Chart) (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (hqp : Nat.Coprime q p)
    (c : ℝ) (hc : 0 < c) (hroot : evalR₁ (facePoly q p (e P)) c = 0)
    (hW : p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P)) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∀ δ : ℝ, 0 < δ →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ z ∈ T, z ∈ gapRegion e q p c ρ ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) ∧
          ((N : ℝ) + 1) ^ (1 + δ) ≤ ((e.coord z 1 : ℚ) : ℝ)) →
        (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) := by
  classical
  have hP : P ≠ 0 := ne_zero_of_injOnQuadrant hI
  have hF : e P ≠ 0 := fun h => hP (by simpa using h)
  obtain ⟨-, -, -, i0, R0, B0, -, -, -, -, hfac, hmonic, hdeg, hcop, hBc, -⟩ :=
    facePoly_root_factor hqp hp hF hc hroot
  have hW' : q * (Polynomial.expand ℚ p (minpoly ℚ (c ^ p) ^
      ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c)).natDegree + p
      ≤ wdeg q p (e P) := by
    rw [hdeg]
    calc _ = p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p := by ring
      _ ≤ _ := hW
  obtain ⟨ρ0, hρ0, haux⟩ := exists_aux_poly (e P) q p hq hp hqp _ _ _ B0 i0 hfac rfl hmonic rfl
    hcop c hc hBc hW'
  refine ⟨ρ0, hρ0, fun ρ hρ hρle δ hδ => ?_⟩
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  obtain ⟨D, hD, hden⟩ := e.exists_den_coord
  obtain ⟨G, hG, u0, hGu⟩ := haux (1 / (1 + δ)) (by positivity)
    (by rw [div_lt_one h1δ]; linarith) D hD
  have hG' : e.symm G ≠ 0 := fun h => hG (by simpa using h)
  obtain ⟨C, κ, hC, hκ, hκ1, hb⟩ := (hFC _ hG').normalize
  refine ⟨C + max u0 0, κ, hκ, fun N T hT => ?_⟩
  have hx := one_le_natCast_add_one N
  have hpow1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - κ) := Real.one_le_rpow hx (by linarith)
  have e1 := hb κ le_rfl N (T.filter fun z => u0 ≤ ((e.coord z 1 : ℚ) : ℝ)) (fun z hz => by
    obtain ⟨hzT, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨⟨hu1, hwin⟩, hzN, hbig⟩ := hT z hzT
    refine ⟨?_, hzN⟩
    show eval (pt ℚ z.1 z.2) (e.symm G) = 0
    have hcoord : (![e.coord z 0, e.coord z 1] : Fin 2 → ℚ) = e.coord z := by
      funext i; fin_cases i <;> rfl
    have hval : eval ![e.coord z 0, e.coord z 1] (e P) = eval (pt ℚ z.1 z.2) P := by
      rw [hcoord, Chart.eval_coord]
    rw [Chart.eval_symm_apply, ← Chart.coord, ← hcoord]
    have hupos : (0 : ℝ) < ((e.coord z 1 : ℚ) : ℝ) := by linarith
    have hpw : (0 : ℝ) < ((e.coord z 1 : ℚ) : ℝ) ^ ((q : ℝ) / p) := Real.rpow_pos_of_pos hupos _
    refine hGu _ _ (hden z 0) (hden z 1) hzu ?_ ?_ ?_
    · have : ((e.coord z 0 : ℚ) : ℝ) - c * ((e.coord z 1 : ℚ) : ℝ) ^ ((q : ℝ) / p)
          = (((e.coord z 0 : ℚ) : ℝ) / ((e.coord z 1 : ℚ) : ℝ) ^ ((q : ℝ) / p) - c)
            * ((e.coord z 1 : ℚ) : ℝ) ^ ((q : ℝ) / p) := by
        field_simp
      rw [this, abs_mul, abs_of_pos hpw]
      exact mul_le_mul_of_nonneg_right (hwin.trans hρle) hpw.le
    · rw [hval]
      obtain ⟨m, hm⟩ := hN z.1 z.2
      rw [hm]
      exact Nat.cast_nonneg m
    · rw [hval]
      have h1 : ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hzN
      have h2 : ((N : ℝ) + 1) = (((N : ℝ) + 1) ^ (1 + δ)) ^ (1 / (1 + δ)) := by
        rw [← Real.rpow_mul (by linarith), mul_one_div_cancel h1δ.ne', Real.rpow_one]
      have h3 : (((N : ℝ) + 1) ^ (1 + δ)) ^ (1 / (1 + δ))
          ≤ ((e.coord z 1 : ℚ) : ℝ) ^ (1 / (1 + δ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hbig (by positivity)
      linarith)
  have e2 : ((T.filter fun z => ¬ u0 ≤ ((e.coord z 1 : ℚ) : ℝ)).card : ℝ) ≤ max u0 0 := by
    rcases Finset.eq_empty_or_nonempty (T.filter fun z => ¬ u0 ≤ ((e.coord z 1 : ℚ) : ℝ))
      with h | ⟨z, hz⟩
    · rw [h]; simp
    · obtain ⟨hzT, hzu⟩ := Finset.mem_filter.1 hz
      obtain ⟨-, -, hbig⟩ := hT z hzT
      have h1 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ (1 + δ) := by
        conv_lhs => rw [← Real.rpow_one ((N : ℝ) + 1)]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have h2 := card_le_of_eval_le hN hI N (T.filter fun z => ¬ u0 ≤ ((e.coord z 1 : ℚ) : ℝ))
        (fun w hw => (hT w (Finset.mem_filter.1 hw).1).2.1)
      have h3 : ((T.filter fun z => ¬ u0 ≤ ((e.coord z 1 : ℚ) : ℝ)).card : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast h2
      have h4 : ((N : ℝ) + 1) < u0 := by linarith [not_le.1 hzu]
      exact (h3.trans h4.le).trans (le_max_left _ _)
  have hcard : T.card = (T.filter fun z => u0 ≤ ((e.coord z 1 : ℚ) : ℝ)).card
      + (T.filter fun z => ¬ u0 ≤ ((e.coord z 1 : ℚ) : ℝ)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hcard, add_mul]
  push_cast
  have h5 : max u0 0 ≤ max u0 0 * ((N : ℝ) + 1) ^ (1 - κ) :=
    le_mul_of_one_le_right (le_max_right _ _) hpow1
  linarith

end FueterPolya

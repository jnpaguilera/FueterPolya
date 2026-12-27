import FueterPolya.Odd.Top.Zero

/-!
# Assembly of the odd-degree count

Every direction of the quadrant has a narrow cone with a power-saving count: at a direction where
the top face polynomial is positive by growth, at a rational zero direction by the tree
statement, at an irrational zero direction by the gap-face statement.  Compactness of the set of
directions then gives a power-saving count on the whole quadrant, which is incompatible with
surjectivity.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {P : Poly2}

/-- A power saving on a sector of a linear chart gives one on a cone of directions. -/
theorem powerSaving_cone_of_sector (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (α : ℝ) (hs : 0 < ((a : ℝ) + c) * α + b + d)
    (hex : ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (sector (Chart.linear a b c d h) α ρ)) :
    ∃ δ : ℝ, 0 < δ ∧
      PowerSaving P (cone (((c : ℝ) * α + d) / (((a : ℝ) + c) * α + b + d)) δ) := by
  obtain ⟨ρ, hρ, hps⟩ := hex
  obtain ⟨δ, hδ, hsub⟩ := cone_subset_sector a b c d h α hs hρ
  refine ⟨δ, hδ,
    ((PowerSaving.of_finite (Set.finite_singleton ((0, 0) : ℕ × ℕ))).union hps).mono ?_⟩
  intro z hz
  rcases hsub z hz with h0 | h0
  · exact Or.inl h0
  · exact Or.inr h0

/-- Rational directions. -/
theorem powerSaving_cone_rational (hN : NatValued P) (hodd : Odd P.totalDegree)
    (h3 : 3 ≤ P.totalDegree) (hT : TreeStatement P) (a b c d : ℤ)
    (h : a * d - b * c = 1 ∨ a * d - b * c = -1) (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d) :
    ∃ δ : ℝ, 0 < δ ∧ PowerSaving P (cone ((d : ℝ) / ((b : ℝ) + d)) δ) := by
  have hbq : ((b.toNat : ℕ) : ℚ) = (b : ℚ) := by
    exact_mod_cast congrArg (fun r : ℤ => (r : ℚ)) (Int.toNat_of_nonneg hb)
  have hdq : ((d.toNat : ℕ) : ℚ) = (d : ℚ) := by
    exact_mod_cast congrArg (fun r : ℤ => (r : ℚ)) (Int.toNat_of_nonneg hd)
  have hray : ∀ n : ℕ, ∃ x y : ℕ,
      (Chart.linear a b c d h).toPt ![(n : ℚ) * ((0 : ℕ) : ℚ), (n : ℚ) * ((1 : ℕ) : ℚ)]
        = pt ℚ x y := by
    intro n
    refine ⟨n * b.toNat, n * d.toNat, ?_⟩
    rw [Chart.linear_toPt]
    funext i
    fin_cases i
    · simp [pt, hbq, mul_comm]
    · simp [pt, hdq, mul_comm]
  have hnn := facePoly_nonneg_of_ray hN (Chart.linear a b c d h)
    (by rw [Chart.linear_wdeg]; omega) 0 1 one_pos hray
  simp only [Nat.cast_zero, zero_div] at hnn
  have hex : ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (sector (Chart.linear a b c d h) 0 ρ) := by
    rcases hnn.eq_or_lt with h0 | hpos
    · exact powerSaving_sector_of_root a b c d h hodd h3 hT hb hd
        ((isRoot_zero_iff _).2 h0.symm)
    · exact powerSaving_sector_of_pos a b c d h (by rw [Chart.linear_wdeg]; exact h3) 0 hpos
  have hbd' : (0 : ℝ) < (b : ℝ) + d := by exact_mod_cast hbd
  have := powerSaving_cone_of_sector a b c d h 0 (by linarith) hex
  have hτ : ((c : ℝ) * 0 + d) / (((a : ℝ) + c) * 0 + b + d) = (d : ℝ) / ((b : ℝ) + d) := by
    rw [mul_zero, mul_zero, zero_add, zero_add]
  rwa [hτ] at this

/-- Irrational directions. -/
theorem powerSaving_cone_irrational (hN : NatValued P) (hodd : Odd P.totalDegree)
    (h3 : 3 ≤ P.totalDegree) (hG : GapFaceStatement P) (τ : ℝ) (h0 : 0 < τ) (h1 : τ < 1)
    (hirr : ∀ q : ℚ, (q : ℝ) ≠ τ) :
    ∃ δ : ℝ, 0 < δ ∧ PowerSaving P (cone τ δ) := by
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = τ / (1 - τ) := ⟨_, rfl⟩
  have h1τ : 0 < 1 - τ := by linarith
  have hα : 0 < α := by rw [hαdef]; positivity
  have hτα : α / (α + 1) = τ := by
    rw [hαdef]; field_simp; ring
  have hirrα : ∀ q : ℚ, (q : ℝ) ≠ α := by
    intro q hq
    refine hirr (q / (q + 1)) ?_
    rw [← hτα, ← hq]
    push_cast
    rfl
  have hnn : 0 ≤ evalR₁ (facePoly 1 1 (swapL P)) α := by
    rw [evalR₁_eq_eval_map]
    exact facePoly_swapL_nonneg hN (by omega) α hα
  have hex : ∃ ρ : ℝ, 0 < ρ ∧
      PowerSaving P (sector (Chart.linear 0 1 1 0 (Or.inr (by norm_num))) α ρ) := by
    rcases hnn.eq_or_lt with hz | hpos
    · exact powerSaving_sector_of_irrational_root hN hodd h3 hG α hα hirrα hz.symm
    · exact powerSaving_sector_of_pos 0 1 1 0 _ (by rw [Chart.linear_wdeg]; exact h3) α hpos
  have := powerSaving_cone_of_sector 0 1 1 0 _ α (by push_cast; linarith) hex
  have hτ : (((1 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ))
      / ((((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) * α + ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) = τ := by
    rw [← hτα]; push_cast; ring_nf
  rwa [hτ] at this

/-- Every direction of the quadrant has a cone with a power-saving count. -/
theorem powerSaving_cone (hN : NatValued P) (hodd : Odd P.totalDegree)
    (h3 : 3 ≤ P.totalDegree) (hT : TreeStatement P) (hG : GapFaceStatement P) (τ : ℝ)
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ∃ δ : ℝ, 0 < δ ∧ PowerSaving P (cone τ δ) := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = τ
  · obtain ⟨q, rfl⟩ := hrat
    have hq0 : 0 ≤ q := by exact_mod_cast h0
    have hq1 : q ≤ 1 := by exact_mod_cast h1
    have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq0
    have hden : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
    have hle : q.num ≤ q.den := by
      have h2 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have h3 : q * (q.den : ℚ) ≤ 1 * q.den :=
        mul_le_mul_of_nonneg_right hq1 (by positivity)
      have h4 : (q.num : ℚ) ≤ ((q.den : ℤ) : ℚ) := by
        rw [h2]; simpa using h3
      exact_mod_cast h4
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using q.reduced
    obtain ⟨u, v, huv⟩ := hcop
    have hdet : (u + v) * q.num - ((q.den : ℤ) - q.num) * -v = 1 := by linarith
    have := powerSaving_cone_rational hN hodd h3 hT (u + v) ((q.den : ℤ) - q.num) (-v) q.num
      (Or.inl hdet) (by linarith) hnum (by linarith)
    have hτ : ((q.num : ℤ) : ℝ) / ((((q.den : ℤ) - q.num : ℤ) : ℝ) + (q.num : ℝ)) = (q : ℝ) := by
      push_cast
      rw [sub_add_cancel]
      exact (Rat.cast_def q).symm
    rwa [hτ] at this
  · have hirr : ∀ q : ℚ, (q : ℝ) ≠ τ := fun q hq => hrat ⟨q, hq⟩
    have h0' : 0 < τ := lt_of_le_of_ne h0 (fun h => hirr 0 (by simpa using h))
    have h1' : τ < 1 := lt_of_le_of_ne h1 (fun h => hirr 1 (by simpa using h.symm))
    exact powerSaving_cone_irrational hN hodd h3 hG τ h0' h1' hirr

/-- A polynomial of odd total degree at least three that is natural-valued and injective on the
quadrant lattice has a power-saving count on the whole quadrant, given the tree and gap-face
statements. -/
theorem powerSaving_univ_of_odd (P : Poly2) (hN : NatValued P) (_hI : InjOnQuadrant P)
    (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree) (hT : TreeStatement P)
    (hG : GapFaceStatement P) : PowerSaving P Set.univ := by
  have key : PowerSaving P
      {z : ℕ × ℕ | ∃ τ ∈ Set.Icc (0 : ℝ) 1, (z.2 : ℝ) = τ * ((z.1 : ℝ) + z.2)} := by
    refine isCompact_Icc.induction_on
      (p := fun S => PowerSaving P {z : ℕ × ℕ | ∃ τ ∈ S, (z.2 : ℝ) = τ * ((z.1 : ℝ) + z.2)})
      ?_ ?_ ?_ ?_
    · refine PowerSaving.empty.mono ?_
      rintro z ⟨τ, hτ, -⟩
      exact hτ.elim
    · intro s t hst ht
      refine ht.mono ?_
      rintro z ⟨τ, hτ, hz⟩
      exact ⟨τ, hst hτ, hz⟩
    · intro s t hs ht
      refine (hs.union ht).mono ?_
      rintro z ⟨τ, hτ | hτ, hz⟩
      · exact Or.inl ⟨τ, hτ, hz⟩
      · exact Or.inr ⟨τ, hτ, hz⟩
    · intro τ0 hτ0
      obtain ⟨δ, hδ, hps⟩ := powerSaving_cone hN hodd h3 hT hG τ0 hτ0.1 hτ0.2
      refine ⟨Metric.closedBall τ0 δ,
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds τ0 hδ), hps.mono ?_⟩
      rintro z ⟨τ, hτ, hz⟩
      rw [Metric.mem_closedBall, Real.dist_eq] at hτ
      have hσ : (0 : ℝ) ≤ (z.1 : ℝ) + z.2 := by positivity
      change |(z.2 : ℝ) - τ0 * ((z.1 : ℝ) + z.2)| ≤ δ * ((z.1 : ℝ) + z.2)
      have e : (z.2 : ℝ) - τ0 * ((z.1 : ℝ) + z.2) = (τ - τ0) * ((z.1 : ℝ) + z.2) := by
        rw [sub_mul, ← hz]
      rw [e, abs_mul, abs_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_right hτ hσ
  refine key.mono ?_
  intro z _
  have hx : (0 : ℝ) ≤ z.1 := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ z.2 := Nat.cast_nonneg _
  by_cases hσ : (z.1 : ℝ) + z.2 = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : (z.2 : ℝ) = 0 := by linarith
    rw [this, zero_mul]
  · have hpos : (0 : ℝ) < (z.1 : ℝ) + z.2 := lt_of_le_of_ne (by linarith) (Ne.symm hσ)
    refine ⟨(z.2 : ℝ) / ((z.1 : ℝ) + z.2), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · rw [div_mul_cancel₀ _ hσ]

/-- A polynomial of odd total degree at least three that is natural-valued and injective on the
quadrant lattice is not surjective onto the natural numbers, given the tree and gap-face
statements. -/
theorem not_surjOn_of_odd (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree) (hT : TreeStatement P)
    (hG : GapFaceStatement P) : ¬ SurjOnQuadrant P :=
  not_surjOn_of_powerSaving hN hI (powerSaving_univ_of_odd P hN hI hodd h3 hT hG)

end FueterPolya

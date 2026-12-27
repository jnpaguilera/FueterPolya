import FueterPolya.DegreeFive.Irrational.Reduce.Basic
import FueterPolya.DegreeFive.Irrational.Reduce.Stages
import FueterPolya.DegreeFive.Irrational.Reduce.Affine

/-!
# The case analysis at an irrational zero direction

Given the quadratic factor of the top form at an irrational slope `α`, the reductions of
`Reduce/Stages.lean` are chained.  At each stage the leading remaining coefficient is nonnegative
at `α` (`orbit_sign`).  If it is positive, either a box count gives a power saving directly
(quartic and cubic stages) or the table dominates `y * (1 + F ^ 2)` for a shifted quadratic form
`F` (quadratic stage).  If all three vanish, the affine case of `Reduce/Affine.lean` gives the
same domination.  The result is `irrational_cases`.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial Finset

variable {a : Coeffs} {δ₀ : ℝ}

namespace Reduce

/-- Degree of the cofactor of the quadratic. -/
theorem natDegree_quot_le (qa qb qc : ℤ) (hqa : 0 < qa) {g r : ℚ[X]}
    (hg : g = quad qa qb qc * r) (k : ℕ) (hk : g.natDegree ≤ k + 2) : r.natDegree ≤ k := by
  by_cases hr : r = 0
  · simp [hr]
  · have hq : quad qa qb qc ≠ 0 := by
      intro h0
      have := natDegree_quad qa qb qc hqa
      rw [h0, natDegree_zero] at this
      exact absurd this (by norm_num)
    rw [hg, natDegree_mul hq hr, natDegree_quad qa qb qc hqa] at hk
    omega

end Reduce

open Reduce

/-- At an irrational zero direction either some cone has a power saving, or on some cone the table
dominates the height times one plus the square of a shifted quadratic form vanishing in that
direction. -/
theorem irrational_cases {α : ℝ} (h : Adm a α δ₀ false) (hirr : Irrational α) (hα : 0 < α)
    (D : QuadData a α) :
    (∃ δ > 0, PowerSaving (pv a) (cone α δ false)) ∨
    ∃ (m₁ m₀ : ℚ) (c K δ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ z ∈ cone α δ false,
      c * z.1 * (1 + (Fq D.qa D.qb D.qc m₁ m₀ z : ℝ) ^ 2) - K ≤ pv a z := by
  have h4 := form4_nonneg h hirr hα D
  rcases h4.lt_or_eq with h4pos | h40
  · left
    refine powerSaving_of_form_pos a α δ₀ false h.pos 4 (by norm_num) (by norm_num)
      (fun z hz => ?_) h4pos
    have hI : Finset.Ioc 4 5 = {5} := by decide
    have hy1 : (1 : ℝ) ≤ z.1 := one_le_height hz
    rw [hI, Finset.sum_singleton]
    exact mul_nonneg (pow_nonneg (by linarith) 5)
      (h.form5_nonneg _ (slope_le hz) (fun hf => by cases hf))
  · obtain ⟨r₂, hr₂⟩ :=
      quad_dvd_of_root D.qa D.qb D.qc D.qa_pos α D.root hirr (form a 4) h40.symm
    have hr₂d : r₂.natDegree ≤ 2 :=
      natDegree_quot_le D.qa D.qb D.qc D.qa_pos hr₂ 2 (natDegree_form_le a 4)
    have hl0 : D.l ≠ 0 := by
      intro h0
      have := D.l_pos
      rw [h0, map_zero] at this
      exact lt_irrefl _ this
    obtain ⟨m, τ, hm, hr⟩ :=
      quad_decomp D.qa D.qb D.qc D.qa_pos α D.root hirr D.l r₂ D.l_deg hl0 hr₂d
    have hm2 : (m ^ 2).natDegree ≤ 2 := by
      have := natDegree_pow_le (p := m) (n := 2)
      omega
    have hld := D.l_deg
    have R1 := rep_init D.qa D.qb D.qc D.l m τ hm D.form5 (by rw [hr₂, hr])
    have s3 := rep_sign3 h D.qa D.qb D.qc D.qa_pos D.root hirr hα R1
    rcases s3.lt_or_eq with s3pos | s30
    · left
      exact stage1_pos D.qa D.qb D.qc R1 D.l_pos s3pos
    · right
      obtain ⟨κ, hκ⟩ := quad_dvd_of_root D.qa D.qb D.qc D.qa_pos α D.root hirr _ s30.symm
      have hκd : κ.natDegree ≤ 1 := by
        refine natDegree_quot_le D.qa D.qb D.qc D.qa_pos hκ 1
          ((natDegree_sub_le _ _).trans (max_le (natDegree_form_le a 3) ?_))
        have := natDegree_mul_le (p := D.l) (q := m ^ 2)
        omega
      rw [hκ] at R1
      have R2 := rep_step3 hm R1
      have s2 := rep_sign2 h D.qa D.qb D.qc D.qa_pos D.root hirr hα R2
      rcases s2.lt_or_eq with s2pos | s20
      · exact ⟨m.coeff 1, m.coeff 0, stage2_pos D.qa D.qb D.qc R2 D.l_pos s2pos⟩
      · obtain ⟨e, he⟩ := quad_dvd_of_root D.qa D.qb D.qc D.qa_pos α D.root hirr _ s20.symm
        have hed : e.natDegree ≤ 0 := by
          refine natDegree_quot_le D.qa D.qb D.qc D.qa_pos he 0
            ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
              (max_le (natDegree_form_le a 2) ((natDegree_C_mul_le _ _).trans hm2))) ?_))
          have := natDegree_mul_le (p := m) (q := κ)
          omega
        have he' : e = C (e.coeff 0) := eq_C_of_natDegree_le_zero hed
        rw [he, he'] at R2
        have R3 := rep_step2 hm R2
        have hb : (C (-2 * τ) * m + κ).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hm) hκd)
        have hg₁ : (form a 1 - C (e.coeff 0) * m).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans
            (max_le (natDegree_form_le a 1) ((natDegree_C_mul_le _ _).trans hm))
        exact ⟨m.coeff 1, m.coeff 0, affine_case h D.qa D.qb D.qc D.qa_pos D.root hirr
          hld hb hg₁ (natDegree_form_le a 0) R3 D.l_pos⟩

end FueterPolya.DegreeFive

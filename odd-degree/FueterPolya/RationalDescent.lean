import FueterPolya.Basic

/-!
# Descent of the coefficient field from `ℝ` to `ℚ`

A real polynomial taking natural-number values on the quadrant lattice has rational
coefficients: it agrees with the rational interpolation polynomial on a square grid.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- Evaluation at a lattice point commutes with extension of scalars from `ℚ` to `ℝ`. -/
theorem eval_pt_map (Q : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    eval (pt ℝ x y) (map (algebraMap ℚ ℝ) Q) = ((eval (pt ℚ x y) Q : ℚ) : ℝ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, eval_X, hp, Rat.cast_mul]
    fin_cases i <;> simp [pt]

theorem natValued_map_iff (Q : MvPolynomial (Fin 2) ℚ) :
    NatValued (map (algebraMap ℚ ℝ) Q) ↔ NatValued Q := by
  refine forall₂_congr fun x y => exists_congr fun n => ?_
  rw [eval_pt_map]
  exact_mod_cast Iff.rfl

theorem injOnQuadrant_map_iff (Q : MvPolynomial (Fin 2) ℚ) :
    InjOnQuadrant (map (algebraMap ℚ ℝ) Q) ↔ InjOnQuadrant Q := by
  unfold InjOnQuadrant
  simp only [eval_pt_map, Rat.cast_inj]

theorem surjOnQuadrant_map_iff (Q : MvPolynomial (Fin 2) ℚ) :
    SurjOnQuadrant (map (algebraMap ℚ ℝ) Q) ↔ SurjOnQuadrant Q := by
  refine forall_congr' fun n => exists₂_congr fun x y => ?_
  rw [eval_pt_map]
  exact_mod_cast Iff.rfl

theorem pairing_map_iff (Q : MvPolynomial (Fin 2) ℚ) :
    Pairing (map (algebraMap ℚ ℝ) Q) ↔ Pairing Q := by
  rw [pairing_iff, pairing_iff, natValued_map_iff, injOnQuadrant_map_iff, surjOnQuadrant_map_iff]

theorem totalDegree_map_rat (Q : MvPolynomial (Fin 2) ℚ) :
    (map (algebraMap ℚ ℝ) Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]

theorem degreeOf_map_rat (Q : MvPolynomial (Fin 2) ℚ) (i : Fin 2) :
    (map (algebraMap ℚ ℝ) Q).degreeOf i = Q.degreeOf i := by
  simp only [degreeOf, degrees_map_of_injective _ (algebraMap ℚ ℝ).injective]

/-- The one-variable interpolation basis polynomial for the nodes `0, …, d`, in the variable
`e`. -/
def gridBasis (d i : ℕ) (e : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  ∏ k ∈ (Finset.range (d + 1)).erase i, C (((i : ℚ) - k)⁻¹) * (X e - C (k : ℚ))

theorem eval_gridBasis (d i : ℕ) (e : Fin 2) (g : Fin 2 → ℚ) (a : ℕ) (ha : a ≤ d)
    (hg : g e = a) : eval g (gridBasis d i e) = if a = i then 1 else 0 := by
  simp only [gridBasis, map_prod, map_mul, eval_C, map_sub, eval_X, hg]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun k hk => ?_
    have hne : ((a : ℚ) - k) ≠ 0 := by
      have : a ≠ k := fun h => (Finset.mem_erase.1 hk).1 h.symm
      exact sub_ne_zero.2 (by exact_mod_cast this)
    exact inv_mul_cancel₀ hne
  · refine Finset.prod_eq_zero (i := a) ?_ (by simp)
    exact Finset.mem_erase.2 ⟨h, Finset.mem_range.2 (by omega)⟩

theorem degreeOf_gridBasis_le (d i : ℕ) (e e' : Fin 2) (hi : i ≤ d) :
    (gridBasis d i e).degreeOf e' ≤ if e' = e then d else 0 := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  have hterm : ∀ k : ℕ, (C (((i : ℚ) - k)⁻¹) * (X e - C (k : ℚ))).degreeOf e'
      ≤ if e' = e then 1 else 0 := by
    intro k
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans ?_)
    rw [degreeOf_C, degreeOf_X]
    simp
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  have hcard : ((Finset.range (d + 1)).erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
    rfl
  split_ifs <;> simp [hcard]

/-- Interpolation on the grid `{0, …, d}²` with degree at most `d` in each variable. -/
theorem exists_grid_interpolant (d : ℕ) (v : ℕ → ℕ → ℚ) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, (∀ i, Q.degreeOf i ≤ d) ∧
      ∀ a b : ℕ, a ≤ d → b ≤ d → eval (pt ℚ a b) Q = v a b := by
  refine ⟨∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
    C (v i j) * (gridBasis d i 0 * gridBasis d j 1), fun e => ?_, fun a b ha hb => ?_⟩
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
    have h0 := degreeOf_gridBasis_le d i 0 e (by simpa [Nat.lt_succ_iff] using hi)
    have h1 := degreeOf_gridBasis_le d j 1 e (by simpa [Nat.lt_succ_iff] using hj)
    fin_cases e <;> simp at h0 h1 ⊢ <;> omega
  · simp only [map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [eval_gridBasis d a 0 _ a ha (by simp [pt]), eval_gridBasis d b 1 _ b hb (by simp [pt])]
      simp
    · intro j _ hj
      rw [eval_gridBasis d j 1 _ b hb (by simp [pt]), ite_eq_right (Ne.symm hj)]
      simp
    · intro hb'
      exact absurd (Finset.mem_range.2 (by omega)) hb'
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [eval_gridBasis d i 0 _ a ha (by simp [pt]), ite_eq_right (Ne.symm hi)]
      simp
    · intro ha'
      exact absurd (Finset.mem_range.2 (by omega)) ha'

/-- A real polynomial that is natural-valued on the quadrant lattice has rational
coefficients. -/
theorem exists_rat_of_natValued (P : MvPolynomial (Fin 2) ℝ) (h : NatValued P) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (algebraMap ℚ ℝ) Q = P := by
  choose val hval using h
  set d := P.totalDegree with hd
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_grid_interpolant d fun a b => (val a b : ℚ)
  refine ⟨Q, ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _
    (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → ℝ))
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (Nat.lt_succ_of_le (max_le ?_ ?_))
    · rw [degreeOf_map_rat]; exact hQdeg i
    · exact degreeOf_le_totalDegree _ _
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.1 (hx 0)
    obtain ⟨b, hb, hxb⟩ := Finset.mem_image.1 (hx 1)
    have hxpt : x = pt ℝ a b := by
      funext i; fin_cases i <;> simp [pt, hxa, hxb]
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha hb
    rw [hxpt, map_sub, eval_pt_map, hQeval a b ha hb, hval a b]
    simp

end FueterPolya

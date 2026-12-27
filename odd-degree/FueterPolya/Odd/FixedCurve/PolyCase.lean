import FueterPolya.Progression
import FueterPolya.Odd.Chart

/-!
# Polynomial parametrizations by the value

A pair of real polynomials `(A, B)` cannot parametrize infinitely many lattice points of the
quadrant by the value of an injective natural-valued polynomial `P`, in the sense
`P (A n, B n) = n`.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- A real polynomial taking rational values at infinitely many natural numbers has rational
coefficients. -/
theorem exists_rat_poly_of_infinite (A : ℝ[X]) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, ∃ q : ℚ, A.eval (n : ℝ) = q) :
    ∃ Aq : ℚ[X], Aq.map (algebraMap ℚ ℝ) = A := by
  classical
  obtain ⟨s, hsS, hsc⟩ := hS.exists_subset_card_eq (A.natDegree + 1)
  set r : ℕ → ℚ := fun n => if hn : n ∈ S then (h n hn).choose else 0 with hr
  have hrs : ∀ n ∈ s, A.eval (n : ℝ) = r n := by
    intro n hn
    have hnS : n ∈ S := hsS hn
    simp only [hr, hnS, ↓reduceDIte]
    exact (h n hnS).choose_spec
  have hinjQ : Set.InjOn (fun n : ℕ => (n : ℚ)) (s : Set ℕ) := Nat.cast_injective.injOn
  have hinjR : Set.InjOn (fun n : ℕ => (n : ℝ)) (s : Set ℕ) := Nat.cast_injective.injOn
  refine ⟨Lagrange.interpolate s (fun n : ℕ => (n : ℚ)) r, ?_⟩
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hinjR ?_ ?_ ?_
  · rw [degree_map]
    exact Lagrange.degree_interpolate_lt _ hinjQ
  · rw [hsc]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)
  · intro n hn
    rw [eval_natCast_map, Lagrange.eval_interpolate_at_node _ hinjQ hn, hrs n hn]
    rfl

/-- **The polynomial case.**  Only finitely many natural numbers `n` are the value of `P` at a
lattice point of the form `(A n, B n)`. -/
theorem finite_poly_pair (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P) (A B : ℝ[X]) :
    {n : ℕ | ∃ x y : ℕ, A.eval (n : ℝ) = x ∧ B.eval (n : ℝ) = y ∧
      MvPolynomial.eval (pt ℚ x y) P = (n : ℚ)}.Finite := by
  by_contra hfin
  set S : Set ℕ := {n : ℕ | ∃ x y : ℕ, A.eval (n : ℝ) = x ∧ B.eval (n : ℝ) = y ∧
      MvPolynomial.eval (pt ℚ x y) P = (n : ℚ)} with hSdef
  have hS : S.Infinite := hfin
  obtain ⟨Aq, hAq⟩ := exists_rat_poly_of_infinite A hS (fun n hn => by
    obtain ⟨x, y, hx, -, -⟩ := hn
    exact ⟨x, by rw [hx]; simp⟩)
  obtain ⟨Bq, hBq⟩ := exists_rat_poly_of_infinite B hS (fun n hn => by
    obtain ⟨x, y, -, hy, -⟩ := hn
    exact ⟨y, by rw [hy]; simp⟩)
  -- rational form of membership
  have hSq : ∀ n ∈ S, ∃ x y : ℕ, Aq.eval (n : ℚ) = x ∧ Bq.eval (n : ℚ) = y ∧
      MvPolynomial.eval (pt ℚ x y) P = (n : ℚ) := by
    rintro n ⟨x, y, hx, hy, hP⟩
    refine ⟨x, y, ?_, ?_, hP⟩
    · have : ((Aq.eval (n : ℚ) : ℚ) : ℝ) = ((x : ℚ) : ℝ) := by
        have h1 := eval_natCast_map (algebraMap ℚ ℝ) Aq n
        rw [hAq, hx] at h1
        rw [Rat.cast_natCast, h1]
        rfl
      exact_mod_cast this
    · have : ((Bq.eval (n : ℚ) : ℚ) : ℝ) = ((y : ℚ) : ℝ) := by
        have h1 := eval_natCast_map (algebraMap ℚ ℝ) Bq n
        rw [hBq, hy] at h1
        rw [Rat.cast_natCast, h1]
        rfl
      exact_mod_cast this
  -- the restriction of `P` to the curve is the identity
  have hR : MvPolynomial.aeval ![Aq, Bq] P = X := by
    apply eq_of_infinite_eval_eq
    refine ((hS.image Nat.cast_injective.injOn).mono ?_)
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨x, y, hx, hy, hP⟩ := hSq n hn
    show (MvPolynomial.aeval ![Aq, Bq] P).eval (n : ℚ) = (X : ℚ[X]).eval (n : ℚ)
    rw [eval_aeval_pair, hx, hy, eval_X]
    exact hP
  -- eventual nonnegativity
  have hfreq : ∀ K : ℕ, ∃ n ∈ S, K ≤ n := fun K => by
    obtain ⟨n, hn, hK⟩ := hS.exists_gt K
    exact ⟨n, hn, hK.le⟩
  obtain ⟨M1, hM1⟩ := eventually_nonneg_of_frequently Aq (fun K => by
    obtain ⟨n, hn, hK⟩ := hfreq K
    obtain ⟨x, y, hx, -, -⟩ := hSq n hn
    exact ⟨n, by exact_mod_cast hK, by rw [hx]; positivity⟩)
  obtain ⟨M2, hM2⟩ := eventually_nonneg_of_frequently Bq (fun K => by
    obtain ⟨n, hn, hK⟩ := hfreq K
    obtain ⟨x, y, -, hy, -⟩ := hSq n hn
    exact ⟨n, by exact_mod_cast hK, by rw [hy]; positivity⟩)
  obtain ⟨D1, hD1, hp1⟩ := exists_progression_int Aq
  obtain ⟨D2, hD2, hp2⟩ := exists_progression_int Bq
  obtain ⟨t0, ht0⟩ := hS.nonempty
  obtain ⟨x0, y0, hx0, hy0, -⟩ := hSq t0 ht0
  set E : ℕ := D1 * D2 with hE
  have hE0 : 0 < E := Nat.mul_pos hD1 hD2
  have hEq : (E : ℚ) ≠ 0 := by exact_mod_cast hE0.ne'
  set L : ℚ[X] := C (E : ℚ) * X + C (t0 : ℚ) with hL
  have hLeval : ∀ q : ℚ, L.eval q = E * q + t0 := fun q => by simp [hL]
  have hnat : ∀ j : ℕ, max M1 M2 ≤ j → ∃ x y : ℕ,
      (Aq.comp L).eval (j : ℚ) = x ∧ (Bq.comp L).eval (j : ℚ) = y := by
    intro j hj
    have hbig : ((max M1 M2 : ℕ) : ℚ) ≤ (E : ℚ) * j + t0 := by
      have h1 : ((max M1 M2 : ℕ) : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      have h2 : (j : ℚ) ≤ (E : ℚ) * j := by
        have : (1 : ℚ) ≤ E := by exact_mod_cast hE0
        exact le_mul_of_one_le_left (Nat.cast_nonneg j) this
      have h3 : (0 : ℚ) ≤ t0 := Nat.cast_nonneg t0
      linarith
    have hb1 : (M1 : ℚ) ≤ (E : ℚ) * j + t0 :=
      le_trans (by exact_mod_cast le_max_left M1 M2) hbig
    have hb2 : (M2 : ℚ) ≤ (E : ℚ) * j + t0 :=
      le_trans (by exact_mod_cast le_max_right M1 M2) hbig
    obtain ⟨k1, hk1⟩ := hp1 t0 (D2 * j)
    obtain ⟨k2, hk2⟩ := hp2 t0 (D1 * j)
    have e1 : (t0 : ℚ) + D1 * ((D2 * j : ℕ) : ℚ) = (E : ℚ) * j + t0 := by
      rw [hE]; push_cast; ring
    have e2 : (t0 : ℚ) + D2 * ((D1 * j : ℕ) : ℚ) = (E : ℚ) * j + t0 := by
      rw [hE]; push_cast; ring
    rw [e1, hx0] at hk1
    rw [e2, hy0] at hk2
    have n1 := hM1 _ hb1
    have n2 := hM2 _ hb2
    rw [hk1] at n1
    rw [hk2] at n2
    have i1 : (0 : ℤ) ≤ (x0 : ℤ) + k1 := by exact_mod_cast n1
    have i2 : (0 : ℤ) ≤ (y0 : ℤ) + k2 := by exact_mod_cast n2
    refine ⟨((x0 : ℤ) + k1).toNat, ((y0 : ℤ) + k2).toNat, ?_, ?_⟩
    · rw [eval_comp, hLeval, hk1]
      have : ((((x0 : ℤ) + k1).toNat : ℤ) : ℚ) = (((x0 : ℤ) + k1 : ℤ) : ℚ) := by
        rw [Int.toNat_of_nonneg i1]
      rw [Int.cast_natCast] at this
      rw [this]
      push_cast
      rfl
    · rw [eval_comp, hLeval, hk2]
      have : ((((y0 : ℤ) + k2).toNat : ℤ) : ℚ) = (((y0 : ℤ) + k2 : ℤ) : ℚ) := by
        rw [Int.toNat_of_nonneg i2]
      rw [Int.cast_natCast] at this
      rw [this]
      push_cast
      rfl
  have hcomp : MvPolynomial.aeval ![Aq.comp L, Bq.comp L] P = L := by
    rw [aeval_comp_pair, hR, X_comp]
  have hLdeg : L.natDegree = 1 := natDegree_linear hEq
  have hAB : ¬ ((Aq.comp L).natDegree = 0 ∧ (Bq.comp L).natDegree = 0) := by
    rintro ⟨hA0, hB0⟩
    have h0 := eval_aeval_pair P (Aq.comp L) (Bq.comp L) 0
    have h1 := eval_aeval_pair P (Aq.comp L) (Bq.comp L) 1
    rw [eq_C_of_natDegree_eq_zero hA0, eq_C_of_natDegree_eq_zero hB0] at h0 h1
    simp only [eval_C] at h0 h1
    rw [← eq_C_of_natDegree_eq_zero hA0, ← eq_C_of_natDegree_eq_zero hB0, hcomp] at h0 h1
    rw [← h1, hLeval, hLeval] at h0
    apply hEq
    linarith
  have h2 := two_le_natDegree_aeval P hN hI (Aq.comp L) (Bq.comp L) hAB
    (Filter.eventually_atTop.2 ⟨max M1 M2, hnat⟩)
  rw [hcomp, hLdeg] at h2
  omega

end

end FueterPolya

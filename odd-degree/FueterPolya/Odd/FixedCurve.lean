import FueterPolya.Branches.Asymptotics
import FueterPolya.Odd.FixedCurve.Sparse
import FueterPolya.Odd.FixedCurve.Elim
import FueterPolya.Odd.FixedCurve.PolyCase
import FueterPolya.Odd.FixedCurve.Growth

/-!
# Lattice points on a fixed curve

For an injective natural-valued rational polynomial `P` and a nonzero rational polynomial `G`,
the number of lattice points of the quadrant on the curve `G = 0` with `P ≤ N` has a power
saving.
-/

namespace FueterPolya

open Polynomial

noncomputable section

/-- A function that either agrees with a real polynomial on a half-line, or takes integer
values at natural numbers only on a sparse set. -/
def PolyOrSparse (ξ : ℝ → ℝ) : Prop :=
  (∃ (A : Polynomial ℝ) (T : ℝ), ∀ t ≥ T, ξ t = A.eval t) ∨
    SparseSet {n : ℕ | ∃ z : ℤ, ξ n = z}

/-- **Branches of a parametrized family.**  For large parameters the real zeros of
`x ↦ B(t, x)` are the values of finitely many functions, each of which is a polynomial on a
half-line or has sparse integer points. -/
theorem exists_branches_polyOrSparse {B : Polynomial (Polynomial ℝ)} (hB : B ≠ 0) :
    ∃ (t1 : ℝ) (J : ℕ) (ξ : Fin J → ℝ → ℝ),
      (∀ t ≥ t1, ∀ x : ℝ, B.evalEval t x = 0 → ∃ j, ξ j t = x) ∧ ∀ j, PolyOrSparse (ξ j) := by
  obtain ⟨t1, J, ξ, B0, hcont, hcover, hbr, htower⟩ := exists_branches_tower hB
  obtain ⟨K, L, T, hgrow⟩ := exists_root_growth hB
  refine ⟨t1, J, ξ, hcover, fun j => ?_⟩
  obtain ⟨Ξ, hΞ0, hΞd, hΞq⟩ := htower j
  have hc := hcont j
  have h0 : ∀ t ≥ t1, B0.evalEval t (ξ j t) = 0 := fun t ht => (hbr j t ht).1
  have hx : ∀ t ≥ t1, (derivative B0).evalEval t (ξ j t) ≠ 0 := fun t ht => (hbr j t ht).2.1
  have hb : ∀ t ≥ max t1 T, |ξ j t| ≤ K * t ^ (L : ℝ) := by
    intro t ht
    rw [Real.rpow_natCast]
    exact hgrow t (le_trans (le_max_right _ _) ht) _
      (hbr j t (le_trans (le_max_left _ _) ht)).2.2
  obtain ⟨Ci, ti, -, hCi⟩ := branch_growth hc h0 hx hΞ0 hΞd hΞq (L : ℝ) K (max t1 T) hb (L + 1)
  obtain ⟨t2, ht2, htri⟩ := branch_iterate_trichotomy hc h0 hx hΞq (L + 1)
  have hne : (∀ t ≥ t2, Ξ (L + 1) t = 0) ∨ (∀ t ≥ t2, Ξ (L + 1) t ≠ 0) := by
    rcases htri with h | h | h
    · exact Or.inl h
    · exact Or.inr fun t ht => (h t ht).ne'
    · exact Or.inr fun t ht => (h t ht).ne
  rcases hne with hz | hnz
  · obtain ⟨A, -, hA⟩ := branch_eq_poly_of_iterate_zero hΞ0 hΞd ht2 hz
    exact Or.inl ⟨A, t2, hA⟩
  · right
    rw [← hΞ0]
    refine sparse_of_tower Ξ (L + 1) (by omega) (max (max t2 ti) 1) Ci
      (fun i _ t ht => hΞd i t ?_) (fun t ht => hnz t ?_) (fun t ht => ?_)
    · exact lt_of_lt_of_le ht2 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht.le)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht.le
    · have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht.le)
      have h1 := hCi t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht.le)
      have he : (L : ℝ) - ((L + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [he, Real.rpow_neg_one] at h1
      calc |Ξ (L + 1) t| * t ≤ Ci * t⁻¹ * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ = Ci := by field_simp

theorem finite_natCast_lt (t : ℝ) : {n : ℕ | (n : ℝ) < t}.Finite := by
  refine (Set.finite_lt_nat ⌈t⌉₊).subset fun n hn => ?_
  exact Nat.lt_ceil.mpr hn

/-- **Fixed-curve bound.** -/
theorem fixed_curve_bound (P G : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hG : G ≠ 0) :
    PowerSaving P {z : ℕ × ℕ | MvPolynomial.eval (pt ℚ z.1 z.2) G = 0} := by
  classical
  obtain ⟨Φx, Φy, hΦx, hΦy, helim⟩ := exists_elimination P hG
  obtain ⟨tx, Jx, ξ, hcovx, hpsx⟩ := exists_branches_polyOrSparse hΦx
  obtain ⟨ty, Jy, η, hcovy, hpsy⟩ := exists_branches_polyOrSparse hΦy
  choose val hval using hN
  -- the set of values of `P` on the curve
  set V : Set ℕ := {n : ℕ | ∃ x y : ℕ, MvPolynomial.eval (pt ℚ x y) G = 0 ∧
    MvPolynomial.eval (pt ℚ x y) P = (n : ℚ)} with hV
  set Sx : Fin Jx → Set ℕ := fun j =>
    {n : ℕ | SparseSet {n : ℕ | ∃ z : ℤ, ξ j n = z} ∧ ∃ z : ℤ, ξ j n = z} with hSx
  set Sy : Fin Jy → Set ℕ := fun l =>
    {n : ℕ | SparseSet {n : ℕ | ∃ z : ℤ, η l n = z} ∧ ∃ z : ℤ, η l n = z} with hSy
  set F : Fin Jx × Fin Jy → Set ℕ := fun jl =>
    {n : ℕ | (∃ (A : Polynomial ℝ) (T : ℝ), ∀ t ≥ T, ξ jl.1 t = A.eval t) ∧
      (∃ (A : Polynomial ℝ) (T : ℝ), ∀ t ≥ T, η jl.2 t = A.eval t) ∧
      ∃ x y : ℕ, ξ jl.1 n = x ∧ η jl.2 n = y ∧ MvPolynomial.eval (pt ℚ x y) P = (n : ℚ)}
    with hF
  have hSxs : ∀ j, SparseSet (Sx j) := by
    intro j
    by_cases h : SparseSet {n : ℕ | ∃ z : ℤ, ξ j n = z}
    · exact h.mono fun n hn => hn.2
    · exact SparseSet.empty.mono fun n hn => (h hn.1).elim
  have hSys : ∀ l, SparseSet (Sy l) := by
    intro l
    by_cases h : SparseSet {n : ℕ | ∃ z : ℤ, η l n = z}
    · exact h.mono fun n hn => hn.2
    · exact SparseSet.empty.mono fun n hn => (h hn.1).elim
  have hFs : ∀ jl, SparseSet (F jl) := by
    intro jl
    by_cases h : (∃ (A : Polynomial ℝ) (T : ℝ), ∀ t ≥ T, ξ jl.1 t = A.eval t) ∧
        (∃ (A : Polynomial ℝ) (T : ℝ), ∀ t ≥ T, η jl.2 t = A.eval t)
    · obtain ⟨⟨A, TA, hA⟩, ⟨B, TB, hB⟩⟩ := h
      apply SparseSet.of_finite
      refine ((finite_natCast_lt (max TA TB)).union (finite_poly_pair P (fun x y => ⟨val x y, hval x y⟩) hI A B)).subset
        ?_
      rintro n ⟨-, -, x, y, hx, hy, hP⟩
      rcases lt_or_ge (n : ℝ) (max TA TB) with hlt | hge
      · exact Or.inl hlt
      · right
        refine ⟨x, y, ?_, ?_, hP⟩
        · rw [← hA n (le_trans (le_max_left _ _) hge), hx]
        · rw [← hB n (le_trans (le_max_right _ _) hge), hy]
    · exact SparseSet.empty.mono fun n hn => (h ⟨hn.1, hn.2.1⟩).elim
  have hcover : V ⊆ (({n : ℕ | (n : ℝ) < max tx ty} ∪ ⋃ j, Sx j) ∪ ⋃ l, Sy l) ∪ ⋃ jl, F jl := by
    rintro n ⟨x, y, hGz, hPn⟩
    rcases lt_or_ge (n : ℝ) (max tx ty) with hlt | hge
    · exact Or.inl (Or.inl (Or.inl hlt))
    have hGr : MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] G = 0 := by
      have := aeval_ratCast G x y
      rw [Rat.cast_natCast, Rat.cast_natCast] at this
      rw [this]
      have h0 : MvPolynomial.eval ![(x : ℚ), (y : ℚ)] G = 0 := hGz
      rw [h0, Rat.cast_zero]
    have hPr : MvPolynomial.aeval ![(x : ℝ), (y : ℝ)] P = (n : ℝ) := by
      have := aeval_ratCast P x y
      rw [Rat.cast_natCast, Rat.cast_natCast] at this
      rw [this]
      have h0 : MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = (n : ℚ) := hPn
      rw [h0, Rat.cast_natCast]
    obtain ⟨ex, ey⟩ := helim x y hGr
    rw [hPr] at ex ey
    obtain ⟨j, hj⟩ := hcovx n (le_trans (le_max_left _ _) hge) x ex
    obtain ⟨l, hl⟩ := hcovy n (le_trans (le_max_right _ _) hge) y ey
    rcases hpsx j with hpx | hsx
    · rcases hpsy l with hpy | hsy
      · refine Or.inr (Set.mem_iUnion.mpr ⟨(j, l), hpx, hpy, x, y, hj, hl, hPn⟩)
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hsy, (y : ℤ), by rw [hl]; simp⟩))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hsx, (x : ℤ), by rw [hj]; simp⟩)))
  have hVs : SparseSet V :=
    ((((SparseSet.of_finite (finite_natCast_lt _)).union (SparseSet.iUnion Sx hSxs)).union
      (SparseSet.iUnion Sy hSys)).union (SparseSet.iUnion F hFs)).mono hcover
  obtain ⟨C, κ, hκ, hC⟩ := hVs
  refine ⟨C, κ, hκ, fun N T hT => ?_⟩
  set g : ℕ × ℕ → ℕ := fun z => val z.1 z.2 with hg
  have hinj : Set.InjOn g (T : Set (ℕ × ℕ)) := by
    intro z _ z' _ hzz
    have h1 : MvPolynomial.eval (pt ℚ z.1 z.2) P = MvPolynomial.eval (pt ℚ z'.1 z'.2) P := by
      rw [hval, hval]
      exact congrArg (fun n : ℕ => (n : ℚ)) hzz
    obtain ⟨h2, h3⟩ := hI _ _ _ _ h1
    exact Prod.ext h2 h3
  rw [← Finset.card_image_of_injOn hinj]
  refine hC N (T.image g) fun n hn => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hz1, hz2⟩ := hT z hz
  refine ⟨⟨z.1, z.2, hz1, hval z.1 z.2⟩, ?_⟩
  rw [hval] at hz2
  exact_mod_cast hz2

end

end FueterPolya

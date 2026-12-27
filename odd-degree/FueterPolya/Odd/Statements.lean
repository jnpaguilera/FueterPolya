import FueterPolya.Odd.State

/-!
# Statements of the gap-face and tree lemmas

These propositions are proved in later modules; they are named here so that the modules that
consume them and the modules that prove them can be developed independently.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- The region near a face root: chart coordinates `(n, u)` with `u ≥ 1` and
`|n / u ^ (q / p) - c| ≤ ρ`. -/
def gapRegion (e : Chart) (q p : ℕ) (c ρ : ℝ) : Set (ℕ × ℕ) :=
  {z | 1 ≤ ((e.coord z 1 : ℚ) : ℝ) ∧
    |((e.coord z 0 : ℚ) : ℝ) / ((e.coord z 1 : ℚ) : ℝ) ^ ((q : ℝ) / p) - c| ≤ ρ}

/-- The gap-face lemma for `P`: near a positive root `c` of a face polynomial of slope
`q / p ≥ 1`, of multiplicity `r ≥ 2`, with `c ^ p` of degree `k` over `ℚ`, `p k ≥ 2` and
weighted degree at least `p q k r + p`, the number of lattice points with `P ≤ N` has a power
saving. -/
def GapFaceStatement (P : Poly2) : Prop :=
  ∀ (e : Chart) (q p : ℕ), 0 < p → p ≤ q → Nat.Coprime q p → ∀ c : ℝ, 0 < c →
    evalR₁ (facePoly q p (e P)) c = 0 →
    2 ≤ ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c →
    2 ≤ p * (minpoly ℚ (c ^ p)).natDegree →
    p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P) →
    ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (gapRegion e q p c ρ)

/-- The tree lemma for `P`: every half-state has a power saving on a region
`0 ≤ v ≤ ρ w ^ q`, `w ≥ w1`. -/
def TreeStatement (P : Poly2) : Prop :=
  ∀ S : HalfState P, ∃ ρ : ℝ, 0 < ρ ∧ PowerSaving P (halfRegion S.e S.q ρ S.w1)

end FueterPolya

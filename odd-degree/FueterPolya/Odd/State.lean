import FueterPolya.Odd.Chart

/-!
# Half-states of the Newton-tree induction

A half-state records a chart, an integer exponent `q`, and the shape of the top weighted face of
the polynomial in that chart, together with a region of the chart that maps into the quadrant.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- Evaluation of a rational bivariate polynomial at a real point. -/
def evalR (F : Poly2) (v w : ℝ) : ℝ := MvPolynomial.aeval ![v, w] F

/-- Evaluation of a rational univariate polynomial at a real point. -/
def evalR₁ (R : Polynomial ℚ) (z : ℝ) : ℝ := Polynomial.aeval z R

/-- The lattice points of the quadrant whose chart coordinates `(v, w)` satisfy
`w ≥ w1` and `0 ≤ v ≤ ρ w ^ q`. -/
def halfRegion (e : Chart) (q : ℕ) (ρ w1 : ℝ) : Set (ℕ × ℕ) :=
  {z | w1 ≤ ((e.coord z 1 : ℚ) : ℝ) ∧ 0 ≤ e.coord z 0 ∧
    ((e.coord z 0 : ℚ) : ℝ) ≤ ρ * ((e.coord z 1 : ℚ) : ℝ) ^ q}

/-- A half-state for the polynomial `P`. -/
structure HalfState (P : Poly2) where
  /-- the chart; `e P` is the polynomial in chart coordinates `(v, w)` -/
  e : Chart
  /-- the exponent: the region is `0 ≤ v ≤ κ₀ w ^ q` -/
  q : ℕ
  one_le_q : 1 ≤ q
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  w1 : ℝ
  /-- the real region maps into the closed quadrant -/
  maps : ∀ v w : ℝ, w1 ≤ w → 0 ≤ v → v ≤ κ₀ * w ^ q →
    0 ≤ evalR (e (X 0)) v w ∧ 0 ≤ evalR (e (X 1)) v w
  /-- multiplicity of the root `0` of the top face polynomial -/
  r : ℕ
  s : ℕ
  one_le_r : 1 ≤ r
  mult : (facePoly q 1 (e P)).rootMultiplicity 0 = r
  wdeg_eq : wdeg q 1 (e P) = q * r + s
  gap : 1 ≤ s ∨ Odd r
  big : 2 ≤ q → 2 ≤ r ∧ 1 ≤ s
  three_le : 3 ≤ r + s

end FueterPolya

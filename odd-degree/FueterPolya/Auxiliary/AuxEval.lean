import FueterPolya.Odd.State
import FueterPolya.Auxiliary.Reduction

/-!
# Real evaluation of polynomials in one variable over polynomials in two variables

Evaluation homomorphisms at real points, bounds for these evaluations in terms of the
monomials that occur, and a common denominator for the values of a rational polynomial at
points with bounded denominators.
-/

noncomputable section

namespace FueterPolya

namespace AuxPoly

open Polynomial

/-- Real evaluation of the coefficient ring at `(s, v)`. -/
def phi (s v : ℝ) : MvPolynomial (Fin 2) ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![s, v]

/-- Real evaluation at `(z; s, v)`. -/
def ev (z s v : ℝ) : (MvPolynomial (Fin 2) ℚ)[X] →+* ℝ :=
  Polynomial.eval₂RingHom (phi s v) z

theorem phi_eq_sum (s v : ℝ) (m : MvPolynomial (Fin 2) ℚ) :
    phi s v m = ∑ d ∈ m.support, (m.coeff d : ℝ) * (s ^ d 0 * v ^ d 1) := by
  rw [phi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  simp

theorem phi_eq_eval_map (s v : ℝ) (m : MvPolynomial (Fin 2) ℚ) :
    phi s v m = MvPolynomial.eval ![s, v] (MvPolynomial.map (algebraMap ℚ ℝ) m) := by
  rw [MvPolynomial.eval_map]
  rfl

theorem phi_C (s v : ℝ) (a : ℚ) : phi s v (MvPolynomial.C a) = a := by
  simp [phi]

theorem phi_monomial_single (s v : ℝ) (k : ℕ) (a : ℚ) :
    phi s v (MvPolynomial.monomial (Finsupp.single 0 k) a) = a * s ^ k := by
  simp [phi, MvPolynomial.eval₂_monomial]

theorem phi_X_one (s v : ℝ) : phi s v (MvPolynomial.X 1) = v := by
  simp [phi]

theorem ev_eq_sum (z s v : ℝ) (H : (MvPolynomial (Fin 2) ℚ)[X]) :
    ev z s v H = ∑ b ∈ H.support, phi s v (H.coeff b) * z ^ b := by
  rw [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]

theorem ev_monomial (z s v : ℝ) (b : ℕ) (r : MvPolynomial (Fin 2) ℚ) :
    ev z s v (Polynomial.monomial b r) = phi s v r * z ^ b := by
  simp [ev]

theorem ev_C (z s v : ℝ) (r : MvPolynomial (Fin 2) ℚ) :
    ev z s v (Polynomial.C r) = phi s v r := by
  simp [ev]

theorem ev_X_pow (z s v : ℝ) (i : ℕ) :
    ev z s v ((X : (MvPolynomial (Fin 2) ℚ)[X]) ^ i) = z ^ i := by
  simp [ev]

theorem ev_map_C (z s v : ℝ) (B : ℚ[X]) :
    ev z s v (B.map MvPolynomial.C) = evalR₁ B z := by
  rw [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, evalR₁, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext fun a => by simp [phi]

/-- The sum of the absolute values of the coefficients, weighted by powers of a bound for the
outer variable. -/
def cK (H : (MvPolynomial (Fin 2) ℚ)[X]) (Z : ℝ) : ℝ :=
  ∑ b ∈ H.support, ∑ m ∈ (H.coeff b).support, |((H.coeff b).coeff m : ℝ)| * Z ^ b

theorem cK_nonneg (H : (MvPolynomial (Fin 2) ℚ)[X]) {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ cK H Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg hZ _)

/-- If every inner monomial occurring in `H` is at most `δ` in absolute value at `(s, v)`, the
evaluation of `H` is at most a constant times `δ`. -/
theorem abs_ev_le (H : (MvPolynomial (Fin 2) ℚ)[X]) {Z δ z s v : ℝ} (hz : |z| ≤ Z)
    (hδ : ∀ b, ∀ m ∈ (H.coeff b).support, |s ^ m 0 * v ^ m 1| ≤ δ) :
    |ev z s v H| ≤ cK H Z * δ := by
  rw [ev_eq_sum, cK, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hzb : |z| ^ b ≤ Z ^ b := pow_le_pow_left₀ (abs_nonneg z) hz b
  have h1 : |phi s v (H.coeff b)| ≤
      ∑ d ∈ (H.coeff b).support, |((H.coeff b).coeff d : ℝ)| * δ := by
    rw [phi_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hδ b d hd) (abs_nonneg _)
  have h2 : 0 ≤ ∑ d ∈ (H.coeff b).support, |((H.coeff b).coeff d : ℝ)| * δ :=
    (abs_nonneg _).trans h1
  rw [abs_mul, abs_pow]
  calc |phi s v (H.coeff b)| * |z| ^ b
      ≤ (∑ d ∈ (H.coeff b).support, |((H.coeff b).coeff d : ℝ)| * δ) * Z ^ b :=
        mul_le_mul h1 hzb (pow_nonneg (abs_nonneg z) b) h2
    _ = (∑ d ∈ (H.coeff b).support, |((H.coeff b).coeff d : ℝ)| * Z ^ b) * δ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring

/-- Evaluations of a polynomial whose coefficients lie in the `T`-th power of the ideal of the
inner variables are bounded by a constant times the `T`-th power of their sup norm. -/
theorem ev_bound_of_mem_pow {T : ℕ} {E : (MvPolynomial (Fin 2) ℚ)[X]}
    (hE : ∀ n, E.coeff n ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 2) ℚ)) ^ T) {Z : ℝ} (hZ : 0 ≤ Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z s v : ℝ, |z| ≤ Z → |s| ≤ 1 → |v| ≤ 1 →
      |ev z s v E| ≤ K * max |s| |v| ^ T := by
  choose Kn hKn hb using fun n => eval_bound_of_mem_pow (hE n)
  refine ⟨∑ n ∈ E.support, Kn n * Z ^ n,
    Finset.sum_nonneg fun n _ => mul_nonneg (hKn n) (pow_nonneg hZ n), fun z s v hz hs hv => ?_⟩
  rw [ev_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_pow, phi_eq_eval_map]
  have hM : 0 ≤ max |s| |v| := le_max_of_le_left (abs_nonneg _)
  calc _ ≤ (Kn n * max |s| |v| ^ T) * Z ^ n :=
        mul_le_mul (hb n s v hs hv) (pow_le_pow_left₀ (abs_nonneg z) hz n)
          (pow_nonneg (abs_nonneg z) n) (mul_nonneg (hKn n) (pow_nonneg hM T))
    _ = _ := by ring

/-- The values of a rational polynomial at points whose coordinates have denominators dividing
`D` have a common denominator. -/
theorem exists_denominator (G : Poly2) (D : ℕ) (hD : 0 < D) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ n u : ℚ, (∃ a : ℤ, (D : ℚ) * n = a) → (∃ b : ℤ, (D : ℚ) * u = b) →
      ∃ k : ℤ, (Δ : ℚ) * MvPolynomial.eval ![n, u] G = k := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, fun n u _ _ => ⟨a.num, ?_⟩⟩
    rw [MvPolynomial.eval_C, mul_comm]
    exact Rat.mul_den_eq_num a
  | add x y hx hy =>
    obtain ⟨Δ₁, h₁, b₁⟩ := hx
    obtain ⟨Δ₂, h₂, b₂⟩ := hy
    refine ⟨Δ₁ * Δ₂, Nat.mul_pos h₁ h₂, fun n u hn hu => ?_⟩
    obtain ⟨k₁, e₁⟩ := b₁ n u hn hu
    obtain ⟨k₂, e₂⟩ := b₂ n u hn hu
    refine ⟨Δ₂ * k₁ + Δ₁ * k₂, ?_⟩
    rw [map_add]
    push_cast
    rw [← e₁, ← e₂]
    ring
  | mul_X x j hx =>
    obtain ⟨Δ₁, h₁, b₁⟩ := hx
    refine ⟨Δ₁ * D, Nat.mul_pos h₁ hD, fun n u hn hu => ?_⟩
    obtain ⟨k₁, e₁⟩ := b₁ n u hn hu
    have hj : ∃ a : ℤ, (D : ℚ) * (![n, u] : Fin 2 → ℚ) j = a := by
      fin_cases j
      · simpa using hn
      · simpa using hu
    obtain ⟨a, ea⟩ := hj
    refine ⟨k₁ * a, ?_⟩
    rw [map_mul, MvPolynomial.eval_X]
    push_cast
    rw [← e₁, ← ea]
    ring

/-- Real evaluation of a rational polynomial at a rational point. -/
theorem evalR_ratCast (F : Poly2) (n u : ℚ) :
    evalR F (n : ℝ) (u : ℝ) = ((MvPolynomial.eval ![n, u] F : ℚ) : ℝ) := by
  rw [evalR, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two]

theorem evalR_eq_sum' (F : Poly2) (v w : ℝ) :
    evalR F v w = ∑ d ∈ F.support, (F.coeff d : ℝ) * (v ^ d 0 * w ^ d 1) := by
  rw [evalR, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two]

end AuxPoly

end FueterPolya

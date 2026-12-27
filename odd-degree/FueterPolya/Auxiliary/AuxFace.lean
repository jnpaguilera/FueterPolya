import FueterPolya.Auxiliary.AuxEval
import FueterPolya.Auxiliary.AuxCount

/-!
# The weighted homogenisation and the linear system for the auxiliary polynomial

The homogenised polynomial attached to a bivariate polynomial and a pair of weights, its
congruence with the face polynomial, its grading, and the existence of a nonzero solution of
the linear system that removes all low-order modes.
-/

noncomputable section

namespace FueterPolya

namespace AuxPoly

open Polynomial

/-- The weighted homogenisation of `F`, with the value subtracted: in the variables
`z` (outer), `s = X 0`, `v = X 1` (inner) it is `∑ a_ij z ^ i s ^ (W - q i - p j) - v`. -/
def fPoly (q p : ℕ) (F : Poly2) : (MvPolynomial (Fin 2) ℚ)[X] :=
  ∑ m ∈ F.support, Polynomial.monomial (m 0)
      (MvPolynomial.monomial (Finsupp.single 0 (wdeg q p F - (q * m 0 + p * m 1))) (F.coeff m))
    - Polynomial.C (MvPolynomial.X 1)

theorem le_wdeg (q p : ℕ) (F : Poly2) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) :
    q * m 0 + p * m 1 ≤ wdeg q p F :=
  Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => q * m 0 + p * m 1) hm

theorem fPoly_sub_mem (q p : ℕ) (F : Poly2) (k : ℕ) :
    (fPoly q p F - (facePoly q p F).map MvPolynomial.C).coeff k ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
  have key : fPoly q p F - (facePoly q p F).map MvPolynomial.C =
      ∑ m ∈ F.support.filter (fun m => ¬ (q * m 0 + p * m 1 = wdeg q p F)),
        Polynomial.monomial (m 0) (MvPolynomial.monomial
          (Finsupp.single 0 (wdeg q p F - (q * m 0 + p * m 1))) (F.coeff m))
        - Polynomial.C (MvPolynomial.X 1) := by
    rw [fPoly, facePoly, Polynomial.map_sum,
      ← Finset.sum_filter_add_sum_filter_not F.support (fun m => q * m 0 + p * m 1 = wdeg q p F)]
    have gen : ∀ t : Finset (Fin 2 →₀ ℕ), (∀ m ∈ t, q * m 0 + p * m 1 = wdeg q p F) →
        ∑ m ∈ t, Polynomial.monomial (m 0) (MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (wdeg q p F - (q * m 0 + p * m 1))) (F.coeff m)) =
        ∑ m ∈ t, (Polynomial.monomial (m 0) (F.coeff m)).map MvPolynomial.C := by
      intro t ht
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ht m hm, Nat.sub_self, Finsupp.single_zero, Polynomial.map_monomial]
      rfl
    rw [gen (F.support.filter fun m => q * m 0 + p * m 1 = wdeg q p F)
      fun m hm => (Finset.mem_filter.1 hm).2]
    abel
  rw [key, coeff_sub, finsetSum_coeff]
  refine Ideal.sub_mem _ (Ideal.sum_mem _ fun m hm => ?_) ?_
  · rw [Polynomial.coeff_monomial_apply]
    split_ifs
    · rw [Finset.mem_filter] at hm
      have hle := le_wdeg q p F hm.1
      have hpos : 0 < wdeg q p F - (q * m 0 + p * m 1) := by
        have := hm.2
        omega
      rw [← MvPolynomial.C_mul_X_pow_eq_monomial]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) _ hpos)
    · exact zero_mem _
  · rw [Polynomial.coeff_C]
    split_ifs
    · exact Ideal.subset_span (by simp)
    · exact zero_mem _

theorem fPoly_graded (q p : ℕ) (F : Poly2) :
    IsGradedHom p q (wdeg q p F) (wdeg q p F : ZMod p) (fPoly q p F) := by
  classical
  intro b μ hμ
  have hsub : ∀ (x y : MvPolynomial (Fin 2) ℚ) (ν : Fin 2 →₀ ℕ),
      (x - y).coeff ν = x.coeff ν - y.coeff ν := fun x y ν => by simp
  rw [MvPolynomial.mem_support_iff, fPoly, coeff_sub, finsetSum_coeff, hsub,
    MvPolynomial.coeff_sum] at hμ
  by_cases h1 : ((Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).coeff b).coeff μ = 0
  · rw [h1, sub_zero] at hμ
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [Polynomial.coeff_monomial_apply] at hne
    split_ifs at hne with hb
    · rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hμ'
      · subst hb
        subst hμ'
        have hle := le_wdeg q p F hm
        have h : (wdeg q p F - (q * m 0 + p * m 1)) + q * m 0 + p * m 1 = wdeg q p F := by
          omega
        have h' := congrArg (Nat.cast : ℕ → ZMod p) h
        push_cast at h'
        rw [ZMod.natCast_self, zero_mul, add_zero] at h'
        simpa using h'
      · simp at hne
    · simp at hne
  · rw [Polynomial.coeff_C] at h1
    split_ifs at h1 with hb
    · rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at h1
      split_ifs at h1 with hμ'
      · subst hb
        subst hμ'
        simp
      · simp at h1
    · simp at h1

theorem bMap_graded (p q W : ℕ) (hp : 0 < p) (B0 : ℚ[X]) (i0 : ℕ) :
    IsGradedHom p q W ((q : ZMod p) * i0)
      ((X ^ i0 * Polynomial.expand ℚ p B0).map MvPolynomial.C) := by
  classical
  intro b μ hμ
  rw [Polynomial.coeff_map, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hμ
  split_ifs at hμ with h0
  · subst h0
    rw [coeff_X_pow_mul'] at hμ
    split_ifs at hμ with hb
    · rw [coeff_expand hp] at hμ
      split_ifs at hμ with hdiv
      · obtain ⟨k, hk⟩ := hdiv
        have : b = i0 + p * k := by omega
        subst this
        simp
      · exact absurd rfl hμ
    · exact absurd rfl hμ
  · exact absurd rfl hμ

/-- Multiplication by a power of the first inner variable. -/
def hpoly (k : ℕ) (c : (MvPolynomial (Fin 2) ℚ)[X]) : (MvPolynomial (Fin 2) ℚ)[X] :=
  Polynomial.C (MvPolynomial.monomial (Finsupp.single 0 k) (1 : ℚ)) * c

theorem coeff_hpoly (k : ℕ) (c : (MvPolynomial (Fin 2) ℚ)[X]) (b : ℕ) (μ : Fin 2 →₀ ℕ) :
    ((hpoly k c).coeff b).coeff μ =
      if Finsupp.single 0 k ≤ μ then (c.coeff b).coeff (μ - Finsupp.single 0 k) else 0 := by
  classical
  rw [hpoly, coeff_C_mul, MvPolynomial.coeff_monomial_mul', one_mul]

theorem ev_hpoly (z s v : ℝ) (k : ℕ) (c : (MvPolynomial (Fin 2) ℚ)[X]) :
    ev z s v (hpoly k c) = s ^ k * ev z s v c := by
  rw [hpoly, map_mul, ev_C, phi_monomial_single]
  simp

theorem hpoly_graded {p q W : ℕ} {δ : ZMod p} {c : (MvPolynomial (Fin 2) ℚ)[X]}
    (hc : IsGradedHom p q W δ c) (k : ℕ) : IsGradedHom p q W (k + δ) (hpoly k c) := by
  classical
  intro b μ hμ
  rw [MvPolynomial.mem_support_iff, coeff_hpoly] at hμ
  split_ifs at hμ with hle
  · have h1 := hc b _ (MvPolynomial.mem_support_iff.2 hμ)
    have h0 : μ 0 = (μ - Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 0 + k := by
      have := hle 0
      simp only [Finsupp.single_eq_same] at this
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    have h1' : (μ - Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 1 = μ 1 := by simp
    rw [h1'] at h1
    rw [h0, ← h1]
    push_cast
    ring
  · exact absurd rfl hμ

/-- The linear combination of a family with rational coefficients. -/
def Hpoly {ι : Type*} [Fintype ι] (g : ι → ℚ) (h : ι → (MvPolynomial (Fin 2) ℚ)[X]) :
    (MvPolynomial (Fin 2) ℚ)[X] :=
  ∑ x, Polynomial.C (MvPolynomial.C (g x)) * h x

theorem coeff_Hpoly {ι : Type*} [Fintype ι] (g : ι → ℚ) (h : ι → (MvPolynomial (Fin 2) ℚ)[X])
    (b : ℕ) (μ : Fin 2 →₀ ℕ) :
    ((Hpoly g h).coeff b).coeff μ = ∑ x, g x * ((h x).coeff b).coeff μ := by
  rw [Hpoly, finsetSum_coeff, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_C_mul, MvPolynomial.coeff_C_mul]

theorem ev_Hpoly {ι : Type*} [Fintype ι] (g : ι → ℚ) (h : ι → (MvPolynomial (Fin 2) ℚ)[X])
    (z s v : ℝ) : ev z s v (Hpoly g h) = ∑ x, (g x : ℝ) * ev z s v (h x) := by
  rw [Hpoly, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, ev_C, phi_C]

/-- If there are more unknowns than conditions, some nonzero combination of a graded family of
bounded degree has only monomials above the cutoff. -/
theorem exists_solution {p q W a0 N M : ℕ} (hp : 0 < p) (hN : 0 < N) {ι : Type*} [Fintype ι]
    (hcard : (AuxCount.condSet p q a0 N M).card < Fintype.card ι)
    (h : ι → (MvPolynomial (Fin 2) ℚ)[X]) (hdeg : ∀ x b, (h x).coeff b ≠ 0 → b < a0)
    (hgr : ∀ x, IsGradedHom p q W (M : ZMod p) (h x)) :
    ∃ g : ι → ℚ, g ≠ 0 ∧ ∀ b μ, ((Hpoly g h).coeff b).coeff μ ≠ 0 →
      N * M + 1 ≤ N * μ 0 + (N * q * a0 + 1) * μ 1 := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  let mon : ℕ × ℕ × ℕ → (Fin 2 →₀ ℕ) := fun σ =>
    Finsupp.single 0 (p * σ.2.1 + ZMod.val ((M : ZMod p) - (W : ZMod p) * (σ.2.2 : ZMod p) - (q : ZMod p) * (σ.1 : ZMod p))) +
      Finsupp.single 1 σ.2.2
  let L : (ι → ℚ) →ₗ[ℚ] (AuxCount.condSet p q a0 N M → ℚ) :=
    { toFun := fun g σ => ∑ x, g x * ((h x).coeff σ.1.1).coeff (mon σ.1)
      map_add' := fun g g' => by
        funext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a g => by
        funext σ
        simp [Finset.mul_sum, mul_assoc] }
  have hfr : Module.finrank ℚ (AuxCount.condSet p q a0 N M → ℚ) < Module.finrank ℚ (ι → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt hfr (f := L)
  obtain ⟨g, hgker, hg0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨g, hg0, fun b μ hne => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [coeff_Hpoly] at hne
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hx' : ((h x).coeff b).coeff μ ≠ 0 := right_ne_zero_of_mul hx
  have hb : b < a0 := hdeg x b (fun h0 => hx' (by rw [h0]; simp))
  have hgrad := hgr x b μ (MvPolynomial.mem_support_iff.2 hx')
  have hmod : ZMod.val ((M : ZMod p) - (W : ZMod p) * (μ 1 : ZMod p) - (q : ZMod p) * (b : ZMod p)) = μ 0 % p := by
    rw [← ZMod.val_natCast, ← hgrad]
    congr 1
    ring
  have hμ : mon (b, μ 0 / p, μ 1) = μ := by
    ext j
    fin_cases j
    · simp [mon, hmod, Nat.div_add_mod]
    · simp [mon]
  have hmem : (b, μ 0 / p, μ 1) ∈ AuxCount.condSet p q a0 N M := by
    rw [AuxCount.mem_condSet hp hN]
    refine ⟨hb, ?_⟩
    have h1 : p * (μ 0 / p) ≤ μ 0 := Nat.mul_div_le _ _
    have h2 : N * p * (μ 0 / p) ≤ N * μ 0 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    omega
  have h0 := congrFun (LinearMap.mem_ker.1 hgker) ⟨_, hmem⟩
  have h0' : ∑ x, g x * ((h x).coeff b).coeff (mon (b, μ 0 / p, μ 1)) = 0 := h0
  rw [hμ] at h0'
  exact hne h0'

theorem ev_fPoly (q p : ℕ) (F : Poly2) (z s v : ℝ) :
    ev z s v (fPoly q p F) =
      ∑ m ∈ F.support,
        (F.coeff m : ℝ) * s ^ (wdeg q p F - (q * m 0 + p * m 1)) * z ^ m 0 - v := by
  rw [fPoly, map_sub, map_sum, ev_C, phi_X_one]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ev_monomial, phi_monomial_single]

/-- The homogenisation vanishes at the normalised coordinates of a point. -/
theorem ev_fPoly_point (q p : ℕ) (F : Poly2) (N : ℕ) {y : ℝ} (hy : 0 < y) (nr : ℝ) :
    ev (nr / y ^ (N * q)) (y ^ N)⁻¹
      (evalR F nr (y ^ (N * p)) * (y ^ (N * wdeg q p F))⁻¹) (fPoly q p F) = 0 := by
  rw [ev_fPoly, evalR_eq_sum', Finset.sum_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := le_wdeg q p F hm
  obtain ⟨k, hk⟩ : ∃ k, wdeg q p F = k + (q * m 0 + p * m 1) :=
    ⟨_, (Nat.sub_add_cancel hle).symm⟩
  rw [hk, Nat.add_sub_cancel]
  have e : y ^ (N * (k + (q * m 0 + p * m 1))) =
      (y ^ N) ^ k * (y ^ (N * q)) ^ m 0 * (y ^ (N * p)) ^ m 1 := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e]
  have h1 : y ^ N ≠ 0 := (pow_pos hy _).ne'
  have h2 : y ^ (N * q) ≠ 0 := (pow_pos hy _).ne'
  have h3 : y ^ (N * p) ≠ 0 := (pow_pos hy _).ne'
  rw [div_pow, inv_pow]
  field_simp

end AuxPoly

end FueterPolya

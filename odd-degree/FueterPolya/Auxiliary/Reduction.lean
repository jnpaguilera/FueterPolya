import Mathlib

/-!
# Reduction modulo a factorised polynomial, up to a power of an ideal

Algebraic input for the auxiliary polynomial construction: a reduction identity modulo a
polynomial that factors modulo an ideal, its compatibility with a cyclic grading, and a bound
for evaluations of elements of a power of the ideal of the variables.
-/

noncomputable section

namespace FueterPolya

namespace Reduction

open Polynomial

section General

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- One step of the reduction: an error term with coefficients in `I ^ T` is pushed into
`I ^ (T + 1)` at the cost of one more factor of `B`. -/
theorem step (I : Ideal R) {A B : K[X]} (hA : A.Monic) (hAB : IsCoprime A B) {f : R[X]}
    (hf : ∀ n, (f - (A * B).map (algebraMap K R)).coeff n ∈ I) (T e : ℕ) (E : R[X])
    (hE : ∀ n, E.coeff n ∈ I ^ T) :
    ∃ c Q E' : R[X],
      B.map (algebraMap K R) * (E - B.map (algebraMap K R) ^ e * c) = Q * f + E' ∧
      c.degree < A.degree ∧ ∀ n, E'.coeff n ∈ I ^ (T + 1) := by
  have hf' : f - (A * B).map (algebraMap K R) ∈ Ideal.map (C : R →+* R[X]) I :=
    Ideal.mem_map_C_iff.2 hf
  rw [E.as_sum_support]
  refine Finset.sum_induction _
    (fun E : R[X] => ∃ c Q E' : R[X],
      B.map (algebraMap K R) * (E - B.map (algebraMap K R) ^ e * c) = Q * f + E' ∧
      c.degree < A.degree ∧ ∀ n, E'.coeff n ∈ I ^ (T + 1)) ?_ ?_ ?_
  · rintro E₁ E₂ ⟨c₁, Q₁, F₁, h₁, d₁, m₁⟩ ⟨c₂, Q₂, F₂, h₂, d₂, m₂⟩
    refine ⟨c₁ + c₂, Q₁ + Q₂, F₁ + F₂, by linear_combination h₁ + h₂,
      (degree_add_le _ _).trans_lt (max_lt d₁ d₂), fun n => ?_⟩
    rw [coeff_add]
    exact Ideal.add_mem _ (m₁ n) (m₂ n)
  · refine ⟨0, 0, 0, by simp, ?_, fun n => by simp⟩
    rw [degree_zero]
    exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hA.ne_zero)
  · intro n _
    have hμ : E.coeff n ∈ I ^ T := hE n
    generalize E.coeff n = μ at hμ
    obtain ⟨u, B', hu⟩ := hAB
    set ρ : K[X] := (X ^ n * B' ^ e) %ₘ A with hρ
    have hdiv : A ∣ X ^ n - B ^ e * ρ := by
      have h1 : A ∣ 1 - (B' * B) ^ e := by
        have h2 : (1 : K[X]) - B' * B ∣ 1 ^ e - (B' * B) ^ e := sub_dvd_pow_sub_pow _ _ e
        rw [one_pow] at h2
        exact (Dvd.intro_left u (by linear_combination hu)).trans h2
      have h3 : A ∣ X ^ n * B' ^ e - ρ := by
        refine ⟨(X ^ n * B' ^ e) /ₘ A, ?_⟩
        have := modByMonic_add_div (X ^ n * B' ^ e) A
        rw [hρ]
        linear_combination -this
      have h4 : X ^ n - B ^ e * ρ
          = X ^ n * (1 - (B' * B) ^ e) + B ^ e * (X ^ n * B' ^ e - ρ) := by
        rw [mul_pow]; ring
      rw [h4]
      exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h3 _)
    obtain ⟨q, hq⟩ := hdiv
    have hq' : (X : R[X]) ^ n - B.map (algebraMap K R) ^ e * ρ.map (algebraMap K R)
        = A.map (algebraMap K R) * q.map (algebraMap K R) := by
      simpa using congrArg (Polynomial.map (algebraMap K R)) hq
    refine ⟨C μ * ρ.map (algebraMap K R), C μ * q.map (algebraMap K R),
      -(C μ * q.map (algebraMap K R) * (f - (A * B).map (algebraMap K R))), ?_, ?_, ?_⟩
    · rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul]
      linear_combination (C μ * B.map (algebraMap K R)) * hq'
    · calc (C μ * ρ.map (algebraMap K R)).degree
          ≤ (C μ).degree + (ρ.map (algebraMap K R)).degree := degree_mul_le _ _
        _ ≤ 0 + ρ.degree := add_le_add degree_C_le degree_map_le
        _ = ρ.degree := zero_add _
        _ < A.degree := degree_modByMonic_lt _ hA
    · have h5 : C μ * q.map (algebraMap K R) * (f - (A * B).map (algebraMap K R))
          ∈ Ideal.map (C : R →+* R[X]) (I ^ (T + 1)) := by
        rw [pow_succ, Ideal.map_mul]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hμ)) hf'
      intro k
      rw [coeff_neg]
      exact neg_mem (Ideal.mem_map_C_iff.1 h5 k)

/-- The reduction identity: modulo `f` and up to an error with coefficients in `I ^ T`, a
power of `B` times `g` is a power of `B` times a polynomial of degree less than `A.degree`. -/
theorem reduction (I : Ideal R) {A B : K[X]} (hA : A.Monic) (hAB : IsCoprime A B) {f : R[X]}
    (hf : ∀ n, (f - (A * B).map (algebraMap K R)).coeff n ∈ I) (T : ℕ) (g : R[X]) :
    ∃ (e : ℕ) (c Q E : R[X]),
      B.map (algebraMap K R) ^ e * (g - c) = Q * f + E ∧
      c.degree < A.degree ∧ ∀ n, E.coeff n ∈ I ^ T := by
  induction T with
  | zero =>
    refine ⟨0, 0, 0, g, by simp, ?_, fun n => by simp⟩
    rw [degree_zero]
    exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hA.ne_zero)
  | succ T ih =>
    obtain ⟨e, c, Q, E, h, hc, hE⟩ := ih
    obtain ⟨c₁, Q₁, E₁, h₁, hc₁, hE₁⟩ := step I hA hAB hf T e E hE
    refine ⟨e + 1, c + c₁, B.map (algebraMap K R) * Q + Q₁, E₁, ?_,
      (degree_add_le _ _).trans_lt (max_lt hc hc₁), hE₁⟩
    rw [pow_succ]
    linear_combination (B.map (algebraMap K R)) * h + h₁

end General

section Grading

open MvPolynomial (weightedHomogeneousComponent IsWeightedHomogeneous)

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M]

/-- Multiplication by a weighted homogeneous polynomial shifts weighted components. -/
theorem component_mul (w : Fin 2 → M) {n : M} (n' : M) {h : MvPolynomial (Fin 2) k}
    (hh : h.IsWeightedHomogeneous w n) (y : MvPolynomial (Fin 2) k) :
    weightedHomogeneousComponent w (n + n') (h * y) = h * weightedHomogeneousComponent w n' y := by
  classical
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul]
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal d, h.coeff x.1 ≠ 0 →
      (Finsupp.weight w d = n + n' ↔ Finsupp.weight w x.2 = n') := by
    intro x hx h0
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add, hh h0, add_right_inj]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases h0 : h.coeff x.1 = 0
    · simp [h0]
    · rw [ite_eq_left ((key x hx h0).1 hd)]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases h0 : h.coeff x.1 = 0
    · simp [h0]
    · rw [ite_eq_right (fun h' => hd ((key x hx h0).2 h')), mul_zero]

/-- A polynomial in one variable over polynomials in two variables is graded of degree `δ` when
every monomial `s ^ a * v ^ h * z ^ b` occurring in it has weight `δ`, the two inner variables
having weights `w 0`, `w 1` and the outer variable having weight `wz`. -/
def IsGraded (w : Fin 2 → M) (wz δ : M) (x : (MvPolynomial (Fin 2) k)[X]) : Prop :=
  ∀ b : ℕ, (x.coeff b).IsWeightedHomogeneous w (δ - b • wz)

/-- The graded component of degree `δ`. -/
def proj (w : Fin 2 → M) (wz δ : M) (x : (MvPolynomial (Fin 2) k)[X]) :
    (MvPolynomial (Fin 2) k)[X] :=
  x.sum fun b a => monomial b (weightedHomogeneousComponent w (δ - b • wz) a)

variable (w : Fin 2 → M) (wz : M)

theorem coeff_proj (δ : M) (x : (MvPolynomial (Fin 2) k)[X]) (b : ℕ) :
    (proj w wz δ x).coeff b = weightedHomogeneousComponent w (δ - b • wz) (x.coeff b) := by
  rw [proj, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hb
  · rfl
  · rw [notMem_support_iff.1 hb, map_zero]

theorem proj_add (δ : M) (x y : (MvPolynomial (Fin 2) k)[X]) :
    proj w wz δ (x + y) = proj w wz δ x + proj w wz δ y := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  simp only [coeff_proj, coeff_add, map_add]

theorem proj_sub (δ : M) (x y : (MvPolynomial (Fin 2) k)[X]) :
    proj w wz δ (x - y) = proj w wz δ x - proj w wz δ y := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  simp only [coeff_proj, coeff_sub, map_sub]

theorem isGraded_proj (δ : M) (x : (MvPolynomial (Fin 2) k)[X]) :
    IsGraded w wz δ (proj w wz δ x) := fun b => by
  rw [coeff_proj]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _

variable {w wz}

theorem IsGraded.proj_eq {δ : M} {x : (MvPolynomial (Fin 2) k)[X]} (hx : IsGraded w wz δ x) :
    proj w wz δ x = x := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  rw [coeff_proj, (hx b).weightedHomogeneousComponent_same]

theorem IsGraded.proj_mul {δ' : M} {h : (MvPolynomial (Fin 2) k)[X]} (hh : IsGraded w wz δ' h)
    (δ : M) (x : (MvPolynomial (Fin 2) k)[X]) :
    proj w wz (δ' + δ) (h * x) = h * proj w wz δ x := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  rw [coeff_proj, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have e : δ' + δ - b • wz = (δ' - ij.1 • wz) + (δ - ij.2 • wz) := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij, add_smul]
    abel
  rw [coeff_proj, e, component_mul w _ (hh ij.1)]

theorem IsGraded.mul {δ δ' : M} {x y : (MvPolynomial (Fin 2) k)[X]} (hx : IsGraded w wz δ x)
    (hy : IsGraded w wz δ' y) : IsGraded w wz (δ + δ') (x * y) := by
  have := hx.proj_mul δ' y
  rw [hy.proj_eq] at this
  rw [← this]
  exact isGraded_proj w wz _ _

theorem isGraded_one : IsGraded w wz 0 (1 : (MvPolynomial (Fin 2) k)[X]) := fun b => by
  classical
  rw [coeff_one]
  split_ifs with hb
  · subst hb
    simpa using MvPolynomial.isWeightedHomogeneous_one k w
  · exact MvPolynomial.isWeightedHomogeneous_zero k w _

theorem IsGraded.pow {δ : M} {x : (MvPolynomial (Fin 2) k)[X]} (hx : IsGraded w wz δ x)
    (e : ℕ) : IsGraded w wz (e • δ) (x ^ e) := by
  induction e with
  | zero => simpa using isGraded_one
  | succ e ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hx

theorem isGraded_X_pow (i : ℕ) :
    IsGraded w wz (i • wz) ((X : (MvPolynomial (Fin 2) k)[X]) ^ i) := fun b => by
  classical
  rw [coeff_X_pow]
  split_ifs with hb
  · subst hb
    simpa using MvPolynomial.isWeightedHomogeneous_one k w
  · exact MvPolynomial.isWeightedHomogeneous_zero k w _

theorem degree_proj_le (δ : M) (x : (MvPolynomial (Fin 2) k)[X]) :
    (proj w wz δ x).degree ≤ x.degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [coeff_proj, coeff_eq_zero_of_degree_lt hm, map_zero]

theorem coeff_proj_mem_pow (δ : M) {x : (MvPolynomial (Fin 2) k)[X]} {T b : ℕ}
    (hx : x.coeff b ∈ MvPolynomial.idealOfVars (Fin 2) k ^ T) :
    (proj w wz δ x).coeff b ∈ MvPolynomial.idealOfVars (Fin 2) k ^ T := by
  classical
  rw [MvPolynomial.mem_pow_idealOfVars_iff] at hx ⊢
  intro m hm
  rw [coeff_proj, MvPolynomial.support_weightedHomogeneousComponent, Finset.mem_filter] at hm
  exact hx m hm.1

end Grading

end Reduction

section Statements

open Polynomial

/-- The ideal generated by the two variables. -/
theorem span_pair_eq_idealOfVars :
    (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) =
      MvPolynomial.idealOfVars (Fin 2) ℚ := by
  have : (Set.range MvPolynomial.X : Set (MvPolynomial (Fin 2) ℚ)) =
      {MvPolynomial.X 0, MvPolynomial.X 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [MvPolynomial.idealOfVars, this]

/-- Every monomial `s ^ a * v ^ h * z ^ b` occurring in `x` satisfies
`a + W * h + q * b = δ` in `ZMod p`. -/
def IsGradedHom (p q W : ℕ) (δ : ZMod p) (x : (MvPolynomial (Fin 2) ℚ)[X]) : Prop :=
  ∀ b : ℕ, ∀ m ∈ (x.coeff b).support, ((m 0 : ZMod p) + W * m 1 + q * b) = δ

theorem isGradedHom_iff (p q W : ℕ) (δ : ZMod p) (x : (MvPolynomial (Fin 2) ℚ)[X]) :
    IsGradedHom p q W δ x ↔ Reduction.IsGraded ![(1 : ZMod p), (W : ZMod p)] (q : ZMod p) δ x := by
  have key : ∀ (m : Fin 2 →₀ ℕ) (b : ℕ),
      Finsupp.weight ![(1 : ZMod p), (W : ZMod p)] m = δ - b • (q : ZMod p) ↔
        ((m 0 : ZMod p) + W * m 1 + q * b) = δ := by
    intro m b
    rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • ![(1 : ZMod p), (W : ZMod p)] i)
      (fun i => zero_smul _ _), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul, mul_one]
    rw [eq_sub_iff_add_eq, mul_comm (m 1 : ZMod p), mul_comm (b : ZMod p)]
  unfold IsGradedHom Reduction.IsGraded MvPolynomial.IsWeightedHomogeneous
  simp only [MvPolynomial.mem_support_iff, key]

/-- **Graded reduction.** With `s = X 0`, `v = X 1` and `I = (s, v)`: if `f ≡ A * B` modulo
`I` with `A` monic and coprime to `B`, and `f`, `B` are homogeneous for the grading in `ZMod p`
with `deg s = 1`, `deg v = W`, `deg z = q`, then every power of `z` is, after multiplication by
a power of `B` and modulo `f`, congruent to a homogeneous polynomial of the same degree and of
`z`-degree less than `A.degree`, up to an error with coefficients in `I ^ T`. -/
theorem exists_reduction {p q W : ℕ} {A B : ℚ[X]} (hA : A.Monic) (hAB : IsCoprime A B)
    {f : (MvPolynomial (Fin 2) ℚ)[X]}
    (hf : ∀ n, (f - (A * B).map MvPolynomial.C).coeff n ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)))
    (hfW : IsGradedHom p q W (W : ZMod p) f) {δB : ZMod p}
    (hB : IsGradedHom p q W δB (B.map MvPolynomial.C)) (T i : ℕ) :
    ∃ (e : ℕ) (c Q E : (MvPolynomial (Fin 2) ℚ)[X]),
      B.map MvPolynomial.C ^ e * (X ^ i - c) = Q * f + E ∧
      c.degree < A.degree ∧
      IsGradedHom p q W ((q : ZMod p) * i) c ∧
      ∀ n, E.coeff n ∈
        (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) ^ T := by
  obtain ⟨e, c, Q, E, h, hc, hE⟩ := Reduction.reduction
    (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ))
    hA hAB hf T (X ^ i)
  rw [MvPolynomial.algebraMap_eq] at h
  rw [isGradedHom_iff] at hfW hB
  set w : Fin 2 → ZMod p := ![(1 : ZMod p), (W : ZMod p)] with hw
  set wz : ZMod p := (q : ZMod p) with hwz
  have hBe := hB.pow e
  have hX : Reduction.IsGraded w wz (i • wz) ((X : (MvPolynomial (Fin 2) ℚ)[X]) ^ i) :=
    Reduction.isGraded_X_pow i
  have key := congrArg (Reduction.proj w wz (e • δB + i • wz)) h
  rw [hBe.proj_mul, Reduction.proj_sub, hX.proj_eq, Reduction.proj_add, mul_comm Q f,
    show e • δB + i • wz = (W : ZMod p) + (e • δB + i • wz - W) by abel, hfW.proj_mul,
    mul_comm f] at key
  refine ⟨e, Reduction.proj w wz (i • wz) c, _, _, key,
    (Reduction.degree_proj_le _ _).trans_lt hc, ?_, fun n => ?_⟩
  · rw [isGradedHom_iff, show (q : ZMod p) * i = i • wz by rw [nsmul_eq_mul, mul_comm]]
    exact Reduction.isGraded_proj w wz _ _
  · rw [span_pair_eq_idealOfVars]
    exact Reduction.coeff_proj_mem_pow _ (span_pair_eq_idealOfVars ▸ hE n)

private theorem eval_bounded (m : MvPolynomial (Fin 2) ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s₀ v₀ : ℝ, |s₀| ≤ 1 → |v₀| ≤ 1 →
      |MvPolynomial.eval ![s₀, v₀] (MvPolynomial.map (algebraMap ℚ ℝ) m)| ≤ K := by
  induction m using MvPolynomial.induction_on with
  | C a => exact ⟨|(a : ℝ)|, abs_nonneg _, fun s₀ v₀ _ _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨K₁, h₁, b₁⟩ := hx
    obtain ⟨K₂, h₂, b₂⟩ := hy
    refine ⟨K₁ + K₂, add_nonneg h₁ h₂, fun s₀ v₀ hs hv => ?_⟩
    rw [map_add, map_add]
    exact (abs_add_le _ _).trans (add_le_add (b₁ s₀ v₀ hs hv) (b₂ s₀ v₀ hs hv))
  | mul_X x j hx =>
    obtain ⟨K₁, h₁, b₁⟩ := hx
    refine ⟨K₁, h₁, fun s₀ v₀ hs hv => ?_⟩
    rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, abs_mul]
    have hj : |(![s₀, v₀] : Fin 2 → ℝ) j| ≤ 1 := by fin_cases j <;> simpa
    calc _ ≤ K₁ * 1 := mul_le_mul (b₁ s₀ v₀ hs hv) hj (abs_nonneg _) h₁
      _ = K₁ := mul_one _

/-- Real evaluations of an element of the `T`-th power of the ideal `(s, v)` are bounded on the
unit square by a constant times the `T`-th power of the sup norm. -/
theorem eval_bound_of_mem_pow {T : ℕ} {m : MvPolynomial (Fin 2) ℚ}
    (hm : m ∈ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 2) ℚ)) ^ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s₀ v₀ : ℝ, |s₀| ≤ 1 → |v₀| ≤ 1 →
      |MvPolynomial.eval ![s₀, v₀] (MvPolynomial.map (algebraMap ℚ ℝ) m)| ≤
        K * (max |s₀| |v₀|) ^ T := by
  induction T generalizing m with
  | zero =>
    obtain ⟨K, hK, hb⟩ := eval_bounded m
    exact ⟨K, hK, fun s₀ v₀ hs hv => by simpa using hb s₀ v₀ hs hv⟩
  | succ T ih =>
    rw [pow_succ] at hm
    refine Submodule.mul_induction_on hm ?_ ?_
    · intro x hx y hy
      obtain ⟨Kx, hKx, bx⟩ := ih hx
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy
      obtain ⟨Ka, hKa, ba⟩ := eval_bounded a
      obtain ⟨Kb, hKb, bb⟩ := eval_bounded b
      refine ⟨Kx * (Ka + Kb), by positivity, fun s₀ v₀ hs hv => ?_⟩
      have hM : 0 ≤ max |s₀| |v₀| := le_max_of_le_left (abs_nonneg _)
      have hy' : |MvPolynomial.eval ![s₀, v₀] (MvPolynomial.map (algebraMap ℚ ℝ)
          (a * MvPolynomial.X 0 + b * MvPolynomial.X 1))| ≤ (Ka + Kb) * max |s₀| |v₀| := by
        simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        exact add_le_add
          (mul_le_mul (ba s₀ v₀ hs hv) (le_max_left _ _) (abs_nonneg _) hKa)
          (mul_le_mul (bb s₀ v₀ hs hv) (le_max_right _ _) (abs_nonneg _) hKb)
      rw [map_mul, map_mul, abs_mul]
      calc _ ≤ (Kx * max |s₀| |v₀| ^ T) * ((Ka + Kb) * max |s₀| |v₀|) :=
            mul_le_mul (bx s₀ v₀ hs hv) hy' (abs_nonneg _) (by positivity)
        _ = Kx * (Ka + Kb) * max |s₀| |v₀| ^ (T + 1) := by ring
    · rintro x y ⟨K₁, h₁, b₁⟩ ⟨K₂, h₂, b₂⟩
      refine ⟨K₁ + K₂, add_nonneg h₁ h₂, fun s₀ v₀ hs hv => ?_⟩
      rw [map_add, map_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (b₁ s₀ v₀ hs hv) (b₂ s₀ v₀ hs hv))

end Statements

end FueterPolya

import FueterPolya.Auxiliary.AuxFace

/-!
# The auxiliary polynomial

Near a real root of a coprime monic factor of the face polynomial, with enough room in the
weighted degree, all points with bounded denominators at which the polynomial takes small
nonnegative values lie on a fixed curve.
-/

noncomputable section

namespace FueterPolya

namespace AuxPoly

open Polynomial

/-- The size estimate at a point: once all low-order modes are removed, the value of the
combination is at most a constant divided by the scale `y`. -/
theorem key_estimate {p q W a0 N M : ℕ} (hp : 0 < p) (hN : 0 < N) (hWa : q * a0 + p ≤ W)
    (f : (MvPolynomial (Fin 2) ℚ)[X]) (B : ℚ[X]) {ι : Type*} [Fintype ι] (I J : ι → ℕ)
    (hIJ : ∀ x, q * I x + p * J x ≤ M)
    (e : ℕ → ℕ) (cc Q E : ℕ → (MvPolynomial (Fin 2) ℚ)[X])
    (hEq : ∀ i, B.map MvPolynomial.C ^ e i * (X ^ i - cc i) = Q i * f + E i)
    (g : ι → ℚ)
    (hg : ∀ b μ,
      ((Hpoly g fun x => hpoly (M - (q * I x + p * J x)) (cc (I x))).coeff b).coeff μ ≠ 0 →
      N * M + 1 ≤ N * μ 0 + (N * q * a0 + 1) * μ 1)
    {Z β0 : ℝ} (hβ0 : 0 < β0) (KE : ℕ → ℝ) (hKE0 : ∀ i, 0 ≤ KE i)
    (hKE : ∀ i z s v, |z| ≤ Z → |s| ≤ 1 → |v| ≤ 1 →
      |ev z s v (E i)| ≤ KE i * max |s| |v| ^ (N * M + 1))
    {y nr t : ℝ} (hy : 1 ≤ y) (ht0 : 0 ≤ t) (ht : t ≤ y ^ (p * N - 1))
    (hz : |nr / y ^ (N * q)| ≤ Z) (hBz : β0 ≤ |evalR₁ B (nr / y ^ (N * q))|)
    (hf0 : ev (nr / y ^ (N * q)) (y ^ N)⁻¹ (t * (y ^ (N * W))⁻¹) f = 0) :
    |∑ x, (g x : ℝ) * nr ^ I x * (y ^ (N * p)) ^ J x| ≤
      (cK (Hpoly g fun x => hpoly (M - (q * I x + p * J x)) (cc (I x))) Z +
        ∑ x, |(g x : ℝ)| * (KE (I x) / β0 ^ e (I x))) / y := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hpN : 1 ≤ p * N := Nat.mul_pos hp hN
  set z := nr / y ^ (N * q) with hzdef
  set s := (y ^ N)⁻¹ with hsdef
  set v := t * (y ^ (N * W))⁻¹ with hvdef
  set H := Hpoly g fun x => hpoly (M - (q * I x + p * J x)) (cc (I x)) with hH
  have hs0 : 0 < s := inv_pos.2 (pow_pos hy0 _)
  have hsle : s ≤ y⁻¹ := by
    rw [hsdef]
    exact inv_anti₀ hy0 (le_self_pow₀ hy hN.ne')
  have hv0 : 0 ≤ v := mul_nonneg ht0 (inv_nonneg.2 (pow_nonneg hy0.le _))
  have hvle : v ≤ y⁻¹ := by
    rw [hvdef, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hy0 _)]
    have h1 : y ^ (p * N - 1 + 1) ≤ y ^ (N * W) := by
      refine pow_le_pow_right₀ hy ?_
      have h2 : N * p ≤ N * W := Nat.mul_le_mul_left _ (by omega)
      have h3 : p * N = N * p := Nat.mul_comm _ _
      omega
    calc t ≤ y ^ (p * N - 1) := ht
      _ = y⁻¹ * y ^ (p * N - 1 + 1) := by
        rw [pow_succ]
        field_simp
      _ ≤ y⁻¹ * y ^ (N * W) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hy0.le)
  have hyinv1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have hs1 : |s| ≤ 1 := by
    rw [abs_of_pos hs0]
    exact hsle.trans hyinv1
  have hv1 : |v| ≤ 1 := by
    rw [abs_of_nonneg hv0]
    exact hvle.trans hyinv1
  have hmax : max |s| |v| ≤ y⁻¹ :=
    max_le (by rw [abs_of_pos hs0]; exact hsle) (by rw [abs_of_nonneg hv0]; exact hvle)
  have hBz0 : evalR₁ B z ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hBz
    linarith
  have hzi : ∀ i, z ^ i = ev z s v (cc i) + ev z s v (E i) / evalR₁ B z ^ e i := by
    intro i
    have h := congrArg (ev z s v) (hEq i)
    rw [map_mul, map_pow, map_sub, ev_map_C, ev_X_pow, map_add, map_mul, hf0, mul_zero,
      zero_add] at h
    have hne : evalR₁ B z ^ e i ≠ 0 := pow_ne_zero _ hBz0
    rw [← h]
    field_simp
    ring
  have hmono : ∀ x, nr ^ I x * (y ^ (N * p)) ^ J x =
      y ^ (N * M) * (s ^ (M - (q * I x + p * J x)) * z ^ I x) := by
    intro x
    obtain ⟨k, hk⟩ : ∃ k, M = k + (q * I x + p * J x) :=
      ⟨_, (Nat.sub_add_cancel (hIJ x)).symm⟩
    rw [hk, Nat.add_sub_cancel]
    have e1 : y ^ (N * (k + (q * I x + p * J x))) =
        (y ^ N) ^ k * (y ^ (N * q)) ^ I x * (y ^ (N * p)) ^ J x := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, hsdef, hzdef, div_pow, inv_pow]
    have h1 : y ^ N ≠ 0 := (pow_pos hy0 _).ne'
    have h2 : y ^ (N * q) ≠ 0 := (pow_pos hy0 _).ne'
    field_simp
  have hid : ∑ x, (g x : ℝ) * nr ^ I x * (y ^ (N * p)) ^ J x =
      y ^ (N * M) * (ev z s v H + ∑ x, (g x : ℝ) *
        (s ^ (M - (q * I x + p * J x)) * (ev z s v (E (I x)) / evalR₁ B z ^ e (I x)))) := by
    rw [hH, ev_Hpoly, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, hmono x, ev_hpoly, hzi (I x)]
    ring
  have hδ : ∀ b, ∀ μ ∈ (H.coeff b).support, |s ^ μ 0 * v ^ μ 1| ≤ (y ^ (N * M + 1))⁻¹ := by
    intro b μ hμ
    have hexp := hg b μ (MvPolynomial.mem_support_iff.1 hμ)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg hv0 _))]
    have e2 : s ^ μ 0 * v ^ μ 1 = t ^ μ 1 / y ^ (N * μ 0 + N * W * μ 1) := by
      rw [hsdef, hvdef, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, pow_add]
      field_simp
    rw [e2, div_le_iff₀ (pow_pos hy0 _), inv_mul_eq_div, le_div_iff₀ (pow_pos hy0 _)]
    have a1 : (p * N - 1) * μ 1 + μ 1 = p * N * μ 1 := by
      calc (p * N - 1) * μ 1 + μ 1 = (p * N - 1 + 1) * μ 1 := by ring
        _ = p * N * μ 1 := by rw [Nat.sub_add_cancel hpN]
    have a2 : N * (q * a0 + p) * μ 1 ≤ N * W * μ 1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWa)
    have a3 : N * (q * a0 + p) * μ 1 = N * q * a0 * μ 1 + p * N * μ 1 := by ring
    have a4 : (N * q * a0 + 1) * μ 1 = N * q * a0 * μ 1 + μ 1 := by ring
    have hexp' : (p * N - 1) * μ 1 + (N * M + 1) ≤ N * μ 0 + N * W * μ 1 := by omega
    calc t ^ μ 1 * y ^ (N * M + 1) ≤ (y ^ (p * N - 1)) ^ μ 1 * y ^ (N * M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht _) (pow_nonneg hy0.le _)
      _ = y ^ ((p * N - 1) * μ 1 + (N * M + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ y ^ (N * μ 0 + N * W * μ 1) := pow_le_pow_right₀ hy hexp'
  have hHb : |ev z s v H| ≤ cK H Z * (y ^ (N * M + 1))⁻¹ := abs_ev_le H hz hδ
  have hErr : |∑ x, (g x : ℝ) *
      (s ^ (M - (q * I x + p * J x)) * (ev z s v (E (I x)) / evalR₁ B z ^ e (I x)))| ≤
      (∑ x, |(g x : ℝ)| * (KE (I x) / β0 ^ e (I x))) * (y ^ (N * M + 1))⁻¹ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsk : |s| ^ (M - (q * I x + p * J x)) ≤ 1 := pow_le_one₀ (abs_nonneg _) hs1
    have hinv0 : 0 ≤ (y ^ (N * M + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hy0.le _)
    have hEb : |ev z s v (E (I x))| ≤ KE (I x) * (y ^ (N * M + 1))⁻¹ := by
      refine (hKE _ z s v hz hs1 hv1).trans ?_
      rw [← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _) (hKE0 _)
    have hBe : β0 ^ e (I x) ≤ |evalR₁ B z| ^ e (I x) := pow_le_pow_left₀ hβ0.le hBz _
    have hdiv : |ev z s v (E (I x))| / |evalR₁ B z| ^ e (I x) ≤
        KE (I x) * (y ^ (N * M + 1))⁻¹ / β0 ^ e (I x) :=
      div_le_div₀ (mul_nonneg (hKE0 _) hinv0) hEb (pow_pos hβ0 _) hBe
    calc |s| ^ (M - (q * I x + p * J x)) * (|ev z s v (E (I x))| / |evalR₁ B z| ^ e (I x))
        ≤ 1 * (KE (I x) * (y ^ (N * M + 1))⁻¹ / β0 ^ e (I x)) :=
          mul_le_mul hsk hdiv (div_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
            zero_le_one
      _ = KE (I x) / β0 ^ e (I x) * (y ^ (N * M + 1))⁻¹ := by ring
  rw [hid, abs_mul, abs_of_pos (pow_pos hy0 _)]
  calc y ^ (N * M) * |ev z s v H + ∑ x, (g x : ℝ) *
        (s ^ (M - (q * I x + p * J x)) * (ev z s v (E (I x)) / evalR₁ B z ^ e (I x)))|
      ≤ y ^ (N * M) * ((cK H Z + ∑ x, |(g x : ℝ)| * (KE (I x) / β0 ^ e (I x))) *
          (y ^ (N * M + 1))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy0.le _)
        rw [add_mul]
        exact (abs_add_le _ _).trans (add_le_add hHb hErr)
    _ = (cK H Z + ∑ x, |(g x : ℝ)| * (KE (I x) / β0 ^ e (I x))) / y := by
        rw [pow_succ]
        field_simp

theorem eval_monomial_pair (n u : ℚ) (i j : ℕ) (a : ℚ) :
    MvPolynomial.eval ![n, u]
      (MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) a) = a * n ^ i * u ^ j := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_add_index' (by simp)
    (by intros; exact pow_add _ _ _), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  simp [mul_assoc]

end AuxPoly

open Polynomial AuxPoly in
/-- **Auxiliary polynomial.** Let the face polynomial of `F` for the weights `(q, p)` factor as
`A * B` with `A` monic and coprime to `B`, both compatible with the grading, and let `c` be a
real number at which `B` does not vanish.  If the weighted degree is at least
`q * deg A + p`, then there is `ρ > 0` such that for every `θ < 1` and every denominator bound
`D` a fixed nonzero polynomial `G` vanishes at all points `(n, u)` with denominators dividing
`D`, with `u` large, `n` within `ρ u ^ (q / p)` of `c u ^ (q / p)`, and
`0 ≤ F (n, u) ≤ u ^ θ`. -/
theorem exists_aux_poly (F : Poly2) (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (_hqp : Nat.Coprime q p)
    (A B A0 B0 : Polynomial ℚ) (i0 : ℕ) (hR : facePoly q p F = A * B)
    (_hA0 : A = Polynomial.expand ℚ p A0) (hA : A.Monic)
    (hB : B = X ^ i0 * Polynomial.expand ℚ p B0) (hAB : IsCoprime A B)
    (c : ℝ) (_hc : 0 < c) (hBc : evalR₁ B c ≠ 0)
    (hW : q * A.natDegree + p ≤ wdeg q p F) :
    ∃ ρ > 0, ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ D : ℕ, 0 < D → ∃ G : Poly2, G ≠ 0 ∧ ∃ u0 : ℝ,
      ∀ n u : ℚ, (∃ a : ℤ, (D : ℚ) * n = a) → (∃ b : ℤ, (D : ℚ) * u = b) → u0 ≤ (u : ℝ) →
        |(n : ℝ) - c * (u : ℝ) ^ ((q : ℝ) / p)| ≤ ρ * (u : ℝ) ^ ((q : ℝ) / p) →
        0 ≤ MvPolynomial.eval ![n, u] F →
        ((MvPolynomial.eval ![n, u] F : ℚ) : ℝ) ≤ (u : ℝ) ^ θ →
        MvPolynomial.eval ![n, u] G = 0 := by
  classical
  have hcont : Continuous fun z : ℝ => evalR₁ B z := by
    unfold evalR₁
    exact Polynomial.continuous_aeval B
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (|evalR₁ B c| / 2)
    (half_pos (abs_pos.2 hBc))
  refine ⟨δ / 2, half_pos hδ, fun θ _ hθ1 D hD => ?_⟩
  have hβ0 : 0 < |evalR₁ B c| / 2 := half_pos (abs_pos.2 hBc)
  have hBlow : ∀ z : ℝ, |z - c| ≤ δ / 2 → |evalR₁ B c| / 2 ≤ |evalR₁ B z| := by
    intro z hz
    have h1 := hδc (show dist z c < δ by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h1
    have h2 : |evalR₁ B c| - |evalR₁ B z| ≤ |evalR₁ B z - evalR₁ B c| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  -- the denominator of the exponent
  obtain ⟨N, hNlt⟩ := exists_nat_gt (1 / (1 - θ))
  have hθpos : 0 < 1 - θ := by linarith
  have hNpos' : (0 : ℝ) < N := lt_trans (one_div_pos.2 hθpos) hNlt
  have hNpos : 0 < N := by exact_mod_cast hNpos'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpNpos : (0 : ℝ) < (p : ℝ) * N := by positivity
  have hθN : θ ≤ 1 - 1 / ((p : ℝ) * N) := by
    have h1 : 1 < (1 - θ) * N := by
      rw [div_lt_iff₀ hθpos] at hNlt
      linarith
    rw [le_sub_comm, div_le_iff₀ hpNpos]
    nlinarith [mul_le_mul_of_nonneg_right hp1 (le_of_lt (lt_trans one_pos h1))]
  -- algebraic data
  have hf : ∀ n, (fPoly q p F - (A * B).map MvPolynomial.C).coeff n ∈
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} : Ideal (MvPolynomial (Fin 2) ℚ)) := by
    intro n
    rw [← hR]
    exact fPoly_sub_mem q p F n
  have hfW := fPoly_graded q p F
  have hBgr : IsGradedHom p q (wdeg q p F) ((q : ZMod p) * i0) (B.map MvPolynomial.C) := by
    rw [hB]
    exact bMap_graded p q _ hp B0 i0
  choose e cc Q E hEq hdeg hgr hE using fun i =>
    exists_reduction hA hAB hf hfW hBgr (N * AuxCount.bigM p q A.natDegree N + 1) i
  have hIJ : ∀ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
      q * x.1.1 + p * x.1.2 ≤ AuxCount.bigM p q A.natDegree N :=
    fun x => (AuxCount.mem_unkSet hp hq).1 x.2
  have hcard : (AuxCount.condSet p q A.natDegree N (AuxCount.bigM p q A.natDegree N)).card <
      Fintype.card (AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N)) := by
    rw [Fintype.card_coe]
    exact AuxCount.card_condSet_lt p q A.natDegree N hp hq hNpos
  have hdegh : ∀ (x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N)) (b : ℕ),
      (hpoly (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2)) (cc x.1.1)).coeff b ≠ 0 →
        b < A.natDegree := by
    intro x b hne
    by_contra hb
    rw [not_lt] at hb
    apply hne
    have h0 : (cc x.1.1).coeff b = 0 := by
      refine coeff_eq_zero_of_degree_lt ((hdeg x.1.1).trans_le ?_)
      rw [degree_eq_natDegree hA.ne_zero]
      exact_mod_cast hb
    rw [hpoly, coeff_C_mul, h0, mul_zero]
  have hgrh : ∀ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
      IsGradedHom p q (wdeg q p F) ((AuxCount.bigM p q A.natDegree N : ℕ) : ZMod p)
        (hpoly (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2)) (cc x.1.1)) := by
    intro x
    have h1 := hpoly_graded (hgr x.1.1)
      (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2))
    have h2 : ((AuxCount.bigM p q A.natDegree N : ℕ) : ZMod p) =
        ((AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2) : ℕ) : ZMod p) +
          (q : ZMod p) * (x.1.1 : ℕ) := by
      have h3 : AuxCount.bigM p q A.natDegree N =
          (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2)) + q * x.1.1 +
            p * x.1.2 := by
        have := hIJ x
        omega
      have h4 := congrArg (Nat.cast : ℕ → ZMod p) h3
      push_cast at h4
      rw [ZMod.natCast_self, zero_mul, add_zero] at h4
      exact h4
    rw [h2]
    exact h1
  obtain ⟨g, hg0, hg⟩ := exists_solution (W := wdeg q p F) hp hNpos hcard
    (fun x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N) =>
      hpoly (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2)) (cc x.1.1)) hdegh hgrh
  -- the polynomial
  have hμinj : Function.Injective
      (fun x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N) =>
        (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2 : Fin 2 →₀ ℕ)) := by
    intro x x' hxx
    have h0 := DFunLike.congr_fun hxx 0
    have h1 := DFunLike.congr_fun hxx 1
    simp at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  have hGeval : ∀ n u : ℚ,
      ((MvPolynomial.eval ![n, u]
        (∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
          MvPolynomial.monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2) (g x)) : ℚ) : ℝ)
        = ∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
            (g x : ℝ) * (n : ℝ) ^ x.1.1 * (u : ℝ) ^ x.1.2 := by
    intro n u
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eval_monomial_pair]
    push_cast
    ring
  have hG0 : (∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
      MvPolynomial.monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2) (g x) : Poly2) ≠ 0 := by
    obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hg0
    intro hG
    have h1 : (∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
        MvPolynomial.monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2) (g x) : Poly2).coeff
          (Finsupp.single 0 x0.1.1 + Finsupp.single 1 x0.1.2) = 0 := by
      rw [hG]
      simp
    rw [MvPolynomial.coeff_sum] at h1
    simp only [MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single x0 (fun x _ hne => ite_eq_right fun h => hne (hμinj h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl] at h1
    exact hx0 h1
  -- constants
  have hZ0 : 0 ≤ |c| + δ / 2 := by positivity
  choose KE hKE0 hKE using fun i => ev_bound_of_mem_pow (hE i) hZ0
  obtain ⟨Δ, hΔ, hΔint⟩ := exists_denominator
    (∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
      MvPolynomial.monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2) (g x)) D hD
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K =
      cK (Hpoly g fun x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N) =>
        hpoly (AuxCount.bigM p q A.natDegree N - (q * x.1.1 + p * x.1.2)) (cc x.1.1))
          (|c| + δ / 2) +
        ∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
          |(g x : ℝ)| * (KE x.1.1 / (|evalR₁ B c| / 2) ^ e x.1.1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact add_nonneg (cK_nonneg _ hZ0) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (abs_nonneg _) (div_nonneg (hKE0 _) (pow_nonneg hβ0.le _)))
  refine ⟨_, hG0, max 1 ((K * Δ + 1) ^ (p * N)), fun n u hn hu hu0 hnear ht0 htle => ?_⟩
  have hu1 : (1 : ℝ) ≤ u := (le_max_left _ _).trans hu0
  have hu0' : (0 : ℝ) ≤ u := zero_le_one.trans hu1
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (u : ℝ) ^ ((1 : ℝ) / ((p : ℝ) * N)) := ⟨_, rfl⟩
  have hypow : ∀ k : ℕ, y ^ k = (u : ℝ) ^ ((k : ℝ) / ((p : ℝ) * N)) := by
    intro k
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hu0']
    congr 1
    ring
  have hy1 : 1 ≤ y := by
    rw [hydef]
    exact Real.one_le_rpow hu1 (by positivity)
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
  have hyu : y ^ (N * p) = u := by
    rw [hypow]
    have h1 : ((N * p : ℕ) : ℝ) / ((p : ℝ) * N) = 1 := by
      push_cast
      field_simp
    rw [h1, Real.rpow_one]
  have hyq : (u : ℝ) ^ ((q : ℝ) / p) = y ^ (N * q) := by
    rw [hypow]
    congr 1
    push_cast
    field_simp
  have hpN1 : 1 ≤ p * N := Nat.mul_pos hp hNpos
  have hyt : (u : ℝ) ^ θ ≤ y ^ (p * N - 1) := by
    rw [hypow]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    have h1 : ((p * N - 1 : ℕ) : ℝ) / ((p : ℝ) * N) = 1 - 1 / ((p : ℝ) * N) := by
      rw [Nat.cast_sub hpN1]
      push_cast
      field_simp
    rw [h1]
    exact hθN
  have hybig : K * Δ + 1 ≤ y := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := pow_lt_pow_left₀ hlt hy0.le (show p * N ≠ 0 by omega)
    have h2 : y ^ (p * N) = u := by
      rw [mul_comm]
      exact hyu
    have h3 := (le_max_right _ _).trans hu0
    linarith
  have hYpos : 0 < y ^ (N * q) := pow_pos hy0 _
  have hzc : |(n : ℝ) / y ^ (N * q) - c| ≤ δ / 2 := by
    rw [hyq] at hnear
    have h1 : (n : ℝ) / y ^ (N * q) - c = ((n : ℝ) - c * y ^ (N * q)) / y ^ (N * q) := by
      field_simp
    rw [h1, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]
    exact hnear
  have hz : |(n : ℝ) / y ^ (N * q)| ≤ |c| + δ / 2 := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) / y ^ (N * q)) c
    linarith
  have hf0 : ev ((n : ℝ) / y ^ (N * q)) (y ^ N)⁻¹
      (((MvPolynomial.eval ![n, u] F : ℚ) : ℝ) * (y ^ (N * wdeg q p F))⁻¹) (fPoly q p F) = 0 := by
    have h1 := ev_fPoly_point q p F N hy0 (n : ℝ)
    rwa [hyu, evalR_ratCast] at h1
  have ht0' : (0 : ℝ) ≤ ((MvPolynomial.eval ![n, u] F : ℚ) : ℝ) := by exact_mod_cast ht0
  have hest := key_estimate hp hNpos hW (fPoly q p F) B
    (fun x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N) => x.1.1)
    (fun x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N) => x.1.2)
    hIJ e cc Q E hEq g hg hβ0 KE hKE0 hKE hy1 ht0' (htle.trans hyt) hz (hBlow _ hzc) hf0
  rw [hyu, ← hGeval, ← hKdef] at hest
  obtain ⟨k, hk⟩ := hΔint n u hn hu
  have hkabs : |(k : ℝ)| < 1 := by
    have h1 : (k : ℝ) = (Δ : ℝ) * ((MvPolynomial.eval ![n, u]
        (∑ x : AuxCount.unkSet p q (AuxCount.bigM p q A.natDegree N),
          MvPolynomial.monomial (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.1.2) (g x)) : ℚ) : ℝ) := by
      exact_mod_cast hk.symm
    rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    calc _ ≤ (Δ : ℝ) * (K / y) := mul_le_mul_of_nonneg_left hest hΔ0
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one hy0]
        linarith [mul_comm (Δ : ℝ) K]
  have hk0 : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hkabs
    exact Int.abs_lt_one_iff.1 h1
  rw [hk0, Int.cast_zero] at hk
  have hΔne : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  exact (mul_eq_zero.1 hk).resolve_left hΔne

end FueterPolya

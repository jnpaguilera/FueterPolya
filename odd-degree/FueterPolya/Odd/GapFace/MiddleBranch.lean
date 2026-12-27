import FueterPolya.Odd.GapFace.Local
import FueterPolya.Odd.GapFace.MiddleAux
import FueterPolya.Odd.FixedCurve.Elim
import FueterPolya.Branches.Asymptotics

/-!
# Branches of zeros near a root of the face polynomial

Near a root of multiplicity at least two of the face polynomial, the zeros of the polynomial
and of its first derivative in the first variable that lie in the window around the root are
values of finitely many branches which stay in the window, have derivative towers with power
asymptotics, and approximate every point of the window at which the polynomial is small.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-- Branch data on the window around a root of multiplicity `r ≥ 2` of the face polynomial. -/
theorem gapFace_branches (F : Poly2) (hF : F ≠ 0) (q p : ℕ) (hq : 0 < q) (hp : 0 < p)
    (hpq : p ≤ q) (c : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hmult : ((facePoly q p F).map (algebraMap ℚ ℝ)).rootMultiplicity c = r)
    (hW : q * r + p * r + p ≤ wdeg q p F) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
      ∃ (ι : Type) (_ : Fintype ι) (Ξ : ι → ℕ → ℝ → ℝ) (t1 u2 C4 : ℝ), 0 ≤ C4 ∧
        (∀ j i, ∀ t > t1, HasDerivAt (Ξ j i) (Ξ j (i + 1) t) t) ∧
        (∀ j i, ∃ Ci ti : ℝ, 0 ≤ Ci ∧ ∀ t ≥ ti,
          |Ξ j i t - c * (∏ l ∈ Finset.range i, ((q : ℝ) / p - l)) * t ^ ((q : ℝ) / p - i)|
            ≤ Ci * t ^ ((q : ℝ) / p - 1 / (p * r) - i)) ∧
        ∀ u n N : ℝ, u2 ≤ u → 0 ≤ N → N ≤ u ^ 2 →
          |n - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) → |evalR F n u| ≤ N →
          ∃ j, |n - Ξ j 0 u| ≤ C4 * N ^ ((1 : ℝ) / r) * u ^ (-(1 + (1 : ℝ) / r)) := by
  classical
  obtain ⟨hqr, ρ0, hρ0, H⟩ := gapFace_local F hF q p hq hp c r (by omega) hmult
  refine ⟨ρ0, hρ0, fun ρ hρ hρle => ?_⟩
  obtain ⟨u0, c1, c2, c3, K, K', hu0, hc1, hc2, hc3, hK, hK', L1, -, -, -, Lb, -, C, hC, L4⟩ :=
    H ρ hρ hρle
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlam0 : (0 : ℝ) ≤ (q : ℝ) / p := by positivity
  have hγ : (0 : ℝ) < 1 / ((p : ℝ) * r) := by positivity
  have hu0pos : 0 < u0 := by linarith
  -- the derivative does not vanish identically
  have hF' : pderiv (0 : Fin 2) F ≠ 0 := by
    intro h0
    have hit : (pderiv (0 : Fin 2))^[r] F = 0 := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Function.iterate_succ_apply, h0]
      exact iterate_map_zero _ _
    have h1 := L1 u0 (c * u0 ^ ((q : ℝ) / p)) le_rfl
      (by rw [sub_self, abs_zero]; exact mul_nonneg hρ.le (Real.rpow_nonneg hu0pos.le _))
    rw [hit] at h1
    simp only [evalR, map_zero, abs_zero] at h1
    have := mul_pos hc1 (Real.rpow_pos_of_pos hu0pos (((wdeg q p F : ℝ) - q * r) / p))
    linarith
  have hB : toBivSwap (F * pderiv (0 : Fin 2) F) ≠ 0 :=
    toBivSwap_ne_zero (mul_ne_zero hF hF')
  obtain ⟨t1, J, ξ, B0, hcont, hall, hbr, htower⟩ := exists_branches_tower hB
  have hBev : ∀ t x : ℝ, (toBivSwap (F * pderiv (0 : Fin 2) F)).evalEval t x
      = evalR F x t * evalR (pderiv (0 : Fin 2) F) x t := by
    intro t x
    rw [evalEval_toBivSwap, map_mul]
    rfl
  obtain ⟨X0, hX01, hX0⟩ := GapMiddle.exists_rpow_small K' (1 / ((p : ℝ) * r)) (ρ / 2) hγ
    (by linarith)
  obtain ⟨u1, hu1def⟩ : ∃ u1, u1 = max X0 (max u0 t1) := ⟨_, rfl⟩
  have hu1X : X0 ≤ u1 := by rw [hu1def]; exact le_max_left _ _
  have hu1u0 : u0 ≤ u1 := by rw [hu1def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hu1t1 : t1 ≤ u1 := by rw [hu1def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hu11 : 1 ≤ u1 := hX01.trans hu1X
  have window_zero : ∀ j, ∀ u ≥ u1, |ξ j u - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
      |ξ j u - c * u ^ ((q : ℝ) / p)| ≤ K' * u ^ ((q : ℝ) / p - 1 / (p * r)) := by
    intro j u hu hwin
    have hz := (hbr j u (hu1t1.trans hu)).2.2
    rw [hBev, mul_eq_zero] at hz
    exact Lb u _ (hu1u0.trans hu) hwin (hz.imp id fun h => ⟨hr, h⟩)
  have half : ∀ j, ∀ u ≥ u1, |ξ j u - c * u ^ ((q : ℝ) / p)| ≤ ρ * u ^ ((q : ℝ) / p) →
      |ξ j u - c * u ^ ((q : ℝ) / p)| ≤ ρ / 2 * u ^ ((q : ℝ) / p) := by
    intro j u hu hwin
    have hupos : 0 < u := by linarith
    refine (window_zero j u hu hwin).trans ?_
    have e : u ^ ((q : ℝ) / p - 1 / (p * r)) = u ^ (-(1 / ((p : ℝ) * r))) * u ^ ((q : ℝ) / p) := by
      rw [← Real.rpow_add hupos]
      congr 1
      ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hX0 u (hu1X.trans hu)).le (Real.rpow_nonneg hupos.le _)
  have hdich : ∀ j, (∀ u ≥ u1, |ξ j u - c * u ^ ((q : ℝ) / p)| / u ^ ((q : ℝ) / p) ≤ ρ / 2) ∨
      (∀ u ≥ u1, ρ < |ξ j u - c * u ^ ((q : ℝ) / p)| / u ^ ((q : ℝ) / p)) := by
    intro j
    refine GapMiddle.dichotomy _ u1 ρ (ρ / 2) (by linarith) ?_ ?_
    · have hrp : ContinuousOn (fun u : ℝ => u ^ ((q : ℝ) / p)) (Set.Ici u1) :=
        (Real.continuous_rpow_const hlam0).continuousOn
      refine ContinuousOn.div ?_ hrp ?_
      · exact (((hcont j).mono (Set.Ici_subset_Ici.mpr hu1t1)).sub
          (continuousOn_const.mul hrp)).abs
      · intro u hu
        have hupos : 0 < u := by linarith [Set.mem_Ici.mp hu]
        exact (Real.rpow_pos_of_pos hupos _).ne'
    · intro u hu hg
      have hupos : 0 < u := by linarith
      have hpw := Real.rpow_pos_of_pos hupos ((q : ℝ) / p)
      rw [div_le_iff₀ hpw] at hg ⊢
      exact half j u hu hg
  choose Ξ hΞ0 hΞd hΞq using htower
  refine ⟨{j : Fin J // ∀ u ≥ u1,
      |ξ j u - c * u ^ ((q : ℝ) / p)| / u ^ ((q : ℝ) / p) ≤ ρ / 2}, inferInstance,
    fun j => Ξ j.1, t1, max u1 (2 / c3), C, hC, fun j i t ht => hΞd j.1 i t ht, ?_, ?_⟩
  · intro j i
    refine branch_asymptotics (hcont j.1) (fun t ht => (hbr j.1 t ht).1)
      (fun t ht => (hbr j.1 t ht).2.1) (hΞ0 j.1) (hΞd j.1) (hΞq j.1) c q p hp
      ((q : ℝ) / p - 1 / (p * r)) K' u1 (fun t ht => window_zero j.1 t ht ?_) i
    have hupos : 0 < t := by linarith
    have hpw := Real.rpow_pos_of_pos hupos ((q : ℝ) / p)
    have := j.2 t ht
    rw [div_le_iff₀ hpw] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hpw.le)
  · intro u n N hu hN0 hNu hwin hval
    have huu1 : u1 ≤ u := le_trans (le_max_left _ _) hu
    have hu1 : 1 ≤ u := hu11.trans huu1
    have hupos : 0 < u := by linarith
    have hpw := Real.rpow_pos_of_pos hupos ((q : ℝ) / p)
    have hcu : 2 ≤ c3 * u := by
      have := le_trans (le_max_right _ _) hu
      rw [div_le_iff₀ hc3] at this
      linarith
    have hW3 : (3 : ℝ) ≤ (wdeg q p F : ℝ) / p := by
      rw [le_div_iff₀ hpR]
      have h1 : p * 2 ≤ q * r := Nat.mul_le_mul hpq hr
      have h2 : p * 2 ≤ p * r := Nat.mul_le_mul_left p hr
      have h3 : 3 * p ≤ wdeg q p F := by omega
      exact_mod_cast h3
    have hlt : N < c3 * u ^ ((wdeg q p F : ℝ) / p) := by
      have e1 : u ^ 3 ≤ u ^ ((wdeg q p F : ℝ) / p) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact hW3)
      have e2 : c3 * u ^ 3 ≤ c3 * u ^ ((wdeg q p F : ℝ) / p) :=
        mul_le_mul_of_nonneg_left e1 hc3.le
      have e3 : 0 < u ^ 2 := by positivity
      nlinarith
    obtain ⟨n', hwin', hzero, hnn'⟩ := L4 u n N (hu1u0.trans huu1) hN0 hlt hwin hval
    have hBz : (toBivSwap (F * pderiv (0 : Fin 2) F)).evalEval u n' = 0 := by
      rw [hBev]
      rcases hzero with h | h <;> simp [h]
    obtain ⟨j, hj⟩ := hall u (hu1t1.trans huu1) n' hBz
    have hinner : ∀ u ≥ u1, |ξ j u - c * u ^ ((q : ℝ) / p)| / u ^ ((q : ℝ) / p) ≤ ρ / 2 := by
      refine (hdich j).resolve_right fun hout => ?_
      have h1 := hout u huu1
      rw [hj, lt_div_iff₀ hpw] at h1
      linarith
    refine ⟨⟨j, hinner⟩, ?_⟩
    show |n - Ξ j 0 u| ≤ _
    rw [hΞ0 j, hj]
    refine hnn'.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg hN0 _)))
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    rw [neg_le_neg_iff]
    have hWr : (q : ℝ) * r + p * r + p ≤ (wdeg q p F : ℝ) := by exact_mod_cast hW
    rw [le_div_iff₀ (by positivity)]
    have e : (1 + (1 : ℝ) / r) * ((p : ℝ) * r) = p * r + p := by
      field_simp
    rw [e]
    linarith

end FueterPolya

import FueterPolya.Odd.GapFace.MiddleAux

/-!
# Short windows contain few rational points near a branch

Rational points with a fixed common denominator lying very close to the bottom level of a
derivative tower cannot cluster: `h + 1` of them span more than a small power of their position,
provided the level `h` of the tower either decays like a nonzero multiple of a negative power or
converges, after division by `h !`, to a number satisfying a Liouville inequality.
-/

noncomputable section

namespace FueterPolya

namespace GapMiddle

open Finset

/-- Nonvanishing top level with power decay. -/
theorem window_nonint (Ξ : ℕ → ℝ → ℝ) (h : ℕ) (t1 : ℝ)
    (hd : ∀ i < h, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (κ g γ a b Ch th C4 : ℝ) (hκ : κ ≠ 0) (hg : 0 < g) (hγ : 0 < γ) (hga : g < a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hbg : b * ((h * (h + 1) / 2 : ℕ) : ℝ) < g)
    (hCh : 0 ≤ Ch) (hC4 : 0 ≤ C4)
    (hasym : ∀ t ≥ th, |Ξ h t - κ * t ^ (-g)| ≤ Ch * t ^ (-g - γ))
    (D : ℕ) (hD : 0 < D) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x y : Fin (h + 1) → ℝ, StrictMono x → X0 ≤ x 0 →
      (∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) → (∀ i, ∃ n : ℤ, (D : ℝ) * y i = n) →
      (∀ i, |y i - Ξ 0 (x i)| ≤ C4 * x i ^ (-a)) →
      (x 0) ^ b < x (Fin.last h) - x 0 := by
  set M : ℕ := h * (h + 1) / 2 with hM
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hfac0 : (0 : ℝ) < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have hfac1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have hκ0 : 0 < |κ| := abs_pos.mpr hκ
  set c' : ℝ := (2 : ℝ) ^ (-g) * |κ| / (2 * (h.factorial : ℝ)) with hc'
  have hc'0 : 0 < c' := by positivity
  set C5 : ℝ := ((h : ℝ) + 1) * C4 * (D : ℝ) ^ h with hC5
  have hC50 : 0 ≤ C5 := by positivity
  set C6 : ℝ := |κ| + Ch + c' with hC6
  have hC60 : 0 ≤ C6 := by positivity
  obtain ⟨X1, hX11, hX1⟩ := exists_rpow_small Ch γ (|κ| / 2) hγ (by positivity)
  obtain ⟨X2, hX21, hX2⟩ := exists_rpow_small C5 (a - g) c' (by linarith) hc'0
  obtain ⟨X3, hX31, hX3⟩ := exists_rpow_small (C6 * (D : ℝ) ^ (M + 1)) (g - b * (M : ℝ)) 1
    (by linarith) one_pos
  refine ⟨max X1 (max X2 (max X3 (max th (|t1| + 1)))), le_max_of_le_left hX11, ?_⟩
  intro x y hx hx0 hxi hyi hy
  by_contra hcon
  rw [not_lt] at hcon
  set X : ℝ := x 0 with hXdef
  have hXX1 : X1 ≤ X := le_trans (le_max_left _ _) hx0
  have hXX2 : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0
  have hXX3 : X3 ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hx0
  have hXr : max th (|t1| + 1) ≤ X := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hx0
  have hXth : th ≤ X := le_trans (le_max_left _ _) hXr
  have hXt1 : t1 < X := by
    have := le_trans (le_max_right _ _) hXr
    linarith [le_abs_self t1]
  have hX1' : 1 ≤ X := hX11.trans hXX1
  have hX0 : 0 < X := by linarith
  set Λ : ℝ := X ^ b with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hX1' hb0.le
  have hΛX : Λ ≤ X := by
    have := Real.rpow_le_rpow_of_exponent_le hX1' hb1
    rwa [Real.rpow_one] at this
  have hxge : ∀ i, X ≤ x i := fun i => hx.monotone (Fin.zero_le i)
  have hxle : ∀ i, x i ≤ x (Fin.last h) := fun i => hx.monotone (Fin.le_last i)
  have hy' : ∀ i, |y i - Ξ 0 (x i)| ≤ C4 * X ^ (-a) := fun i =>
    (hy i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX0 (hxge i) (by linarith)) hC4)
  obtain ⟨τ, hτ, hdd⟩ := dividedDiff_near_tower Ξ h t1 hd D hD x y hx hXt1 hxi _ hy'
  have hτX : X ≤ τ := hτ.1
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hτ2 : τ ≤ 2 * X := by linarith [hτ.2]
  have has := hasym τ (hXth.trans hτX)
  set pτ : ℝ := τ ^ (-g) with hpτ
  set pX : ℝ := X ^ (-g) with hpX
  have hpτ0 : 0 < pτ := Real.rpow_pos_of_pos hτ0 _
  have hpX0 : 0 < pX := Real.rpow_pos_of_pos hX0 _
  have hpτX : pτ ≤ pX := Real.rpow_le_rpow_of_nonpos hX0 hτX (by linarith)
  have hpτlow : (2 : ℝ) ^ (-g) * pX ≤ pτ := by
    rw [hpX, ← Real.mul_rpow (by norm_num) hX0.le]
    exact Real.rpow_le_rpow_of_nonpos hτ0 hτ2 (by linarith)
  have hsplit : τ ^ (-g - γ) = pτ * τ ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hτ0]
  have hγτ0 : 0 < τ ^ (-γ) := Real.rpow_pos_of_pos hτ0 _
  have hγτ1 : τ ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by linarith)
  have h1 := hX1 τ (hXX1.trans hτX)
  rw [hsplit] at has
  have hκp : |κ * pτ| = |κ| * pτ := by rw [abs_mul, abs_of_pos hpτ0]
  -- lower and upper bounds for the top level
  have hlow : pτ * (|κ| / 2) ≤ |Ξ h τ| := by
    have e1 : |κ * pτ| - |Ξ h τ| ≤ |Ξ h τ - κ * pτ| := by
      rw [abs_sub_comm (Ξ h τ)]
      exact abs_sub_abs_le_abs_sub _ _
    have e2 : Ch * (pτ * τ ^ (-γ)) ≤ pτ * (|κ| / 2) := by
      have := mul_le_mul_of_nonneg_left h1.le hpτ0.le
      linarith
    rw [hκp] at e1
    nlinarith
  have hupp : |Ξ h τ| ≤ (|κ| + Ch) * pX := by
    have e1 : |Ξ h τ| - |κ * pτ| ≤ |Ξ h τ - κ * pτ| := abs_sub_abs_le_abs_sub _ _
    rw [hκp] at e1
    have e2 : Ch * (pτ * τ ^ (-γ)) ≤ Ch * pX := by
      apply mul_le_mul_of_nonneg_left _ hCh
      calc pτ * τ ^ (-γ) ≤ pτ * 1 := mul_le_mul_of_nonneg_left hγτ1 hpτ0.le
        _ ≤ pX := by rw [mul_one]; exact hpτX
    have e3 : |κ| * pτ ≤ |κ| * pX := mul_le_mul_of_nonneg_left hpτX hκ0.le
    linarith
  -- the error term
  have hE : ((h : ℝ) + 1) * (C4 * X ^ (-a)) * (D : ℝ) ^ h < c' * pX := by
    have e1 : X ^ (-a) = X ^ (-(a - g)) * pX := by
      rw [hpX, ← Real.rpow_add hX0]
      congr 1
      ring
    have e2 := mul_lt_mul_of_pos_right (hX2 X hXX2) hpX0
    calc ((h : ℝ) + 1) * (C4 * X ^ (-a)) * (D : ℝ) ^ h
        = C5 * X ^ (-(a - g)) * pX := by rw [e1, hC5]; ring
      _ < c' * pX := e2
  have hdiv : |Ξ h τ / (h.factorial : ℝ)| = |Ξ h τ| / (h.factorial : ℝ) := by
    rw [abs_div, abs_of_pos hfac0]
  have hlow' : c' * pX ≤ |Ξ h τ / (h.factorial : ℝ)| := by
    rw [hdiv, le_div_iff₀ hfac0]
    have e1 : c' * pX * (h.factorial : ℝ) = (2 : ℝ) ^ (-g) * pX * (|κ| / 2) := by
      rw [hc']
      field_simp
    rw [e1]
    exact (mul_le_mul_of_nonneg_right hpτlow (by positivity)).trans hlow
  have hne : dividedDiff x y ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg] at hdd
    linarith
  have hddupp : |dividedDiff x y| ≤ C6 * pX := by
    have e1 : |dividedDiff x y| - |Ξ h τ / (h.factorial : ℝ)|
        ≤ |dividedDiff x y - Ξ h τ / (h.factorial : ℝ)| := abs_sub_abs_le_abs_sub _ _
    have e2 : |Ξ h τ / (h.factorial : ℝ)| ≤ |Ξ h τ| := by
      rw [hdiv]
      exact div_le_self (abs_nonneg _) hfac1
    rw [hC6]
    linarith
  have hspan : ∀ i j, |x i - x j| ≤ Λ := by
    intro i j
    rw [abs_le]
    constructor <;> linarith [hxge i, hxge j, hxle i, hxle j]
  have key := one_le_abs_dividedDiff_mul x y D hD hxi hyi hx.injective Λ
    (le_trans (by rw [div_le_one hD0]; exact hD1) hΛ1) hspan hne
  have hΛM : Λ ^ M = X ^ (b * (M : ℝ)) := by
    rw [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
  have hfin : |dividedDiff x y| * ((D : ℝ) * ((D : ℝ) * Λ) ^ (h * (h + 1) / 2)) < 1 := by
    have e1 : pX * X ^ (b * (M : ℝ)) = X ^ (-(g - b * (M : ℝ))) := by
      rw [hpX, ← Real.rpow_add hX0]
      congr 1
      ring
    calc |dividedDiff x y| * ((D : ℝ) * ((D : ℝ) * Λ) ^ (h * (h + 1) / 2))
        ≤ C6 * pX * ((D : ℝ) * ((D : ℝ) * Λ) ^ (h * (h + 1) / 2)) :=
          mul_le_mul_of_nonneg_right hddupp (by positivity)
      _ = C6 * (D : ℝ) ^ (M + 1) * (pX * X ^ (b * (M : ℝ))) := by
          rw [← hM, mul_pow, hΛM]
          ring
      _ = C6 * (D : ℝ) ^ (M + 1) * X ^ (-(g - b * (M : ℝ))) := by rw [e1]
      _ < 1 := hX3 X hXX3
  linarith

/-- The product of the scaled node differences is a positive integer of controlled size. -/
theorem exists_nat_den {h : ℕ} (x : Fin (h + 1) → ℝ) (D : ℕ) (hD : 0 < D) (hx : StrictMono x)
    (hxi : ∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) (Λ : ℝ) (hxΛ : ∀ i j, |x i - x j| ≤ Λ) :
    ∃ Q : ℕ, (D : ℝ) * ∏ i, ∏ j ∈ Finset.Ioi i, ((D : ℝ) * (x j - x i)) = (Q : ℝ) + 1 ∧
      (Q : ℝ) + 1 ≤ (D : ℝ) * ((D : ℝ) * Λ) ^ (h * (h + 1) / 2) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  choose n hn using hxi
  set Z : ℤ := (D : ℤ) * ∏ i, ∏ j ∈ Finset.Ioi i, (n j - n i) with hZ
  have hcast : (D : ℝ) * ∏ i, ∏ j ∈ Finset.Ioi i, ((D : ℝ) * (x j - x i)) = (Z : ℝ) := by
    rw [hZ]
    push_cast
    simp only [mul_sub, hn]
  have hpos : 0 < Z := by
    rw [hZ]
    refine mul_pos (by exact_mod_cast hD) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
    have hij : x i < x j := hx (Finset.mem_Ioi.mp hj)
    have h1 : (D : ℝ) * x i < (D : ℝ) * x j := mul_lt_mul_of_pos_left hij hD0
    rw [hn, hn] at h1
    have h2 : n i < n j := by exact_mod_cast h1
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Z = (Q : ℤ) + 1 := ⟨(Z - 1).toNat, by omega⟩
  have hQr : (Z : ℝ) = (Q : ℝ) + 1 := by rw [hQ]; push_cast; ring
  refine ⟨Q, hcast.trans hQr, ?_⟩
  rw [← hQr, ← hcast]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hD0.le
  rw [Finset.abs_prod, ← sum_card_Ioi h, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [Finset.abs_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  rw [abs_mul, abs_of_pos hD0]
  exact mul_le_mul_of_nonneg_left (hxΛ j i) hD0.le

/-- Top level converging to a number satisfying a Liouville inequality. -/
theorem window_liouville (Ξ : ℕ → ℝ → ℝ) (h : ℕ) (t1 : ℝ)
    (hd : ∀ i < h, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (c γ a b Ch th C4 A : ℝ) (m : ℕ) (hA : 0 < A)
    (hL : ∀ (z : ℤ) (Q : ℕ), (1 : ℝ) ≤ ((Q : ℝ) + 1) ^ m * (|c - z / ((Q : ℝ) + 1)| * A))
    (hγ : 0 < γ) (hγa : γ ≤ a)
    (hbg : b * ((h * (h + 1) / 2 : ℕ) : ℝ) * (m : ℝ) < γ)
    (hCh : 0 ≤ Ch) (hC4 : 0 ≤ C4)
    (hasym : ∀ t ≥ th, |Ξ h t / (h.factorial : ℝ) - c| ≤ Ch * t ^ (-γ))
    (D : ℕ) (hD : 0 < D) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x y : Fin (h + 1) → ℝ, StrictMono x → X0 ≤ x 0 →
      (∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) → (∀ i, ∃ n : ℤ, (D : ℝ) * y i = n) →
      (∀ i, |y i - Ξ 0 (x i)| ≤ C4 * x i ^ (-a)) →
      (x 0) ^ b < x (Fin.last h) - x 0 := by
  set M : ℕ := h * (h + 1) / 2 with hM
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set C5 : ℝ := ((h : ℝ) + 1) * C4 * (D : ℝ) ^ h with hC5
  have hC50 : 0 ≤ C5 := by positivity
  set C9 : ℝ := ((D : ℝ) * (D : ℝ) ^ M) ^ m * ((C5 + Ch) * A) with hC9
  obtain ⟨X1, hX11, hX1⟩ := exists_rpow_small C9 (γ - b * (M : ℝ) * (m : ℝ)) 1
    (by linarith) one_pos
  refine ⟨max X1 (max th (|t1| + 1)), le_max_of_le_left hX11, ?_⟩
  intro x y hx hx0 hxi hyi hy
  by_contra hcon
  rw [not_lt] at hcon
  set X : ℝ := x 0 with hXdef
  have hXX1 : X1 ≤ X := le_trans (le_max_left _ _) hx0
  have hXr : max th (|t1| + 1) ≤ X := le_trans (le_max_right _ _) hx0
  have hXth : th ≤ X := le_trans (le_max_left _ _) hXr
  have hXt1 : t1 < X := by
    have := le_trans (le_max_right _ _) hXr
    linarith [le_abs_self t1]
  have hX1' : 1 ≤ X := hX11.trans hXX1
  have hX0 : 0 < X := by linarith
  set Λ : ℝ := X ^ b with hΛ
  have hΛ0 : 0 < Λ := Real.rpow_pos_of_pos hX0 _
  have hxge : ∀ i, X ≤ x i := fun i => hx.monotone (Fin.zero_le i)
  have hxle : ∀ i, x i ≤ x (Fin.last h) := fun i => hx.monotone (Fin.le_last i)
  have hy' : ∀ i, |y i - Ξ 0 (x i)| ≤ C4 * X ^ (-a) := fun i =>
    (hy i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX0 (hxge i) (by linarith)) hC4)
  obtain ⟨τ, hτ, hdd⟩ := dividedDiff_near_tower Ξ h t1 hd D hD x y hx hXt1 hxi _ hy'
  have hτX : X ≤ τ := hτ.1
  have hτ0 : 0 < τ := by linarith
  have has := hasym τ (hXth.trans hτX)
  set pX : ℝ := X ^ (-γ) with hpX
  have hpX0 : 0 < pX := Real.rpow_pos_of_pos hX0 _
  have hτγ : τ ^ (-γ) ≤ pX := Real.rpow_le_rpow_of_nonpos hX0 hτX (by linarith)
  have hXa : X ^ (-a) ≤ pX := Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hclose : |c - dividedDiff x y| ≤ (C5 + Ch) * pX := by
    have e1 : |c - dividedDiff x y| ≤ |dividedDiff x y - Ξ h τ / (h.factorial : ℝ)|
        + |Ξ h τ / (h.factorial : ℝ) - c| := by
      rw [abs_sub_comm c]
      exact abs_sub_le _ _ _
    have e2 : ((h : ℝ) + 1) * (C4 * X ^ (-a)) * (D : ℝ) ^ h ≤ C5 * pX := by
      have := mul_le_mul_of_nonneg_left hXa hC50
      calc ((h : ℝ) + 1) * (C4 * X ^ (-a)) * (D : ℝ) ^ h = C5 * X ^ (-a) := by rw [hC5]; ring
        _ ≤ C5 * pX := this
    have e3 : Ch * τ ^ (-γ) ≤ Ch * pX := mul_le_mul_of_nonneg_left hτγ hCh
    linarith
  have hspan : ∀ i j, |x i - x j| ≤ Λ := by
    intro i j
    rw [abs_le]
    constructor <;> linarith [hxge i, hxge j, hxle i, hxle j]
  obtain ⟨z, hz⟩ := dividedDiff_mul_eq_int x y D hD hxi hyi hx.injective
  obtain ⟨Q, hQ, hQle⟩ := exists_nat_den x D hD hx hxi Λ hspan
  rw [hQ] at hz
  have hQ0 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hzdd : (z : ℝ) / ((Q : ℝ) + 1) = dividedDiff x y := by
    rw [← hz, mul_div_cancel_right₀ _ hQ0.ne']
  have hLi := hL z Q
  rw [hzdd] at hLi
  have hΛM : (Λ ^ M) ^ m = X ^ (b * (M : ℝ) * (m : ℝ)) := by
    rw [hΛ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
      ← Real.rpow_mul hX0.le]
  have hfin : ((Q : ℝ) + 1) ^ m * (|c - dividedDiff x y| * A) < 1 := by
    have e1 : X ^ (b * (M : ℝ) * (m : ℝ)) * pX = X ^ (-(γ - b * (M : ℝ) * (m : ℝ))) := by
      rw [hpX, ← Real.rpow_add hX0]
      congr 1
      ring
    have e2 : ((Q : ℝ) + 1) ^ m ≤ ((D : ℝ) * ((D : ℝ) * Λ) ^ M) ^ m :=
      pow_le_pow_left₀ hQ0.le hQle m
    have e3 : |c - dividedDiff x y| * A ≤ (C5 + Ch) * pX * A :=
      mul_le_mul_of_nonneg_right hclose hA.le
    calc ((Q : ℝ) + 1) ^ m * (|c - dividedDiff x y| * A)
        ≤ ((D : ℝ) * ((D : ℝ) * Λ) ^ M) ^ m * ((C5 + Ch) * pX * A) :=
          mul_le_mul e2 e3 (by positivity) (by positivity)
      _ = C9 * (X ^ (b * (M : ℝ) * (m : ℝ)) * pX) := by
          rw [mul_pow (D : ℝ) Λ M, ← mul_assoc (D : ℝ) ((D : ℝ) ^ M) (Λ ^ M),
            mul_pow _ (Λ ^ M) m, hΛM, hC9]
          ring
      _ = C9 * X ^ (-(γ - b * (M : ℝ) * (m : ℝ))) := by rw [e1]
      _ < 1 := hX1 X hXX1
  linarith

end GapMiddle

end FueterPolya

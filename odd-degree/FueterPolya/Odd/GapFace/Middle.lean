import FueterPolya.Odd.GapFace.MiddleBranch
import FueterPolya.Odd.GapFace.MiddleWindow
import FueterPolya.Odd.ChartOps
import FueterPolya.Odd.Statements
import FueterPolya.Odd.GapFace.Large

/-!
# The gap-face count in the middle range

Near a positive root of a face polynomial, the lattice points whose second chart coordinate
lies between `(N + 1) ^ (1 - δ)` and `(N + 1) ^ (1 + δ)` and whose value is at most `N` lie very
close to finitely many branches; short windows contain few rational points near a branch, which
gives a power saving.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

namespace GapMiddle

theorem prod_range_sub (n : ℕ) :
    ∏ l ∈ Finset.range n, ((n : ℝ) - l) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    have e : ∀ l ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ)) = (n : ℝ) - l := by
      intro l _
      push_cast
      ring
    rw [Finset.prod_congr rfl e, ih]
    push_cast
    ring

/-- The order `h` of the divided differences and the window exponent `b`, together with the
statement that windows of length `X ^ b` contain at most `h` rational points close to a branch
with the asymptotics of the gap face. -/
theorem exists_window (q p : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqp : Nat.Coprime q p) (c : ℝ)
    (hc : 0 < c) (r : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ p * (minpoly ℚ (c ^ p)).natDegree)
    (D : ℕ) (hD : 0 < D) (C4 : ℝ) (hC4 : 0 ≤ C4) :
    ∃ (h : ℕ) (b : ℝ), 1 ≤ h ∧ 0 < b ∧ b ≤ 1 ∧ ∀ (Ξ : ℕ → ℝ → ℝ) (t1 : ℝ),
      (∀ i, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t) →
      (∀ i, ∃ Ci ti : ℝ, 0 ≤ Ci ∧ ∀ t ≥ ti,
        |Ξ i t - c * (∏ l ∈ Finset.range i, ((q : ℝ) / p - l)) * t ^ ((q : ℝ) / p - i)|
          ≤ Ci * t ^ ((q : ℝ) / p - 1 / (p * r) - i)) →
      ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x y : Fin (h + 1) → ℝ, StrictMono x → X0 ≤ x 0 →
        (∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) → (∀ i, ∃ n : ℤ, (D : ℝ) * y i = n) →
        (∀ i, |y i - Ξ 0 (x i)| ≤ C4 * x i ^ (-(1 - 1 / (2 * (p : ℝ))))) →
        (x 0) ^ b < x (Fin.last h) - x 0 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rcases Nat.lt_or_ge 1 p with hp2 | hp1
  · -- the slope is not an integer
    set h : ℕ := q / p + 1 with hh
    have hh1 : 1 ≤ h := Nat.le_add_left 1 _
    have hnd : ¬ p ∣ q := by
      intro hdvd
      have := Nat.Coprime.eq_one_of_dvd hqp.symm hdvd
      omega
    have hmod : q % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hdm := Nat.div_add_mod q p
    have hml := Nat.mod_lt q hp
    have hph : p * h = p * (q / p) + p := by rw [hh]; ring
    have h1 : q + 1 ≤ p * h := by omega
    have h2 : p * h + 1 ≤ q + p := by omega
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have h1R : (q : ℝ) + 1 ≤ p * h := by exact_mod_cast h1
    have h2R : (p : ℝ) * h + 1 ≤ q + p := by exact_mod_cast h2
    set M : ℕ := h * (h + 1) / 2 with hM
    have hM1 : 1 ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    set g : ℝ := (h : ℝ) - (q : ℝ) / p with hg
    have hg1 : 1 / (p : ℝ) ≤ g := by
      rw [hg, div_le_iff₀ hpR, sub_mul, div_mul_cancel₀ _ hpR.ne']
      linarith
    have hg2 : g ≤ 1 - 1 / (p : ℝ) := by
      rw [hg, ← sub_nonneg]
      have e : 1 - 1 / (p : ℝ) - ((h : ℝ) - (q : ℝ) / p) = ((q : ℝ) + p - (p * h + 1)) / p := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (by linarith) hpR.le
    have hpinv : 0 < 1 / (p : ℝ) := by positivity
    refine ⟨h, 1 / (2 * p * M), hh1, by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    intro Ξ t1 hd has
    obtain ⟨Ch, th, hCh, hash⟩ := has h
    have hκ : c * (∏ l ∈ Finset.range h, ((q : ℝ) / p - l)) ≠ 0 := by
      refine mul_ne_zero hc.ne' (Finset.prod_ne_zero_iff.mpr fun l _ h0 => hnd ?_)
      rw [sub_eq_zero, div_eq_iff hpR.ne'] at h0
      have : q = l * p := by exact_mod_cast h0
      exact ⟨l, by rw [this]; ring⟩
    have hbM : 1 / (2 * (p : ℝ) * M) * (M : ℝ) = 1 / (2 * p) := by
      field_simp
    refine window_nonint Ξ h t1 (fun i _ t ht => hd i t ht) _ g (1 / ((p : ℝ) * r))
      (1 - 1 / (2 * (p : ℝ))) (1 / (2 * p * M)) Ch th C4 hκ (by linarith) (by positivity) ?_
      (by positivity) ?_ ?_ hCh hC4 ?_ D hD
    · have : 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) / 2 := by ring
      rw [this]
      linarith
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    · rw [hbM]
      have : 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) / 2 := by ring
      rw [this]
      linarith
    · intro t ht
      have e1 : (q : ℝ) / p - (h : ℕ) = -g := by rw [hg]; ring
      have e2 : (q : ℝ) / p - 1 / (p * r) - (h : ℕ) = -g - 1 / ((p : ℝ) * r) := by rw [hg]; ring
      have := hash t ht
      rwa [e1, e2] at this
  · -- integer slope: the root is irrational of degree at least two
    obtain rfl : p = 1 := by omega
    simp only [one_mul, pow_one] at hk
    have hirr : Irrational c := by
      rintro ⟨x, rfl⟩
      have e : minpoly ℚ ((x : ℚ) : ℝ) = Polynomial.X - Polynomial.C x :=
        minpoly.eq_X_sub_C ℝ x
      rw [e, Polynomial.natDegree_X_sub_C] at hk
      omega
    have hint : IsIntegral ℚ c := by
      by_contra hni
      rw [minpoly.eq_zero hni, Polynomial.natDegree_zero] at hk
      omega
    obtain ⟨f, hf0, hfa⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hint.isAlgebraic
    obtain ⟨A, hA, hL⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0
      (by rw [Polynomial.eval_map_algebraMap]; exact hfa)
    set m : ℕ := f.natDegree with hm
    set M : ℕ := q * (q + 1) / 2 with hM
    have hM1 : 1 ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hr0 : (0 : ℝ) < r := by linarith
    have hden1 : (1 : ℝ) ≤ 2 * r * M * (m + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hMR) (by linarith)
    refine ⟨q, 1 / (2 * r * M * (m + 1)), hq, by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      exact hden1
    intro Ξ t1 hd has
    obtain ⟨Ch, th, hCh, hash⟩ := has q
    have hfac0 : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have hfac1 : (1 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    refine window_liouville Ξ q t1 (fun i _ t ht => hd i t ht) c (1 / (r : ℝ))
      (1 - 1 / (2 * ((1 : ℕ) : ℝ))) (1 / (2 * r * M * (m + 1))) (max Ch 0) (max th 1) C4 A m hA
      hL (by positivity) ?_ ?_ (le_max_right _ _) hC4 ?_ D hD
    · have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hrR
      have e : (1 : ℝ) - 1 / (2 * ((1 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      rw [e]
      exact this
    · have e : 1 / (2 * (r : ℝ) * M * (m + 1)) * (M : ℝ) * (m : ℝ)
          = 1 / (r : ℝ) * ((m : ℝ) / (2 * (m + 1))) := by
        field_simp
      rw [e]
      have h1 : (m : ℝ) / (2 * (m + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have h2 : 0 < 1 / (r : ℝ) := by positivity
      nlinarith
    · intro t ht
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have ht0 : 0 < t := by linarith
      have h1 := hash t (le_trans (le_max_left _ _) ht)
      have e1 : (q : ℝ) / ((1 : ℕ) : ℝ) - (q : ℕ) = 0 := by simp
      have e2 : (q : ℝ) / ((1 : ℕ) : ℝ) - 1 / (((1 : ℕ) : ℝ) * r) - (q : ℕ) = -(1 / (r : ℝ)) := by
        simp
      have e3 : ∏ l ∈ Finset.range q, ((q : ℝ) / ((1 : ℕ) : ℝ) - l) = (q.factorial : ℝ) := by
        rw [← prod_range_sub q]
        simp
      rw [e1, e2, e3, Real.rpow_zero, mul_one] at h1
      have e4 : Ξ q t / (q.factorial : ℝ) - c = (Ξ q t - c * (q.factorial : ℝ)) / q.factorial := by
        field_simp
      rw [e4, abs_div, abs_of_pos hfac0]
      have hpw : 0 ≤ t ^ (-(1 / (r : ℝ))) := Real.rpow_nonneg ht0.le _
      calc |Ξ q t - c * (q.factorial : ℝ)| / (q.factorial : ℝ)
          ≤ |Ξ q t - c * (q.factorial : ℝ)| := div_le_self (abs_nonneg _) hfac1
        _ ≤ Ch * t ^ (-(1 / (r : ℝ))) := h1
        _ ≤ max Ch 0 * t ^ (-(1 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpw

end GapMiddle

/-- The gap-face count in the middle range `(N + 1) ^ (1 - δ) ≤ u ≤ (N + 1) ^ (1 + δ)` of the
second chart coordinate. -/
theorem gapFace_middle (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P) (e : Chart)
    (q p : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqp : Nat.Coprime q p) (c : ℝ) (hc : 0 < c)
    (_hroot : evalR₁ (facePoly q p (e P)) c = 0)
    (hr : 2 ≤ ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c)
    (hk : 2 ≤ p * (minpoly ℚ (c ^ p)).natDegree)
    (hW : p * q * (minpoly ℚ (c ^ p)).natDegree *
        ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c + p ≤ wdeg q p (e P)) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ z ∈ T, z ∈ gapRegion e q p c ρ ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) ∧
          ((N : ℝ) + 1) ^ (1 - δ) ≤ ((e.coord z 1 : ℚ) : ℝ) ∧
          ((e.coord z 1 : ℚ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 + δ)) →
        (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) := by
  classical
  have hP : P ≠ 0 := ne_zero_of_injOnQuadrant hI
  have hF : e P ≠ 0 := fun h => hP (by simpa using h)
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  obtain ⟨r, hrdef⟩ : ∃ r, ((facePoly q p (e P)).map (algebraMap ℚ ℝ)).rootMultiplicity c = r :=
    ⟨_, rfl⟩
  rw [hrdef] at hr hW
  have hW' : q * r + p * r + p ≤ wdeg q p (e P) := by
    have h1 : q * r * 2 ≤ q * r * (p * (minpoly ℚ (c ^ p)).natDegree) :=
      Nat.mul_le_mul_left _ hk
    have h2 : p * r ≤ q * r := Nat.mul_le_mul_right r hpq
    have h3 : p * q * (minpoly ℚ (c ^ p)).natDegree * r
        = q * r * (p * (minpoly ℚ (c ^ p)).natDegree) := by ring
    omega
  obtain ⟨ρ0, hρ0, HB⟩ := gapFace_branches (e P) hF q p hq hp hpq c r hr hrdef hW'
  refine ⟨ρ0, hρ0, fun ρ hρ hρle => ?_⟩
  obtain ⟨ι, hι, Ξ, t1, u2, C4, hC4, hΞd, hΞas, hatt⟩ := HB ρ hρ hρle
  obtain ⟨D, hD, hden⟩ := e.exists_den_coord
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨h, b, hh, hb0, hb1, hwin⟩ :=
    GapMiddle.exists_window q p hp hpq hqp c hc r hr hk D hD C4 hC4
  choose X0 hX01 hX0 using fun j => hwin (Ξ j) t1 (hΞd j) (hΞas j)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpinv : 1 / (2 * (p : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hpinv0 : 0 < 1 / (2 * (p : ℝ)) := by positivity
  refine ⟨min (1 / (2 * (p : ℝ))) (b / 4), lt_min hpinv0 (by linarith), fun δ hδ hδle => ?_⟩
  have hδp : δ ≤ 1 / (2 * (p : ℝ)) := hδle.trans (min_le_left _ _)
  have hδb : δ ≤ b / 4 := hδle.trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 := hδp.trans hpinv
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 - 1 / (2 * (p : ℝ)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; linarith
  obtain ⟨X5, hX51, hX5⟩ := GapMiddle.exists_rpow_small (2 * C4) a (1 / (D : ℝ)) ha0
    (by positivity)
  have hX0nn : ∀ j, 0 ≤ X0 j := fun j => le_trans zero_le_one (hX01 j)
  obtain ⟨X1, hX1def⟩ : ∃ X1 : ℝ, X1 = max (max u2 X5) (∑ j, X0 j) := ⟨_, rfl⟩
  have hX1u2 : u2 ≤ X1 := by rw [hX1def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX1X5 : X5 ≤ X1 := by rw [hX1def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX1X0 : ∀ j, X0 j ≤ X1 := fun j => by
    rw [hX1def]
    exact le_trans (Finset.single_le_sum (fun i _ => hX0nn i) (Finset.mem_univ j))
      (le_max_right _ _)
  have hX11 : 1 ≤ X1 := hX51.trans hX1X5
  set N0 : ℕ := ⌈X1 ^ 2⌉₊ with hN0
  refine ⟨2 * ((Fintype.card ι : ℝ) * h) + N0, b / 4, by linarith, fun N T hT => ?_⟩
  set Y : ℝ := (N : ℝ) + 1 with hY
  have hY1 : 1 ≤ Y := one_le_natCast_add_one N
  have hY0 : 0 < Y := by linarith
  have hpow1 : (1 : ℝ) ≤ Y ^ (1 - b / 4) := Real.one_le_rpow hY1 (by linarith)
  have hιh : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * h := by positivity
  rcases Nat.lt_or_ge N N0 with hNN | hNN
  · -- small `N`
    have h1 := card_le_of_eval_le hN hI N T (fun z hz => (hT z hz).2.1)
    have h2 : (T.card : ℝ) ≤ (N0 : ℝ) := by
      have : T.card ≤ N0 := by omega
      exact_mod_cast this
    have h3 : (N0 : ℝ) ≤ (N0 : ℝ) * Y ^ (1 - b / 4) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hpow1
    have h4 : 0 ≤ 2 * ((Fintype.card ι : ℝ) * h) * Y ^ (1 - b / 4) := by positivity
    rw [add_mul]
    linarith
  -- large `N`
  set L : ℝ := Y ^ (1 - δ) with hL
  set R : ℝ := Y ^ (1 + δ) with hR
  have hL0 : 0 < L := Real.rpow_pos_of_pos hY0 _
  have hhalf : Y ^ ((1 : ℝ) / 2) ≤ L := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hX1L : X1 ≤ L := by
    refine le_trans ?_ hhalf
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt' (by linarith)]
    have h1 : X1 ^ 2 ≤ (N0 : ℝ) := Nat.le_ceil _
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN
    linarith
  have hL1 : 1 ≤ L := hX11.trans hX1L
  have hLR : L ≤ R := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hLb0 : 0 < L ^ b := Real.rpow_pos_of_pos hL0 _
  -- coordinates
  set nn : ℕ × ℕ → ℝ := fun z => ((e.coord z 0 : ℚ) : ℝ) with hnn
  set uu : ℕ × ℕ → ℝ := fun z => ((e.coord z 1 : ℚ) : ℝ) with huu
  have hint : ∀ (z : ℕ × ℕ) (i : Fin 2), ∃ m : ℤ, (D : ℝ) * ((e.coord z i : ℚ) : ℝ) = m := by
    intro z i
    obtain ⟨m, hm⟩ := hden z i
    exact ⟨m, by exact_mod_cast hm⟩
  have hsq : ∀ z ∈ T, Y ≤ uu z ^ 2 := by
    intro z hz
    have h1 := hhalf.trans (hT z hz).2.2.1
    have h2 : (Y ^ ((1 : ℝ) / 2)) ^ 2 = Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rw [← h2]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) h1 2
  -- every point is close to a branch
  have hex : ∀ z ∈ T, ∃ j, |nn z - Ξ j 0 (uu z)| ≤ C4 * uu z ^ (-a) := by
    intro z hz
    obtain ⟨⟨hu1, hwin⟩, hzN, hlow, -⟩ := hT z hz
    have hLu : L ≤ uu z := hlow
    have hu1' : 1 ≤ uu z := hL1.trans hLu
    have hupos : 0 < uu z := by linarith
    have hpw : (0 : ℝ) < uu z ^ ((q : ℝ) / p) := Real.rpow_pos_of_pos hupos _
    have hval : evalR (e P) (nn z) (uu z) = ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) := by
      rw [← Chart.eval_coord e z P, cast_eval]
    obtain ⟨m, hm⟩ := hN z.1 z.2
    have hNle : ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hzN
    have hN0' : (0 : ℝ) ≤ ((eval (pt ℚ z.1 z.2) P : ℚ) : ℝ) := by
      rw [hm]
      exact_mod_cast Nat.cast_nonneg m
    obtain ⟨j, hj⟩ := hatt (uu z) (nn z) N (hX1u2.trans (hX1L.trans hLu)) (Nat.cast_nonneg N)
      (by linarith [hsq z hz])
      (by
        have : nn z - c * uu z ^ ((q : ℝ) / p)
            = (nn z / uu z ^ ((q : ℝ) / p) - c) * uu z ^ ((q : ℝ) / p) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hpw]
        exact mul_le_mul_of_nonneg_right hwin hpw.le)
      (by rw [hval, abs_of_nonneg hN0']; exact hNle)
    refine ⟨j, hj.trans ?_⟩
    have h1δ : 0 < 1 - δ := by linarith
    have hYu : Y ≤ uu z ^ (1 / (1 - δ)) := by
      have h2 : Y = (Y ^ (1 - δ)) ^ (1 / (1 - δ)) := by
        rw [← Real.rpow_mul hY0.le, mul_one_div_cancel h1δ.ne', Real.rpow_one]
      rw [h2]
      exact Real.rpow_le_rpow hL0.le hLu (by positivity)
    have hNr : (N : ℝ) ^ ((1 : ℝ) / r) ≤ uu z ^ (1 / (1 - δ) * ((1 : ℝ) / r)) := by
      rw [Real.rpow_mul hupos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by positivity)
    have hexp : 1 / (1 - δ) * ((1 : ℝ) / r) + -(1 + (1 : ℝ) / r) ≤ -a := by
      have hr0 : (0 : ℝ) < r := by linarith
      have e1 : 1 / (1 - δ) * ((1 : ℝ) / r) - 1 / r = δ / ((1 - δ) * r) := by
        field_simp
        ring
      have e2 : δ / ((1 - δ) * r) ≤ δ := div_le_self hδ.le (by nlinarith)
      rw [hadef]
      linarith
    calc C4 * (N : ℝ) ^ ((1 : ℝ) / r) * uu z ^ (-(1 + (1 : ℝ) / r))
        ≤ C4 * uu z ^ (1 / (1 - δ) * ((1 : ℝ) / r)) * uu z ^ (-(1 + (1 : ℝ) / r)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNr hC4)
            (Real.rpow_nonneg hupos.le _)
      _ = C4 * uu z ^ (1 / (1 - δ) * ((1 : ℝ) / r) + -(1 + (1 : ℝ) / r)) := by
          rw [mul_assoc, ← Real.rpow_add hupos]
      _ ≤ C4 * uu z ^ (-a) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1' hexp) hC4
  -- the points close to a given branch
  set Tj : ι → Finset (ℕ × ℕ) := fun j =>
    T.filter fun z => |nn z - Ξ j 0 (uu z)| ≤ C4 * uu z ^ (-a) with hTj
  have hinj : ∀ j, Set.InjOn uu (Tj j : Set (ℕ × ℕ)) := by
    intro j z hz z' hz' huz
    obtain ⟨hzT, hza⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    obtain ⟨hzT', hza'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz')
    have hLu : L ≤ uu z := (hT z hzT).2.2.1
    have hsmall := hX5 (uu z) (hX1X5.trans (hX1L.trans hLu))
    rw [← huz] at hza'
    have hdiff : |nn z - nn z'| < 1 / (D : ℝ) := by
      have h1 : |nn z - nn z'| ≤ |nn z - Ξ j 0 (uu z)| + |nn z' - Ξ j 0 (uu z)| := by
        rw [abs_sub_comm (nn z') _]
        exact abs_sub_le _ _ _
      linarith
    obtain ⟨m, hm⟩ := hint z 0
    obtain ⟨m', hm'⟩ := hint z' 0
    have hmm : m = m' := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      have h2 : ((m - m' : ℤ) : ℝ) = (D : ℝ) * (nn z - nn z') := by
        push_cast
        rw [← hm, ← hm']
        ring
      rw [h2, abs_mul, abs_of_pos hD0] at h1
      rw [lt_div_iff₀ hD0] at hdiff
      linarith
    have h0 : e.coord z 0 = e.coord z' 0 := by
      have : (D : ℝ) * ((e.coord z 0 : ℚ) : ℝ) = (D : ℝ) * ((e.coord z' 0 : ℚ) : ℝ) := by
        rw [hm, hm', hmm]
      exact_mod_cast mul_left_cancel₀ hD0.ne' this
    have h1 : e.coord z 1 = e.coord z' 1 := by
      have : ((e.coord z 1 : ℚ) : ℝ) = ((e.coord z' 1 : ℚ) : ℝ) := huz
      exact_mod_cast this
    apply e.coord_injective
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hcardj : ∀ j, ((Tj j).card : ℝ) ≤ h * ((R - L) / L ^ b + 1) := by
    intro j
    rw [← Finset.card_image_of_injOn (hinj j)]
    refine GapMiddle.card_le_of_spread _ h L R (L ^ b) hLb0 hLR ?_ ?_
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hzT, -⟩ := Finset.mem_filter.mp hz
      exact ⟨(hT z hzT).2.2.1, (hT z hzT).2.2.2⟩
    · intro x hx hxS
      have hch : ∀ i, ∃ z, z ∈ Tj j ∧ uu z = x i := fun i => by
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (hxS i)
        exact ⟨z, hz, hzx⟩
      choose zs hzs hzx using hch
      have hzT : ∀ i, zs i ∈ T := fun i => (Finset.mem_filter.mp (hzs i)).1
      have hLx : L ≤ x 0 := by rw [← hzx 0]; exact (hT _ (hzT 0)).2.2.1
      have key := hX0 j x (fun i => nn (zs i)) hx ((hX1X0 j).trans (hX1L.trans hLx))
        (fun i => by rw [← hzx i]; exact hint (zs i) 1) (fun i => hint (zs i) 0)
        (fun i => by
          have := (Finset.mem_filter.mp (hzs i)).2
          rw [hzx i, hadef] at this
          exact this)
      exact lt_of_le_of_lt (Real.rpow_le_rpow hL0.le hLx hb0.le) key
  have hcover : T ⊆ Finset.univ.biUnion Tj := by
    intro z hz
    obtain ⟨j, hj⟩ := hex z hz
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hz, hj⟩⟩
  have hcard1 : (T.card : ℝ) ≤ ∑ j : ι, ((Tj j).card : ℝ) := by
    have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast this
  have hcard2 : (T.card : ℝ) ≤ (Fintype.card ι : ℝ) * (h * ((R - L) / L ^ b + 1)) := by
    refine hcard1.trans ((Finset.sum_le_sum fun j _ => hcardj j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hwinb : (R - L) / L ^ b + 1 ≤ 2 * Y ^ (1 - b / 4) := by
    have e1 : (R - L) / L ^ b ≤ R / L ^ b :=
      div_le_div_of_nonneg_right (by linarith) hLb0.le
    have e2 : R / L ^ b = Y ^ (1 + δ - (1 - δ) * b) := by
      rw [hL, hR, ← Real.rpow_mul hY0.le, ← Real.rpow_sub hY0]
    have e3 : Y ^ (1 + δ - (1 - δ) * b) ≤ Y ^ (1 - b / 4) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith)
    rw [e2] at e1
    linarith
  calc (T.card : ℝ) ≤ (Fintype.card ι : ℝ) * (h * ((R - L) / L ^ b + 1)) := hcard2
    _ = (Fintype.card ι : ℝ) * h * ((R - L) / L ^ b + 1) := by ring
    _ ≤ (Fintype.card ι : ℝ) * h * (2 * Y ^ (1 - b / 4)) :=
        mul_le_mul_of_nonneg_left hwinb hιh
    _ ≤ (2 * ((Fintype.card ι : ℝ) * h) + N0) * Y ^ (1 - b / 4) := by
        have : (0 : ℝ) ≤ (N0 : ℝ) * Y ^ (1 - b / 4) := by positivity
        linarith

end FueterPolya

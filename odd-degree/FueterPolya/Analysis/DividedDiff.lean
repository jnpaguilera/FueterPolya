import Mathlib

/-!
# Divided differences

The divided difference of data `y` at nodes `x`, a mean value theorem for derivative towers,
an integrality statement for rational nodes and values with a common denominator, and a
perturbation bound.
-/

namespace FueterPolya

open Finset Polynomial

/-- The divided difference of the values `y` at the nodes `x`. -/
noncomputable def dividedDiff {m : ℕ} (x y : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)

theorem dividedDiff_zero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    dividedDiff x (fun _ => 0) = 0 := by
  simp [dividedDiff]

theorem dividedDiff_sub {m : ℕ} (x y y' : Fin (m + 1) → ℝ) :
    dividedDiff x y - dividedDiff x y' = dividedDiff x (fun i => y i - y' i) := by
  simp [dividedDiff, sub_div, Finset.sum_sub_distrib]

/-- Iterated Rolle: a derivative tower whose bottom function has `h + 1` zeros has a zero of
its `h`-th level. -/
theorem exists_tower_eq_zero (h : ℕ) :
    ∀ (G : ℕ → ℝ → ℝ) (a b : ℝ) (z : Fin (h + 1) → ℝ), StrictMono z →
      (∀ i, z i ∈ Set.Icc a b) →
      (∀ i < h, ∀ t ∈ Set.Icc a b, HasDerivAt (G i) (G (i + 1) t) t) →
      (∀ i, G 0 (z i) = 0) → ∃ ξ ∈ Set.Icc a b, G h ξ = 0 := by
  induction h with
  | zero =>
    intro G a b z _ hz _ h0
    exact ⟨z 0, hz 0, h0 0⟩
  | succ h ih =>
    intro G a b z hz hzm hG h0
    have key : ∀ i : Fin (h + 1), ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), G 1 c = 0 := by
      intro i
      have hlt : z i.castSucc < z i.succ := hz Fin.castSucc_lt_succ
      have hsub : Set.Icc (z i.castSucc) (z i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hzm _).1 (hzm _).2
      refine exists_hasDerivAt_eq_zero (f := G 0) (f' := G 1) hlt ?_ ?_ ?_
      · intro t ht
        exact (hG 0 (Nat.succ_pos h) t (hsub ht)).continuousAt.continuousWithinAt
      · rw [h0, h0]
      · intro t ht
        exact hG 0 (Nat.succ_pos h) t (hsub (Set.Ioo_subset_Icc_self ht))
    choose w hw hw0 using key
    have hwmono : StrictMono w := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have h1 := (hw i.castSucc).2
      have h2 := (hw i.succ).1
      rw [Fin.succ_castSucc] at h1
      exact h1.trans h2
    have hwm : ∀ i, w i ∈ Set.Icc a b := fun i =>
      ⟨(hzm _).1.trans (hw i).1.le, (hw i).2.le.trans (hzm _).2⟩
    exact ih (fun i => G (i + 1)) a b w hwmono hwm
      (fun i hi t ht => hG (i + 1) (Nat.succ_lt_succ hi) t ht) hw0

/-- Mean value theorem for divided differences. -/
theorem exists_eq_factorial_mul_dividedDiff {h : ℕ} (F : ℕ → ℝ → ℝ) (a b : ℝ)
    (x : Fin (h + 1) → ℝ) (hx : StrictMono x) (hxm : ∀ i, x i ∈ Set.Icc a b)
    (hF : ∀ i < h, ∀ t ∈ Set.Icc a b, HasDerivAt (F i) (F (i + 1) t) t) :
    ∃ ξ ∈ Set.Icc a b, F h ξ = (h.factorial : ℝ) * dividedDiff x (fun i => F 0 (x i)) := by
  have hinj : Set.InjOn x (↑(Finset.univ : Finset (Fin (h + 1)))) := hx.injective.injOn
  set p : ℝ[X] := Lagrange.interpolate Finset.univ x (fun i => F 0 (x i)) with hp
  obtain ⟨ξ, hξ, hξ0⟩ := exists_tower_eq_zero h
    (fun i t => F i t - (derivative^[i] p).eval t) a b x hx hxm
    (by
      intro i hi t ht
      have h1 := (hF i hi t ht).sub ((derivative^[i] p).hasDerivAt t)
      rw [Function.iterate_succ_apply']
      exact h1)
    (by
      intro i
      have e : p.eval (x i) = F 0 (x i) := by
        rw [hp]; exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
      simp [e])
  refine ⟨ξ, hξ, ?_⟩
  have hdeg : p.degree < (Finset.univ : Finset (Fin (h + 1))).card :=
    Lagrange.degree_interpolate_lt _ hinj
  have hk : h < (Finset.univ : Finset (Fin (h + 1))).card := by simp
  have h2 := Lagrange.eval_iterate_derivative_eq_sum hinj hdeg hk ξ
  have h3 : ∀ i : Fin (h + 1), p.eval (x i) = F 0 (x i) := fun i => by
    rw [hp]; exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.prod_empty, mul_one, h3] at h2
  have h4 : F h ξ = (derivative^[h] p).eval ξ := by linarith [hξ0]
  rw [h4, h2, dividedDiff]

/-- An integer Vandermonde-type product is divisible by each nodal product. -/
theorem prod_erase_dvd_prod_Ioi {m : ℕ} (a : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    (∏ j ∈ Finset.univ.erase k, (a k - a j)) ∣ ∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i) := by
  classical
  set inner : Fin (m + 1) → ℤ := fun i => ∏ j ∈ Finset.Ioi i, (a j - a i) with hinner
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase k) (fun j => j < k)]
  have hS2 : (Finset.univ.erase k).filter (fun j => ¬ j < k) = Finset.Ioi k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
      not_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne h2 (Ne.symm h1)
    · intro h
      exact ⟨h.ne', h.le⟩
  have hS1 : (Finset.univ.erase k).filter (fun j => j < k) = Finset.Iio k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [hS1, hS2]
  have d1 : (∏ j ∈ Finset.Iio k, (a k - a j)) ∣ ∏ j ∈ Finset.Iio k, inner j := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact Finset.dvd_prod_of_mem (fun l => a l - a j) (Finset.mem_Ioi.mpr (Finset.mem_Iio.mp hj))
  have d2 : (∏ j ∈ Finset.Ioi k, (a k - a j)) ∣ inner k := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    exact ⟨-1, by ring⟩
  have hk : k ∉ Finset.Iio k := by simp
  have d3 : (∏ j ∈ Finset.Iio k, inner j) * inner k ∣ ∏ i, inner i := by
    rw [mul_comm, ← Finset.prod_insert hk]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  exact (mul_dvd_mul d1 d2).trans d3

/-- Integrality of divided differences of data with common denominator `D`. -/
theorem dividedDiff_mul_eq_int {h : ℕ} (x y : Fin (h + 1) → ℝ) (D : ℕ) (hD : 0 < D)
    (hxi : ∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) (hyi : ∀ i, ∃ n : ℤ, (D : ℝ) * y i = n)
    (hx : Function.Injective x) :
    ∃ z : ℤ, dividedDiff x y *
      ((D : ℝ) * ∏ i, ∏ j ∈ Finset.Ioi i, ((D : ℝ) * (x j - x i))) = z := by
  classical
  choose a ha using hxi
  choose c hc using hyi
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hdvd := prod_erase_dvd_prod_Ioi a
  choose w hw using hdvd
  have hV : (∏ i, ∏ j ∈ Finset.Ioi i, ((D : ℝ) * (x j - x i)))
      = ((∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i) : ℤ) : ℝ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← ha, ← ha]; ring
  refine ⟨∑ k, c k * w k * (D : ℤ) ^ h, ?_⟩
  rw [dividedDiff, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hne : (∏ j ∈ Finset.univ.erase k, (x k - x j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun e => (Finset.ne_of_mem_erase hj) (hx e).symm
  have hcard : (Finset.univ.erase k : Finset (Fin (h + 1))).card = h := by
    simp [Finset.card_erase_of_mem]
  have hconst : (D : ℝ) ^ h = ∏ _j ∈ (Finset.univ.erase k : Finset (Fin (h + 1))), (D : ℝ) := by
    rw [Finset.prod_const, hcard]
  have hprod : (∏ j ∈ Finset.univ.erase k, ((a k : ℝ) - (a j : ℝ)))
      = (D : ℝ) ^ h * ∏ j ∈ Finset.univ.erase k, (x k - x j) := by
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ha, ← ha]; ring
  rw [hV, hw k]
  push_cast
  rw [hprod, ← hc k]
  field_simp

theorem prod_Ioi_ne_zero {h : ℕ} (x : Fin (h + 1) → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hx : Function.Injective x) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (D * (x j - x i))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact mul_ne_zero hD (sub_ne_zero.mpr fun e => (Finset.mem_Ioi.mp hj).ne' (hx e))

theorem sum_card_Ioi (h : ℕ) :
    ∑ i : Fin (h + 1), (Finset.Ioi i).card = h * (h + 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => h + 1 - 1 - i) (h + 1)]
  have h1 : ∑ i ∈ Finset.range (h + 1), (h + 1 - 1 - i) = ∑ i ∈ Finset.range (h + 1), i := by
    exact Finset.sum_range_reflect (fun i => i) (h + 1)
  rw [h1, Finset.sum_range_id]
  simp [Nat.mul_comm]

/-- A nonzero divided difference of data with common denominator `D` is not too small. -/
theorem one_le_abs_dividedDiff_mul {h : ℕ} (x y : Fin (h + 1) → ℝ) (D : ℕ) (hD : 0 < D)
    (hxi : ∀ i, ∃ n : ℤ, (D : ℝ) * x i = n) (hyi : ∀ i, ∃ n : ℤ, (D : ℝ) * y i = n)
    (hx : Function.Injective x) (Λ : ℝ) (hΛ : 1 / (D : ℝ) ≤ Λ)
    (hxΛ : ∀ i j, |x i - x j| ≤ Λ) (hne : dividedDiff x y ≠ 0) :
    1 ≤ |dividedDiff x y| * ((D : ℝ) * ((D : ℝ) * Λ) ^ (h * (h + 1) / 2)) := by
  obtain ⟨z, hz⟩ := dividedDiff_mul_eq_int x y D hD hxi hyi hx
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDΛ : 1 ≤ (D : ℝ) * Λ := by
    have := mul_le_mul_of_nonneg_left hΛ hD0.le
    rwa [mul_one_div_cancel hD0.ne'] at this
  have hV0 := prod_Ioi_ne_zero x (D : ℝ) hD0.ne' hx
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hz
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact hne h1
    · exact (mul_ne_zero hD0.ne' hV0) h1
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz0
  rw [← hz, abs_mul, abs_mul, abs_of_pos hD0] at hz1
  refine hz1.trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD0.le) (abs_nonneg _)
  rw [Finset.abs_prod, ← sum_card_Ioi h, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [Finset.abs_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  rw [abs_mul, abs_of_pos hD0]
  exact mul_le_mul_of_nonneg_left (hxΛ j i) hD0.le

/-- Perturbation bound for divided differences at `1/D`-separated nodes. -/
theorem abs_dividedDiff_sub_le {h : ℕ} (x y y' : Fin (h + 1) → ℝ) (D ε : ℝ) (hD : 0 < D)
    (hy : ∀ i, |y i - y' i| ≤ ε) (hx : ∀ i j, i ≠ j → 1 / D ≤ |x i - x j|) :
    |dividedDiff x y - dividedDiff x y'| ≤ ((h : ℝ) + 1) * ε * D ^ h := by
  classical
  rw [dividedDiff_sub, dividedDiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin (h + 1),
      |(y i - y' i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)| ≤ ε * D ^ h := by
    intro i
    have hcard : (Finset.univ.erase i : Finset (Fin (h + 1))).card = h := by
      simp [Finset.card_erase_of_mem]
    have hlow : (1 / D) ^ h ≤ |∏ j ∈ Finset.univ.erase i, (x i - x j)| := by
      have hconst : (1 / D) ^ h = ∏ _j ∈ (Finset.univ.erase i : Finset (Fin (h + 1))), (1 / D) := by
        rw [Finset.prod_const, hcard]
      rw [Finset.abs_prod, hconst]
      refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
      exact hx i j (Finset.ne_of_mem_erase hj).symm
    have hpos : 0 < (1 / D) ^ h := by positivity
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hy i)
    rw [abs_div]
    calc |y i - y' i| / |∏ j ∈ Finset.univ.erase i, (x i - x j)|
        ≤ ε / (1 / D) ^ h := div_le_div₀ hε (hy i) hpos hlow
      _ = ε * D ^ h := by
        rw [one_div, inv_pow, div_inv_eq_mul]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

end FueterPolya

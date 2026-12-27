import FueterPolya.Analysis.DividedDiff

/-!
# Sparse sets of natural numbers

A set of natural numbers is sparse when its counting function has a power saving.  Integer
points on a curve whose derivative of some order is small and nonvanishing form a sparse set.
-/

namespace FueterPolya

open Finset

noncomputable section

/-- The number of elements of `S` up to `N` is `O(N ^ (1 - κ))` for some `κ > 0`. -/
def SparseSet (S : Set ℕ) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ (N : ℕ) (T : Finset ℕ), (∀ t ∈ T, t ∈ S ∧ t ≤ N) →
    (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ)

theorem SparseSet.mono {S S' : Set ℕ} (h : S ⊆ S') (hS : SparseSet S') : SparseSet S := by
  obtain ⟨C, κ, hκ, hC⟩ := hS
  exact ⟨C, κ, hκ, fun N T hT => hC N T fun t ht => ⟨h (hT t ht).1, (hT t ht).2⟩⟩

theorem SparseSet.of_finite {S : Set ℕ} (hS : S.Finite) : SparseSet S := by
  refine ⟨hS.toFinset.card, 1, one_pos, fun N T hT => ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  have : T ⊆ hS.toFinset := fun t ht => hS.mem_toFinset.mpr (hT t ht).1
  exact_mod_cast Finset.card_le_card this

theorem SparseSet.union {S S' : Set ℕ} (hS : SparseSet S) (hS' : SparseSet S') :
    SparseSet (S ∪ S') := by
  classical
  obtain ⟨C, κ, hκ, hC⟩ := hS
  obtain ⟨C', κ', hκ', hC'⟩ := hS'
  have hC0 : 0 ≤ C := by
    have := hC 0 ∅ (by simp)
    simpa using this
  have hC0' : 0 ≤ C' := by
    have := hC' 0 ∅ (by simp)
    simpa using this
  refine ⟨C + C', min κ κ', lt_min hκ hκ', fun N T hT => ?_⟩
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h1 := hC N (T.filter (· ∈ S)) (fun t ht => by
    rw [Finset.mem_filter] at ht
    exact ⟨ht.2, (hT t ht.1).2⟩)
  have h2 := hC' N (T.filter (· ∈ S')) (fun t ht => by
    rw [Finset.mem_filter] at ht
    exact ⟨ht.2, (hT t ht.1).2⟩)
  have hsub : T ⊆ T.filter (· ∈ S) ∪ T.filter (· ∈ S') := by
    intro t ht
    rcases (hT t ht).1 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
  have hcard : (T.card : ℝ) ≤ ((T.filter (· ∈ S)).card : ℝ) + ((T.filter (· ∈ S')).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have e1 : ((N : ℝ) + 1) ^ (1 - κ) ≤ ((N : ℝ) + 1) ^ (1 - min κ κ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left κ κ'])
  have e2 : ((N : ℝ) + 1) ^ (1 - κ') ≤ ((N : ℝ) + 1) ^ (1 - min κ κ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right κ κ'])
  have := mul_le_mul_of_nonneg_left e1 hC0
  have := mul_le_mul_of_nonneg_left e2 hC0'
  linarith

theorem SparseSet.empty : SparseSet (∅ : Set ℕ) := SparseSet.of_finite Set.finite_empty

theorem SparseSet.biUnion {ι : Type*} (s : Finset ι) (f : ι → Set ℕ)
    (h : ∀ i ∈ s, SparseSet (f i)) : SparseSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SparseSet.empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem SparseSet.iUnion {ι : Type*} [Finite ι] (f : ι → Set ℕ) (h : ∀ i, SparseSet (f i)) :
    SparseSet (⋃ i, f i) := by
  cases nonempty_fintype ι
  have := SparseSet.biUnion (Finset.univ : Finset ι) f fun i _ => h i
  simpa using this

/-- Integer nodes at which a derivative tower takes integer values cannot cluster when the top
level of the tower is small and does not vanish. -/
theorem tower_gap (Ξ : ℕ → ℝ → ℝ) (h : ℕ) (hh : 1 ≤ h) (t1 C : ℝ) (ht1 : 0 ≤ t1)
    (hd : ∀ i < h, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (hne : ∀ t > t1, Ξ h t ≠ 0) (hb : ∀ t > t1, |Ξ h t| * t ≤ C)
    (x : Fin (h + 1) → ℕ) (hx : StrictMono x) (hx0 : t1 < x 0)
    (hint : ∀ i, ∃ z : ℤ, Ξ 0 (x i) = z) :
    (x 0 : ℝ) ≤ C * ((x (Fin.last h) : ℝ) - x 0) ^ (h * (h + 1) / 2) := by
  set xr : Fin (h + 1) → ℝ := fun i => (x i : ℝ) with hxr
  have hxr_mono : StrictMono xr := fun i j hij => by
    simp only [hxr]
    exact_mod_cast hx hij
  have hmem : ∀ i, xr i ∈ Set.Icc (xr 0) (xr (Fin.last h)) := fun i =>
    ⟨hxr_mono.monotone (Fin.zero_le i), hxr_mono.monotone (Fin.le_last i)⟩
  obtain ⟨τ, hτ, hτe⟩ := exists_eq_factorial_mul_dividedDiff Ξ (xr 0) (xr (Fin.last h)) xr
    hxr_mono hmem (fun i hi t ht => hd i hi t (lt_of_lt_of_le hx0 ht.1))
  have hτ1 : t1 < τ := lt_of_lt_of_le hx0 hτ.1
  have hτ0 : 0 < τ := lt_of_le_of_lt ht1 hτ1
  have hdd : dividedDiff xr (fun i => Ξ 0 (xr i)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hτe
    exact hne τ hτ1 hτe
  have hΛ1 : (1 : ℝ) ≤ xr (Fin.last h) - xr 0 := by
    have h1 : x 0 < x (Fin.last h) := hx (by
      rw [Fin.lt_def]; simp; omega)
    have h2 : (x 0 : ℝ) + 1 ≤ x (Fin.last h) := by exact_mod_cast h1
    simp only [hxr]
    linarith
  have key := one_le_abs_dividedDiff_mul xr (fun i => Ξ 0 (xr i)) 1 one_pos
    (fun i => ⟨x i, by simp [hxr]⟩)
    (fun i => by
      obtain ⟨z, hz⟩ := hint i
      exact ⟨z, by simp [hxr, hz]⟩)
    hxr_mono.injective (xr (Fin.last h) - xr 0) (by simpa using hΛ1)
    (fun i j => by
      rw [abs_le]
      constructor <;> linarith [(hmem i).1, (hmem i).2, (hmem j).1, (hmem j).2]) hdd
  simp only [Nat.cast_one, one_mul] at key
  set Λm : ℝ := (xr (Fin.last h) - xr 0) ^ (h * (h + 1) / 2) with hΛm
  have hΛm0 : 0 ≤ Λm := pow_nonneg (by linarith) _
  have hfac : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have habs : |dividedDiff xr (fun i => Ξ 0 (xr i))| ≤ |Ξ h τ| := by
    rw [hτe, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hfac)]
    exact le_mul_of_one_le_left (abs_nonneg _) hfac
  have h1 : 1 ≤ |Ξ h τ| * Λm := key.trans (mul_le_mul_of_nonneg_right habs hΛm0)
  have h2 := hb τ hτ1
  calc (x 0 : ℝ) = xr 0 := rfl
    _ ≤ τ := hτ.1
    _ = τ * 1 := (mul_one τ).symm
    _ ≤ τ * (|Ξ h τ| * Λm) := mul_le_mul_of_nonneg_left h1 hτ0.le
    _ = (|Ξ h τ| * τ) * Λm := by ring
    _ ≤ C * Λm := mul_le_mul_of_nonneg_right h2 hΛm0

/-- **Sparsity of integer points.**  If level `h ≥ 1` of a derivative tower does not vanish
and is `O(1 / t)`, then the natural numbers at which the bottom level is an integer form a
sparse set. -/
theorem sparse_of_tower (Ξ : ℕ → ℝ → ℝ) (h : ℕ) (hh : 1 ≤ h) (t1 C : ℝ)
    (hd : ∀ i < h, ∀ t > t1, HasDerivAt (Ξ i) (Ξ (i + 1) t) t)
    (hne : ∀ t > t1, Ξ h t ≠ 0) (hb : ∀ t > t1, |Ξ h t| * t ≤ C) :
    SparseSet {n : ℕ | ∃ z : ℤ, Ξ 0 n = z} := by
  classical
  set m : ℕ := h * (h + 1) / 2 with hm
  have hm1 : 1 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set T0 : ℝ := max t1 0 with hT0
  set c : ℝ := max C 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  set κ : ℝ := (2 * (m : ℝ))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκ, inv_le_comm₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    norm_num
    linarith
  refine ⟨T0 + 2 + h * c + h, κ, hκ0, fun N T hT => ?_⟩
  set u : ℝ := (N : ℝ) + 1 with hu
  have hu1 : 1 ≤ u := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  set w : ℝ := u ^ κ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hu1 hκ0.le
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  have hwm : w ^ m = u ^ (1 / 2 : ℝ) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    rw [hκ]
    field_simp
  set Y : ℝ := max T0 (u ^ (1 / 2 : ℝ)) with hY
  set Λ : ℝ := w / c with hΛ
  have hΛ0 : 0 < Λ := div_pos hw0 hc0
  have hcΛ : c * Λ ^ m ≤ Y := by
    have h1 : c ≤ c ^ m := le_self_pow₀ hc1 (by omega)
    have h2 : c * Λ ^ m = w ^ m * (c / c ^ m) := by
      rw [hΛ, div_pow]
      field_simp
    have h3 : c / c ^ m ≤ 1 := (div_le_one (by positivity)).mpr h1
    rw [h2, hwm]
    calc u ^ (1 / 2 : ℝ) * (c / c ^ m) ≤ u ^ (1 / 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = u ^ (1 / 2 : ℝ) := mul_one _
      _ ≤ Y := le_max_right _ _
  -- the elements below the threshold
  set Tlow := T.filter (fun n : ℕ => (n : ℝ) ≤ Y) with hTlow
  set Thigh := T.filter (fun n : ℕ => Y < (n : ℝ)) with hThigh
  have hY0 : 0 ≤ Y := le_trans (le_max_right t1 0) (le_max_left _ _)
  have hlow : (Tlow.card : ℝ) ≤ Y + 1 := by
    have hsub : Tlow ⊆ Finset.range (⌊Y⌋₊ + 1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor hn.2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ Y + 1 := by
      push_cast
      linarith [Nat.floor_le hY0]
    exact le_trans (by exact_mod_cast h1) h2
  -- the cells
  set f : ℕ → ℕ := fun n => ⌊(n : ℝ) / Λ⌋₊ with hf
  have hfiber : ∀ a ∈ Thigh.image f, (Thigh.filter (fun x => f x = a)).card ≤ h := by
    intro a _
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
    set x : Fin (h + 1) → ℕ := fun i => F.orderEmbOfFin hFc i with hx
    have hxmono : StrictMono x := (F.orderEmbOfFin hFc).strictMono
    have hxF : ∀ i, x i ∈ F := fun i => Finset.orderEmbOfFin_mem F hFc i
    have hxT : ∀ i, x i ∈ T ∧ Y < (x i : ℝ) ∧ f (x i) = a := by
      intro i
      have := hF (hxF i)
      rw [Finset.mem_filter, hThigh, Finset.mem_filter] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hx0 : T0 < x 0 := lt_of_le_of_lt (le_max_left _ _) (hxT 0).2.1
    have hgap := tower_gap Ξ h hh T0 C (le_max_right _ _)
      (fun i hi t ht => hd i hi t (lt_of_le_of_lt (le_max_left _ _) ht))
      (fun t ht => hne t (lt_of_le_of_lt (le_max_left _ _) ht))
      (fun t ht => hb t (lt_of_le_of_lt (le_max_left _ _) ht))
      x hxmono hx0 (fun i => (hT _ (hxT i).1).1)
    have hdiff0 : (0 : ℝ) ≤ (x (Fin.last h) : ℝ) - x 0 := by
      have : x 0 ≤ x (Fin.last h) := hxmono.monotone (Fin.zero_le _)
      have : (x 0 : ℝ) ≤ x (Fin.last h) := by exact_mod_cast this
      linarith
    have hdiff : (x (Fin.last h) : ℝ) - x 0 < Λ := by
      have e1 : f (x (Fin.last h)) = f (x 0) := by rw [(hxT _).2.2, (hxT _).2.2]
      simp only [hf] at e1
      have p1 : (0 : ℝ) ≤ (x (Fin.last h) : ℝ) / Λ := by positivity
      have p2 : (0 : ℝ) ≤ (x 0 : ℝ) / Λ := by positivity
      have q1 := Nat.lt_floor_add_one ((x (Fin.last h) : ℝ) / Λ)
      have q2 := Nat.floor_le p2
      rw [e1] at q1
      have : (x (Fin.last h) : ℝ) / Λ - (x 0 : ℝ) / Λ < 1 := by linarith
      rw [← sub_div, div_lt_one hΛ0] at this
      exact this
    have hpow : ((x (Fin.last h) : ℝ) - x 0) ^ m < Λ ^ m :=
      pow_lt_pow_left₀ hdiff hdiff0 (by omega)
    have hpow0 : (0 : ℝ) ≤ ((x (Fin.last h) : ℝ) - x 0) ^ m := pow_nonneg hdiff0 _
    have : (x 0 : ℝ) < Y := by
      calc (x 0 : ℝ) ≤ C * ((x (Fin.last h) : ℝ) - x 0) ^ m := hgap
        _ ≤ c * ((x (Fin.last h) : ℝ) - x 0) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0
        _ < c * Λ ^ m := mul_lt_mul_of_pos_left hpow hc0
        _ ≤ Y := hcΛ
    exact lt_irrefl _ (lt_trans this (hxT 0).2.1)
  have hhigh1 := Finset.card_le_mul_card_image (f := f) Thigh h hfiber
  have himg : ((Thigh.image f).card : ℝ) ≤ c * u ^ (1 - κ) + 1 := by
    have hsub : Thigh.image f ⊆ Finset.range (⌊(N : ℝ) / Λ⌋₊ + 1) := by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      rw [hThigh, Finset.mem_filter] at hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      have : (n : ℝ) ≤ N := by exact_mod_cast (hT n hn.1).2
      exact div_le_div_of_nonneg_right this hΛ0.le
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : ((⌊(N : ℝ) / Λ⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) / Λ + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / Λ by positivity)]
    have h3 : (N : ℝ) / Λ ≤ c * u ^ (1 - κ) := by
      rw [Real.rpow_sub hu0, Real.rpow_one, hΛ, div_div_eq_mul_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hw0.le
      have : (N : ℝ) ≤ u := by rw [hu]; linarith
      nlinarith
    exact le_trans (by exact_mod_cast h1) (h2.trans (by linarith))
  have hsplit : T.card ≤ Tlow.card + Thigh.card := by
    have : T ⊆ Tlow ∪ Thigh := by
      intro n hn
      rcases le_or_gt (n : ℝ) Y with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hE1 : (1 : ℝ) ≤ u ^ (1 - κ) := Real.one_le_rpow hu1 (by linarith)
  have hE2 : u ^ (1 / 2 : ℝ) ≤ u ^ (1 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hYle : Y ≤ T0 + u ^ (1 / 2 : ℝ) := by
    have h0 : (0 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ T0 := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have hT00 : (0 : ℝ) ≤ T0 := le_max_right _ _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hhigh : (Thigh.card : ℝ) ≤ h * (c * u ^ (1 - κ) + 1) := by
    have : (Thigh.card : ℝ) ≤ (h : ℝ) * ((Thigh.image f).card : ℝ) := by exact_mod_cast hhigh1
    exact this.trans (mul_le_mul_of_nonneg_left himg hh0)
  have hTc : (T.card : ℝ) ≤ (Tlow.card : ℝ) + (Thigh.card : ℝ) := by exact_mod_cast hsplit
  set E : ℝ := u ^ (1 - κ) with hE
  have : (T0 + 2 + h * c + h) * E
      = T0 * E + E + E + h * (c * E) + h * E := by ring
  rw [this]
  have a1 : T0 ≤ T0 * E := le_mul_of_one_le_right hT00 hE1
  have a2 : (h : ℝ) ≤ h * E := le_mul_of_one_le_right hh0 hE1
  nlinarith

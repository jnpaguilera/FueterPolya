import FueterPolya.Affine
import FueterPolya.Odd.State

/-!
# Operations on charts and on power-saving counts

Closure properties of power-saving counts, the elementary charts (shears, swap, reflection,
unimodular linear maps), compatibility of charts with real evaluation, and the lattice
structure of the points of a chart that map to integer points.
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

/-! ### Power-saving counts -/

section PowerSaving

variable {P : Poly2} {R R₁ R₂ : Set (ℕ × ℕ)}

theorem one_le_natCast_add_one (N : ℕ) : (1 : ℝ) ≤ (N : ℝ) + 1 := by
  have := Nat.cast_nonneg (α := ℝ) N
  linarith

theorem PowerSaving.mono (h : PowerSaving P R₂) (hsub : R₁ ⊆ R₂) : PowerSaving P R₁ := by
  obtain ⟨C, κ, hκ, hb⟩ := h
  exact ⟨C, κ, hκ, fun N T hT => hb N T fun z hz => ⟨hsub (hT z hz).1, (hT z hz).2⟩⟩

/-- A power-saving count may be taken with a nonnegative constant and any smaller exponent
saving. -/
theorem PowerSaving.normalize (h : PowerSaving P R) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ κ' : ℝ, κ' ≤ κ → ∀ (N : ℕ) (T : Finset (ℕ × ℕ)),
      (∀ z ∈ T, z ∈ R ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ)) →
      (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ') := by
  obtain ⟨C, κ, hκ, hb⟩ := h
  refine ⟨max C 0, min κ 1, le_max_right _ _, lt_min hκ one_pos, min_le_right _ _,
    fun κ' hκ' N T hT => ?_⟩
  have h1 := hb N T hT
  have hpos : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - κ) :=
    Real.rpow_nonneg (by linarith [one_le_natCast_add_one N]) _
  have h2 : ((N : ℝ) + 1) ^ (1 - κ) ≤ ((N : ℝ) + 1) ^ (1 - κ') :=
    Real.rpow_le_rpow_of_exponent_le (one_le_natCast_add_one N)
      (by linarith [min_le_left κ 1])
  calc (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ) := h1
    _ ≤ max C 0 * ((N : ℝ) + 1) ^ (1 - κ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C 0 * ((N : ℝ) + 1) ^ (1 - κ') := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

theorem PowerSaving.union (h₁ : PowerSaving P R₁) (h₂ : PowerSaving P R₂) :
    PowerSaving P (R₁ ∪ R₂) := by
  classical
  obtain ⟨C₁, κ₁, -, hκ₁, -, hb₁⟩ := h₁.normalize
  obtain ⟨C₂, κ₂, -, hκ₂, -, hb₂⟩ := h₂.normalize
  refine ⟨C₁ + C₂, min κ₁ κ₂, lt_min hκ₁ hκ₂, fun N T hT => ?_⟩
  have e1 := hb₁ (min κ₁ κ₂) (min_le_left _ _) N (T.filter (· ∈ R₁)) (fun z hz =>
    ⟨(Finset.mem_filter.1 hz).2, (hT z (Finset.mem_filter.1 hz).1).2⟩)
  have e2 := hb₂ (min κ₁ κ₂) (min_le_right _ _) N (T.filter (¬ · ∈ R₁)) (fun z hz => by
    obtain ⟨hzT, hz1⟩ := Finset.mem_filter.1 hz
    exact ⟨(hT z hzT).1.resolve_left hz1, (hT z hzT).2⟩)
  have hcard : T.card = (T.filter (· ∈ R₁)).card + (T.filter (¬ · ∈ R₁)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hcard, add_mul]
  push_cast
  linarith

theorem PowerSaving.of_finite (hR : R.Finite) : PowerSaving P R := by
  classical
  refine ⟨(hR.toFinset.card : ℝ), 1, one_pos, fun N T hT => ?_⟩
  have hsub : T ⊆ hR.toFinset := fun z hz => hR.mem_toFinset.2 (hT z hz).1
  have := Finset.card_le_card hsub
  simp only [sub_self, Real.rpow_zero, mul_one]
  exact_mod_cast this

theorem PowerSaving.empty : PowerSaving P (∅ : Set (ℕ × ℕ)) :=
  PowerSaving.of_finite Set.finite_empty

theorem PowerSaving.biUnion {ι : Type*} (s : Finset ι) (Reg : ι → Set (ℕ × ℕ))
    (h : ∀ i ∈ s, PowerSaving P (Reg i)) : PowerSaving P (⋃ i ∈ s, Reg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PowerSaving.empty (P := P))
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An injective natural-valued polynomial takes at most `N + 1` values `≤ N` on the quadrant
lattice. -/
theorem card_le_of_eval_le (hN : NatValued P) (hI : InjOnQuadrant P) (N : ℕ)
    (T : Finset (ℕ × ℕ)) (hT : ∀ z ∈ T, eval (pt ℚ z.1 z.2) P ≤ (N : ℚ)) : T.card ≤ N + 1 := by
  choose val hval using fun z : ℕ × ℕ => hN z.1 z.2
  have h := Finset.card_le_card_of_injOn (s := T) (t := Finset.range (N + 1)) val ?_ ?_
  · simpa using h
  · intro z hz
    have h1 := hT z hz
    rw [hval z] at h1
    have h2 : val z ≤ N := by exact_mod_cast h1
    simpa using Nat.lt_succ_of_le h2
  · intro z _ z' _ hzz
    have h1 : eval (pt ℚ z.1 z.2) P = eval (pt ℚ z'.1 z'.2) P := by
      rw [hval z, hval z', hzz]
    obtain ⟨h2, h3⟩ := hI _ _ _ _ h1
    exact Prod.ext h2 h3

/-- Introduction rule: it suffices to bound the count for all large cutoffs. -/
theorem PowerSaving.of_card_le (hN : NatValued P) (hI : InjOnQuadrant P) (C κ : ℝ) (hκ : 0 < κ)
    (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, z ∈ R ∧ eval (pt ℚ z.1 z.2) P ≤ (N : ℚ)) →
      (T.card : ℝ) ≤ C * ((N : ℝ) + 1) ^ (1 - κ)) : PowerSaving P R := by
  refine ⟨max C 0 + N₀, min κ 1, lt_min hκ one_pos, fun N T hT => ?_⟩
  have hx := one_le_natCast_add_one N
  have hpos : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - κ) := Real.rpow_nonneg (by linarith) _
  have h2 : ((N : ℝ) + 1) ^ (1 - κ) ≤ ((N : ℝ) + 1) ^ (1 - min κ 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left κ 1])
  have h3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - min κ 1) :=
    Real.one_le_rpow hx (by linarith [min_le_right κ 1])
  have hN₀ : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  rw [add_mul]
  rcases le_or_gt N₀ N with hle | hlt
  · have h1 := h N hle T hT
    have h4 : C * ((N : ℝ) + 1) ^ (1 - κ) ≤ max C 0 * ((N : ℝ) + 1) ^ (1 - min κ 1) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos).trans
        (mul_le_mul_of_nonneg_left h2 hC)
    have h5 : (0 : ℝ) ≤ (N₀ : ℝ) * ((N : ℝ) + 1) ^ (1 - min κ 1) :=
      mul_nonneg hN₀ (by linarith)
    linarith
  · have h1 : T.card ≤ N + 1 := card_le_of_eval_le hN hI N T fun z hz => (hT z hz).2
    have h1' : (T.card : ℝ) ≤ (N₀ : ℝ) := by
      have : T.card ≤ N₀ := by omega
      exact_mod_cast this
    have h4 : (N₀ : ℝ) ≤ (N₀ : ℝ) * ((N : ℝ) + 1) ^ (1 - min κ 1) :=
      le_mul_of_one_le_right hN₀ h3
    have h5 : (0 : ℝ) ≤ max C 0 * ((N : ℝ) + 1) ^ (1 - min κ 1) :=
      mul_nonneg hC (by linarith)
    linarith

/-- Introduction rule: an integer-valued function that is injective on the region and whose
absolute value is bounded by a power of the cutoff with exponent less than one. -/
theorem PowerSaving.of_int_bound (f : ℕ × ℕ → ℤ) (hf : Set.InjOn f R) (C κ : ℝ) (hκ : 0 < κ)
    (h : ∀ (N : ℕ) (z : ℕ × ℕ), z ∈ R → eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) →
      |(f z : ℝ)| ≤ C * ((N : ℝ) + 1) ^ (1 - κ)) : PowerSaving P R := by
  classical
  refine ⟨2 * max C 0 + 1, min κ 1, lt_min hκ one_pos, fun N T hT => ?_⟩
  have hx := one_le_natCast_add_one N
  have hpos : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - κ) := Real.rpow_nonneg (by linarith) _
  have h2 : ((N : ℝ) + 1) ^ (1 - κ) ≤ ((N : ℝ) + 1) ^ (1 - min κ 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left κ 1])
  have h3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 - min κ 1) :=
    Real.one_le_rpow hx (by linarith [min_le_right κ 1])
  have hC : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  set B : ℝ := max C 0 * ((N : ℝ) + 1) ^ (1 - min κ 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg hC (by linarith)
  have hfB : ∀ z ∈ T, |(f z : ℝ)| ≤ B := fun z hz =>
    (h N z (hT z hz).1 (hT z hz).2).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpos).trans
        (mul_le_mul_of_nonneg_left h2 hC))
  set M : ℤ := ⌊B⌋ with hM
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 hB0
  have hMB : (M : ℝ) ≤ B := Int.floor_le B
  have himg : T.image f ⊆ Finset.Icc (-M) M := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    have h1 := abs_le.1 (hfB z hz)
    rw [Finset.mem_Icc]
    constructor
    · have : -f z ≤ M := Int.le_floor.2 (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.2 h1.2
  have hcard1 : T.card = (T.image f).card :=
    (Finset.card_image_of_injOn fun z hz z' hz' hzz => hf (hT z hz).1 (hT z' hz').1 hzz).symm
  have hcard2 : ((Finset.Icc (-M) M).card : ℤ) = 2 * M + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have hcard3 : (T.card : ℤ) ≤ 2 * M + 1 := by
    rw [hcard1, ← hcard2]
    exact_mod_cast Finset.card_le_card himg
  have hcard4 : (T.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hcard3
  rw [add_mul, mul_assoc, ← hB, one_mul]
  linarith

/-- Introduction rule: an integer-valued function that is injective on the region and whose
square is bounded linearly in the cutoff. -/
theorem PowerSaving.of_int_sq_bound (f : ℕ × ℕ → ℤ) (hf : Set.InjOn f R) (C : ℝ)
    (h : ∀ (N : ℕ) (z : ℕ × ℕ), z ∈ R → eval (pt ℚ z.1 z.2) P ≤ (N : ℚ) →
      (f z : ℝ) ^ 2 ≤ C * ((N : ℝ) + 1)) : PowerSaving P R := by
  refine PowerSaving.of_int_bound f hf (Real.sqrt (max C 0)) (1 / 2) (by norm_num)
    fun N z hz hzN => ?_
  have hx := one_le_natCast_add_one N
  have h1 : (f z : ℝ) ^ 2 ≤ max C 0 * ((N : ℝ) + 1) :=
    (h N z hz hzN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have h2 := Real.abs_le_sqrt h1
  rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow ((N : ℝ) + 1)] at h2
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rwa [h3]

/-- A surjective polynomial cannot have a power-saving count on the whole quadrant. -/
theorem not_surjOn_of_powerSaving (_hN : NatValued P) (_hI : InjOnQuadrant P)
    (h : PowerSaving P Set.univ) : ¬ SurjOnQuadrant P := by
  intro hS
  obtain ⟨C, κ, hκ, hb⟩ := h
  choose xs ys hxy using hS
  have key : ∀ N : ℕ, ((N : ℝ) + 1) ^ κ ≤ C := by
    intro N
    have hinj : Function.Injective (fun n : ℕ => (xs n, ys n)) := by
      intro n n' hnn
      simp only [Prod.mk.injEq] at hnn
      have h1 := hxy n
      rw [hnn.1, hnn.2, hxy n'] at h1
      exact_mod_cast h1.symm
    have h1 := hb N ((Finset.range (N + 1)).map ⟨_, hinj⟩) (by
      intro z hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hz
      refine ⟨trivial, ?_⟩
      show eval (pt ℚ (xs n) (ys n)) P ≤ N
      rw [hxy n]
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    rw [Finset.card_map, Finset.card_range] at h1
    push_cast at h1
    have hx : (0 : ℝ) < (N : ℝ) + 1 := by linarith [one_le_natCast_add_one N]
    have hxk : 0 < ((N : ℝ) + 1) ^ κ := Real.rpow_pos_of_pos hx κ
    rw [Real.rpow_sub hx, Real.rpow_one, mul_div_assoc', le_div_iff₀ hxk] at h1
    exact le_of_mul_le_mul_left (by linarith) hx
  have ht := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hNgt⟩ := (ht.eventually_gt_atTop C).exists
  have h1 := key N
  have h2 : (N : ℝ) ^ κ ≤ ((N : ℝ) + 1) ^ κ :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) hκ.le
  simp only [Function.comp_apply] at hNgt
  linarith

end PowerSaving

/-! ### Elementary charts -/

/-- The chart given by a pair of polynomials with a polynomial inverse pair. -/
def Chart.ofPair (f g : Fin 2 → Poly2) (h₁ : ∀ i, aeval f (g i) = X i)
    (h₂ : ∀ i, aeval g (f i) = X i) : Chart :=
  AlgEquiv.ofAlgHom (aeval f) (aeval g)
    (by apply MvPolynomial.algHom_ext; intro i; simp [h₁])
    (by apply MvPolynomial.algHom_ext; intro i; simp [h₂])

@[simp] theorem Chart.ofPair_apply_X (f g : Fin 2 → Poly2) (h₁ h₂) (i : Fin 2) :
    Chart.ofPair f g h₁ h₂ (X i) = f i := by
  simp [Chart.ofPair]

@[simp] theorem Chart.ofPair_symm_apply_X (f g : Fin 2 → Poly2) (h₁ h₂) (i : Fin 2) :
    (Chart.ofPair f g h₁ h₂).symm (X i) = g i := by
  simp [Chart.ofPair]

/-- The shear `(v, w) ↦ (v + c w ^ k, w)`. -/
def Chart.shear (c : ℚ) (k : ℕ) : Chart :=
  Chart.ofPair ![X 0 + C c * X 1 ^ k, X 1] ![X 0 - C c * X 1 ^ k, X 1]
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)

@[simp] theorem Chart.shear_apply_X0 (c : ℚ) (k : ℕ) :
    Chart.shear c k (X 0) = X 0 + C c * X 1 ^ k := by simp [Chart.shear]

@[simp] theorem Chart.shear_apply_X1 (c : ℚ) (k : ℕ) : Chart.shear c k (X 1) = X 1 := by
  simp [Chart.shear]

@[simp] theorem Chart.shear_symm_apply_X0 (c : ℚ) (k : ℕ) :
    (Chart.shear c k).symm (X 0) = X 0 - C c * X 1 ^ k := by simp [Chart.shear]

@[simp] theorem Chart.shear_symm_apply_X1 (c : ℚ) (k : ℕ) :
    (Chart.shear c k).symm (X 1) = X 1 := by simp [Chart.shear]

@[simp] theorem Chart.shear_toPt (c : ℚ) (k : ℕ) (a : Fin 2 → ℚ) :
    (Chart.shear c k).toPt a = ![a 0 + c * a 1 ^ k, a 1] := by
  funext i; fin_cases i <;> simp [Chart.toPt]

@[simp] theorem Chart.shear_invPt (c : ℚ) (k : ℕ) (b : Fin 2 → ℚ) :
    (Chart.shear c k).invPt b = ![b 0 - c * b 1 ^ k, b 1] := by
  funext i; fin_cases i <;> simp [Chart.invPt]

/-- The swap `(v, w) ↦ (w, v)`. -/
def Chart.swap : Chart :=
  Chart.ofPair ![X 1, X 0] ![X 1, X 0]
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)

@[simp] theorem Chart.swap_apply_X0 : Chart.swap (X 0) = X 1 := by simp [Chart.swap]

@[simp] theorem Chart.swap_apply_X1 : Chart.swap (X 1) = X 0 := by simp [Chart.swap]

@[simp] theorem Chart.swap_symm_apply_X0 : Chart.swap.symm (X 0) = X 1 := by simp [Chart.swap]

@[simp] theorem Chart.swap_symm_apply_X1 : Chart.swap.symm (X 1) = X 0 := by simp [Chart.swap]

@[simp] theorem Chart.swap_toPt (a : Fin 2 → ℚ) : Chart.swap.toPt a = ![a 1, a 0] := by
  funext i; fin_cases i <;> simp [Chart.toPt]

@[simp] theorem Chart.swap_invPt (b : Fin 2 → ℚ) : Chart.swap.invPt b = ![b 1, b 0] := by
  funext i; fin_cases i <;> simp [Chart.invPt]

/-- The reflection `(v, w) ↦ (-v, w)`. -/
def Chart.reflect : Chart :=
  Chart.ofPair ![-X 0, X 1] ![-X 0, X 1]
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)

@[simp] theorem Chart.reflect_apply_X0 : Chart.reflect (X 0) = -X 0 := by simp [Chart.reflect]

@[simp] theorem Chart.reflect_apply_X1 : Chart.reflect (X 1) = X 1 := by simp [Chart.reflect]

@[simp] theorem Chart.reflect_symm_apply_X0 : Chart.reflect.symm (X 0) = -X 0 := by
  simp [Chart.reflect]

@[simp] theorem Chart.reflect_symm_apply_X1 : Chart.reflect.symm (X 1) = X 1 := by
  simp [Chart.reflect]

@[simp] theorem Chart.reflect_toPt (a : Fin 2 → ℚ) : Chart.reflect.toPt a = ![-a 0, a 1] := by
  funext i; fin_cases i <;> simp [Chart.toPt]

@[simp] theorem Chart.reflect_invPt (b : Fin 2 → ℚ) :
    Chart.reflect.invPt b = ![-b 0, b 1] := by
  funext i; fin_cases i <;> simp [Chart.invPt]

theorem linear_chart_aux (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((a : ℚ) * d - b * c) * ((a : ℚ) * d - b * c) = 1 := by
  have h' : (a * d - b * c) * (a * d - b * c) = 1 := by
    rcases h with h | h <;> rw [h] <;> norm_num
  exact_mod_cast h'

/-- The unimodular linear map `(v, w) ↦ (a v + b w, c v + d w)`. -/
def Chart.linear (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1) : Chart :=
  Chart.ofPair ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (d : ℚ) * X 1]
    ![C ((((a : ℚ) * d - b * c) * d)) * X 0 - C ((((a : ℚ) * d - b * c) * b)) * X 1,
      C ((((a : ℚ) * d - b * c) * a)) * X 1 - C ((((a : ℚ) * d - b * c) * c)) * X 0]
    (by
      have hδ := linear_chart_aux a b c d h
      intro i
      fin_cases i
      · have e : (((a : ℚ) * d - b * c) * d) * a - (((a : ℚ) * d - b * c) * b) * c = 1 := by
          linear_combination hδ
        have e' := congrArg (fun r : ℚ => (C r : Poly2) * X 0) e
        simp only [C_sub, C_mul, C_1, one_mul] at e'
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, aeval_C, aeval_X,
          Matrix.cons_val_one, algebraMap_eq]
        linear_combination e'
      · have e : (((a : ℚ) * d - b * c) * a) * d - (((a : ℚ) * d - b * c) * c) * b = 1 := by
          linear_combination hδ
        have e' := congrArg (fun r : ℚ => (C r : Poly2) * X 1) e
        simp only [C_sub, C_mul, C_1, one_mul] at e'
        simp only [Fin.mk_one, Matrix.cons_val_zero, map_sub, map_mul, aeval_C, aeval_X,
          Matrix.cons_val_one, algebraMap_eq]
        linear_combination e')
    (by
      have hδ := linear_chart_aux a b c d h
      intro i
      fin_cases i
      · have e : (a : ℚ) * (((a : ℚ) * d - b * c) * d) - b * (((a : ℚ) * d - b * c) * c) = 1 := by
          linear_combination hδ
        have e' := congrArg (fun r : ℚ => (C r : Poly2) * X 0) e
        simp only [C_sub, C_mul, C_1, one_mul] at e'
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_add, map_mul, aeval_C, aeval_X,
          Matrix.cons_val_one, algebraMap_eq, C_sub]
        linear_combination e'
      · have e : (d : ℚ) * (((a : ℚ) * d - b * c) * a) - c * (((a : ℚ) * d - b * c) * b) = 1 := by
          linear_combination hδ
        have e' := congrArg (fun r : ℚ => (C r : Poly2) * X 1) e
        simp only [C_sub, C_mul, C_1, one_mul] at e'
        simp only [Fin.mk_one, Matrix.cons_val_zero, map_add, map_mul, aeval_C, aeval_X,
          Matrix.cons_val_one, algebraMap_eq, C_sub]
        linear_combination e')

section Linear

variable (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1)

@[simp] theorem Chart.linear_apply_X0 :
    Chart.linear a b c d h (X 0) = C (a : ℚ) * X 0 + C (b : ℚ) * X 1 := by
  simp [Chart.linear]

@[simp] theorem Chart.linear_apply_X1 :
    Chart.linear a b c d h (X 1) = C (c : ℚ) * X 0 + C (d : ℚ) * X 1 := by
  simp [Chart.linear]

@[simp] theorem Chart.linear_symm_apply_X0 :
    (Chart.linear a b c d h).symm (X 0)
      = C ((((a : ℚ) * d - b * c) * d)) * X 0 - C ((((a : ℚ) * d - b * c) * b)) * X 1 := by
  simp [Chart.linear]

@[simp] theorem Chart.linear_symm_apply_X1 :
    (Chart.linear a b c d h).symm (X 1)
      = C ((((a : ℚ) * d - b * c) * a)) * X 1 - C ((((a : ℚ) * d - b * c) * c)) * X 0 := by
  simp [Chart.linear]

@[simp] theorem Chart.linear_toPt (v : Fin 2 → ℚ) :
    (Chart.linear a b c d h).toPt v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  funext i; fin_cases i <;> simp [Chart.toPt]

@[simp] theorem Chart.linear_invPt (v : Fin 2 → ℚ) :
    (Chart.linear a b c d h).invPt v
      = ![((a : ℚ) * d - b * c) * d * v 0 - ((a : ℚ) * d - b * c) * b * v 1,
          ((a : ℚ) * d - b * c) * a * v 1 - ((a : ℚ) * d - b * c) * c * v 0] := by
  funext i; fin_cases i <;> simp [Chart.invPt]

/-- The inverse of a unimodular linear chart maps integer points to integer points. -/
theorem Chart.linear_invPt_int (v : Fin 2 → ℤ) (i : Fin 2) :
    ∃ n : ℤ, (Chart.linear a b c d h).invPt (fun k => (v k : ℚ)) i = n := by
  fin_cases i
  · exact ⟨(a * d - b * c) * d * v 0 - (a * d - b * c) * b * v 1, by simp⟩
  · exact ⟨(a * d - b * c) * a * v 1 - (a * d - b * c) * c * v 0, by simp⟩

end Linear

/-! ### Composition of charts -/

theorem Chart.trans_toPt (e₁ e₂ : Chart) (a : Fin 2 → ℚ) :
    Chart.toPt (e₁.trans e₂) a = e₁.toPt (e₂.toPt a) := by
  funext i
  simp only [Chart.toPt, AlgEquiv.trans_apply]
  rw [Chart.eval_apply]

theorem Chart.trans_invPt (e₁ e₂ : Chart) (b : Fin 2 → ℚ) :
    Chart.invPt (e₁.trans e₂) b = e₂.invPt (e₁.invPt b) := by
  funext i
  simp only [Chart.invPt, AlgEquiv.symm_trans_apply]
  rw [Chart.eval_symm_apply]

theorem Chart.trans_coord (e₁ e₂ : Chart) (z : ℕ × ℕ) :
    Chart.coord (e₁.trans e₂) z = e₂.invPt (e₁.coord z) :=
  Chart.trans_invPt e₁ e₂ _

theorem Chart.toPt_coord (e : Chart) (z : ℕ × ℕ) : e.toPt (e.coord z) = pt ℚ z.1 z.2 :=
  Chart.toPt_invPt e _

theorem Chart.coord_injective (e : Chart) : Function.Injective e.coord := by
  intro z z' hzz
  have h := congrArg e.toPt hzz
  rw [Chart.toPt_coord, Chart.toPt_coord] at h
  obtain ⟨h1, h2⟩ := pt_injective h
  exact Prod.ext h1 h2

/-! ### Real evaluation -/

theorem evalR_apply (e : Chart) (F : Poly2) (v w : ℝ) :
    evalR (e F) v w = evalR F (evalR (e (X 0)) v w) (evalR (e (X 1)) v w) := by
  have h : (aeval ![v, w] : Poly2 →ₐ[ℚ] ℝ).comp (e : Poly2 →ₐ[ℚ] Poly2)
      = aeval ![evalR (e (X 0)) v w, evalR (e (X 1)) v w] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [evalR]
  exact DFunLike.congr_fun h F

/-- Real evaluation at a rational point is the cast of rational evaluation. -/
theorem cast_eval (F : Poly2) (a : Fin 2 → ℚ) :
    ((eval a F : ℚ) : ℝ) = evalR F (a 0) (a 1) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [evalR]
  | add p q hp hq =>
    simp only [evalR, map_add] at hp hq ⊢
    rw [← hp, ← hq]
    push_cast
    rfl
  | mul_X p i hp =>
    simp only [evalR, map_mul, eval_X, aeval_X] at hp ⊢
    rw [← hp]
    push_cast
    fin_cases i <;> simp

theorem cast_eval_pair (F : Poly2) (a b : ℚ) :
    ((eval ![a, b] F : ℚ) : ℝ) = evalR F (a : ℝ) (b : ℝ) := by
  simpa using cast_eval F ![a, b]

/-- Real evaluation of the chart map at a rational point. -/
theorem Chart.cast_toPt (e : Chart) (a : Fin 2 → ℚ) (i : Fin 2) :
    ((e.toPt a i : ℚ) : ℝ) = evalR (e (X i)) (a 0) (a 1) :=
  cast_eval _ a

/-! ### Integer points of a chart -/

/-- Values of an integer polynomial at congruent integer points are congruent. -/
theorem int_dvd_eval_sub (Pz : MvPolynomial (Fin 2) ℤ) (m : ℤ) (b b' : Fin 2 → ℤ)
    (h : ∀ i, m ∣ b' i - b i) : m ∣ eval b' Pz - eval b Pz := by
  induction Pz using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval b' (p + q) - eval b (p + q)
        = (eval b' p - eval b p) + (eval b' q - eval b q) := by
      simp only [map_add]; ring
    rw [e]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have e : eval b' (p * X i) - eval b (p * X i)
        = (eval b' p - eval b p) * b' i + eval b p * (b' i - b i) := by
      simp only [map_mul, eval_X]; ring
    rw [e]
    exact dvd_add (hp.mul_right _) ((h i).mul_left _)

/-- A positive integer multiple of a rational polynomial is given at integer points by an
integer polynomial. -/
theorem exists_int_eval (G : Poly2) :
    ∃ (D : ℕ) (Pz : MvPolynomial (Fin 2) ℤ), 0 < D ∧ ∀ b : Fin 2 → ℤ,
      (D : ℚ) * eval (fun i => (b i : ℚ)) G = ((eval b Pz : ℤ) : ℚ) := by
  obtain ⟨D, Pz, hD, hPz⟩ := exists_int_multiple G
  refine ⟨D, Pz, hD, fun b => ?_⟩
  have h1 := congrArg (eval (fun i => (b i : ℚ))) hPz
  rw [map_mul, eval_C] at h1
  rw [← h1]
  have h2 := ringHom_eval (Int.castRingHom ℚ) b Pz
  have h3 : (Int.castRingHom ℚ) ∘ b = fun i => (b i : ℚ) := by
    funext i; simp
  rw [h3] at h2
  rw [← h2]
  rfl

/-- Values of a rational polynomial at integer points have bounded denominators. -/
theorem exists_den_eval (G : Poly2) :
    ∃ D : ℕ, 0 < D ∧ ∀ b : Fin 2 → ℤ, ∃ n : ℤ,
      (D : ℚ) * eval (fun i => (b i : ℚ)) G = n := by
  obtain ⟨D, Pz, hD, h⟩ := exists_int_eval G
  exact ⟨D, hD, fun b => ⟨_, h b⟩⟩

/-- Congruence of the values of a rational polynomial on a sufficiently divisible integer
grid. -/
theorem exists_int_congr (G : Poly2) :
    ∃ D : ℕ, 0 < D ∧ ∀ (c h : Fin 2 → ℤ) (m : ℤ), ∃ t : ℤ,
      eval (fun i => ((c i + D * m * h i : ℤ) : ℚ)) G
        = eval (fun i => (c i : ℚ)) G + m * t := by
  obtain ⟨D, Pz, hD, hPz⟩ := exists_int_eval G
  refine ⟨D, hD, fun c h m => ?_⟩
  obtain ⟨t, ht⟩ : ((D : ℤ) * m) ∣ eval (fun i => c i + D * m * h i) Pz - eval c Pz :=
    int_dvd_eval_sub Pz _ c _ fun i => ⟨h i, by ring⟩
  refine ⟨t, ?_⟩
  have e1 := hPz (fun i => c i + D * m * h i)
  have e0 := hPz c
  have ht' : ((eval (fun i => c i + D * m * h i) Pz : ℤ) : ℚ)
      = ((eval c Pz : ℤ) : ℚ) + (D : ℚ) * m * t := by
    have : eval (fun i => c i + D * m * h i) Pz = eval c Pz + (D : ℤ) * m * t := by linarith
    rw [this]; push_cast; ring
  rw [← e1, ← e0] at ht'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply mul_left_cancel₀ hD'
  linarith

/-- The same congruence for a pair of polynomials with a common modulus. -/
theorem exists_int_congr_pair (G : Fin 2 → Poly2) :
    ∃ D : ℕ, 0 < D ∧ ∀ (k : Fin 2) (c h : Fin 2 → ℤ) (m : ℤ), ∃ t : ℤ,
      eval (fun i => ((c i + D * m * h i : ℤ) : ℚ)) (G k)
        = eval (fun i => (c i : ℚ)) (G k) + m * t := by
  obtain ⟨D₀, hD₀, h₀⟩ := exists_int_congr (G 0)
  obtain ⟨D₁, hD₁, h₁⟩ := exists_int_congr (G 1)
  refine ⟨D₀ * D₁, Nat.mul_pos hD₀ hD₁, fun k c h m => ?_⟩
  fin_cases k
  · obtain ⟨t, ht⟩ := h₀ c h (D₁ * m)
    refine ⟨D₁ * t, ?_⟩
    have e : (fun i => ((c i + (D₀ * D₁ : ℕ) * m * h i : ℤ) : ℚ))
        = fun i => ((c i + D₀ * (D₁ * m) * h i : ℤ) : ℚ) := by
      funext i; push_cast; ring
    show eval (fun i => ((c i + (D₀ * D₁ : ℕ) * m * h i : ℤ) : ℚ)) (G 0) = _
    rw [e, ht]
    push_cast
    ring
  · obtain ⟨t, ht⟩ := h₁ c h (D₀ * m)
    refine ⟨D₀ * t, ?_⟩
    have e : (fun i => ((c i + (D₀ * D₁ : ℕ) * m * h i : ℤ) : ℚ))
        = fun i => ((c i + D₁ * (D₀ * m) * h i : ℤ) : ℚ) := by
      funext i; push_cast; ring
    show eval (fun i => ((c i + (D₀ * D₁ : ℕ) * m * h i : ℤ) : ℚ)) (G 1) = _
    rw [e, ht]
    push_cast
    ring

/-- Chart coordinates of integer points have bounded denominators. -/
theorem Chart.exists_den_invPt (e : Chart) :
    ∃ D : ℕ, 0 < D ∧ ∀ (b : Fin 2 → ℤ) (i : Fin 2), ∃ n : ℤ,
      (D : ℚ) * e.invPt (fun k => (b k : ℚ)) i = n := by
  obtain ⟨D₀, hD₀, h₀⟩ := exists_den_eval (e.symm (X 0))
  obtain ⟨D₁, hD₁, h₁⟩ := exists_den_eval (e.symm (X 1))
  refine ⟨D₀ * D₁, Nat.mul_pos hD₀ hD₁, fun b i => ?_⟩
  fin_cases i
  · obtain ⟨n, hn⟩ := h₀ b
    refine ⟨D₁ * n, ?_⟩
    show ((D₀ * D₁ : ℕ) : ℚ) * eval (fun k => (b k : ℚ)) (e.symm (X 0)) = _
    push_cast
    rw [← hn]; ring
  · obtain ⟨n, hn⟩ := h₁ b
    refine ⟨D₀ * n, ?_⟩
    show ((D₀ * D₁ : ℕ) : ℚ) * eval (fun k => (b k : ℚ)) (e.symm (X 1)) = _
    push_cast
    rw [← hn]; ring

/-- Chart coordinates of lattice points of the quadrant have bounded denominators. -/
theorem Chart.exists_den_coord (e : Chart) :
    ∃ D : ℕ, 0 < D ∧ ∀ (z : ℕ × ℕ) (i : Fin 2), ∃ n : ℤ, (D : ℚ) * e.coord z i = n := by
  obtain ⟨D, hD, h⟩ := e.exists_den_invPt
  refine ⟨D, hD, fun z i => ?_⟩
  have e1 : pt ℚ z.1 z.2 = fun k => ((![(z.1 : ℤ), (z.2 : ℤ)] k : ℤ) : ℚ) := by
    funext k; fin_cases k <;> simp [pt]
  rw [Chart.coord, e1]
  exact h _ i

/-- Evaluation of a polynomial after a linear rescaling of the variables. -/
theorem eval_aeval_scale (s : ℚ) (G : Poly2) (x : Fin 2 → ℚ) :
    eval x (aeval (fun j => C s * X j) G) = eval (fun j => s * x j) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The points of a chart that map to integer points are invariant under translation by a
sublattice of the integer lattice. -/
theorem Chart.exists_lattice_period (e : Chart) :
    ∃ D : ℕ, 0 < D ∧ ∀ a : Fin 2 → ℚ, (∀ k, ∃ n : ℤ, e.toPt a k = n) →
      ∀ (i j : ℤ) (k : Fin 2), ∃ n : ℤ, e.toPt ![a 0 + D * i, a 1 + D * j] k = n := by
  obtain ⟨D₁, hD₁, hden⟩ := e.exists_den_invPt
  have hD₁' : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD₁.ne'
  obtain ⟨D, hD, hcong⟩ :=
    exists_int_congr_pair fun k => aeval (fun j => C (1 / (D₁ : ℚ)) * X j) (e (X k))
  refine ⟨D, hD, fun a ha i j k => ?_⟩
  choose b hb using ha
  have ha' : a = e.invPt (fun k => (b k : ℚ)) := by
    rw [← e.invPt_toPt a]
    congr 1
    funext k
    exact hb k
  choose c hc using hden b
  obtain ⟨t, ht⟩ := hcong k c ![i, j] D₁
  simp only [eval_aeval_scale] at ht
  have e1 : (fun l => 1 / (D₁ : ℚ) * ((c l + D * D₁ * ![i, j] l : ℤ) : ℚ))
      = ![a 0 + D * i, a 1 + D * j] := by
    have hc0 := hc 0
    have hc1 := hc 1
    rw [← ha'] at hc0 hc1
    funext l
    fin_cases l
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      push_cast
      rw [← hc0]
      field_simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      rw [← hc1]
      field_simp
  have e2 : (fun l => 1 / (D₁ : ℚ) * (c l : ℚ)) = a := by
    funext l
    have hcl := hc l
    rw [← ha'] at hcl
    rw [← hcl]
    field_simp
  rw [e1, e2] at ht
  refine ⟨b k + D₁ * t, ?_⟩
  show eval ![a 0 + D * i, a 1 + D * j] (e (X k)) = _
  rw [ht]
  push_cast
  rw [← hb k]
  rfl

end FueterPolya

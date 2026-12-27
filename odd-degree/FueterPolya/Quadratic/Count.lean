import FueterPolya.Quadratic.Setup

/-!
# Equidistribution of a quadratic pairing function modulo an odd prime

For a quadratic pairing function `F` and an odd prime `p`, the reduction of `2 F` modulo `p`
takes every value exactly `p` times on `(ℤ/p)²`.  The proof compares the numbers of points of
`{F ≤ n}` in the residue classes of `(x, y)` modulo `p` by translating.
-/

namespace FueterPolya.Quadratic

open Finset

variable {a b c d e f : ℤ} {F : ℕ → ℕ → ℕ}

/-- The bijection underlying a quadratic pairing function. -/
noncomputable def QuadPairing.equiv (h : QuadPairing a b c d e f F) : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective (fun q => F q.1 q.2)
    ⟨fun _ _ hq => Prod.ext (h.inj _ _ _ _ hq).1 (h.inj _ _ _ _ hq).2,
     fun n => let ⟨x, y, hxy⟩ := h.surj n; ⟨(x, y), hxy⟩⟩

/-- The finite set of lattice points with `F ≤ n`. -/
noncomputable def QuadPairing.pts (h : QuadPairing a b c d e f F) (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1)).map h.equiv.symm.toEmbedding

theorem QuadPairing.mem_pts (h : QuadPairing a b c d e f F) (n : ℕ) (q : ℕ × ℕ) :
    q ∈ h.pts n ↔ F q.1 q.2 ≤ n := by
  simp only [QuadPairing.pts, mem_map, mem_range, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have : F (h.equiv.symm m).1 (h.equiv.symm m).2 = m := h.equiv.apply_symm_apply m
    omega
  · intro hq
    exact ⟨F q.1 q.2, by omega, h.equiv.symm_apply_apply q⟩

theorem QuadPairing.card_pts (h : QuadPairing a b c d e f F) (n : ℕ) :
    (h.pts n).card = n + 1 := by
  simp [QuadPairing.pts]

/-- Points with `F ≤ T²` lie within distance `O(T)` of the origin. -/
theorem QuadPairing.exists_growth (h : QuadPairing a b c d e f F) :
    ∃ K : ℕ, ∀ T x y : ℕ, 1 ≤ T → F x y ≤ T ^ 2 → x + y + 1 ≤ K * T := by
  have ha := h.a_pos
  have hc := h.c_pos
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = |d| + |e| + |f| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 2 * (a + c) * (M + 2) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; nlinarith
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 4 * W + 1 by linarith)
  refine ⟨K, fun T x y hT hF => ?_⟩
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  have hT' : (1 : ℤ) ≤ T := by exact_mod_cast hT
  have hF' : (F x y : ℤ) ≤ (T : ℤ) ^ 2 := by exact_mod_cast hF
  have hform := h.form_lower x y
  have heq := h.eq x y
  set s : ℤ := (x : ℤ) + y with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : -d * x ≤ |d| * s := by
    have : -d * x ≤ |d| * x := mul_le_mul_of_nonneg_right (neg_le_abs d) hx
    have : |d| * (x : ℤ) ≤ |d| * s := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
    linarith
  have h2 : -e * y ≤ |e| * s := by
    have : -e * y ≤ |e| * y := mul_le_mul_of_nonneg_right (neg_le_abs e) hy
    have : |e| * (y : ℤ) ≤ |e| * s := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg e)
    linarith
  have h3 : -f ≤ |f| := neg_le_abs f
  have hq : a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ 2 * (T : ℤ) ^ 2 + M * s + M := by
    have : M * s = |d| * s + |e| * s + |f| * s := by rw [hM]; ring
    have : 0 ≤ |e| := abs_nonneg e
    have : 0 ≤ |d| := abs_nonneg d
    have : 0 ≤ |f| * s := mul_nonneg (abs_nonneg f) hs0
    linarith
  have hq2 : 2 * (T : ℤ) ^ 2 + M * s + M ≤ (M + 2) * ((T : ℤ) ^ 2 + s + 1) := by
    nlinarith [sq_nonneg (T : ℤ)]
  have hs2 : s ^ 2 ≤ 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by
    nlinarith [sq_nonneg ((x : ℤ) - y)]
  have hmain : s ^ 2 ≤ W * ((T : ℤ) ^ 2 + s + 1) := by
    have h5 : (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
        ≤ (a + c) * ((M + 2) * ((T : ℤ) ^ 2 + s + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : W * ((T : ℤ) ^ 2 + s + 1) = 2 * ((a + c) * ((M + 2) * ((T : ℤ) ^ 2 + s + 1))) := by
      rw [hW]; ring
    linarith
  have hsle : s ≤ 4 * W * T := by
    by_contra hcon
    push Not at hcon
    have hWT : 0 ≤ W * T := by positivity
    have hTs : (T : ℤ) ≤ s := by nlinarith
    have h6 : (T : ℤ) ^ 2 ≤ T * s := by nlinarith
    have h7 : s ≤ T * s := by nlinarith
    have h8 : 1 ≤ T * s := by nlinarith
    have h9 : W * ((T : ℤ) ^ 2 + s + 1) ≤ W * (3 * (T * s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h10 : (4 * W * T + 1) * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) hs0
    have h11 : 0 ≤ W * (T * s) := by positivity
    nlinarith
  have : ((x + y + 1 : ℕ) : ℤ) ≤ ((K * T : ℕ) : ℤ) := by
    push_cast
    rw [← hK]
    have : (4 * W + 1) * (T : ℤ) = 4 * W * T + T := by ring
    linarith
  exact_mod_cast this

/-- Translating by a bounded vector increases `F` by `O(T)` on `{F ≤ T²}`. -/
theorem QuadPairing.exists_shift_bound (h : QuadPairing a b c d e f F) (p : ℕ) :
    ∃ L : ℕ, ∀ i j T x y : ℕ, i ≤ p → j ≤ p → 1 ≤ T → F x y ≤ T ^ 2 →
      F (x + i) (y + j) ≤ T ^ 2 + L * T := by
  have ha := h.a_pos
  have hc := h.c_pos
  obtain ⟨K, hK⟩ := h.exists_growth
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = |b| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ abs_nonneg b
  have hbB : b ≤ B := hB ▸ le_abs_self b
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℤ, R1 = 2 * a + 2 * B + |d| := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℤ, R2 = 2 * B + 2 * c + |e| := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℤ, R3 = a + 2 * B + c := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = p * R1 + p * R2 + R3 * p ^ 2 := ⟨_, rfl⟩
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have he0 : 0 ≤ |e| := abs_nonneg e
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hR10 : 0 ≤ R1 := by rw [hR1]; positivity
  have hR20 : 0 ≤ R2 := by rw [hR2]; positivity
  have hR30 : 0 ≤ R3 := by rw [hR3]; positivity
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ R * K by positivity)
  refine ⟨L, fun i j T x y hi hj hT hF => ?_⟩
  have hgrow := hK T x y hT hF
  have hx : (0 : ℤ) ≤ x := by positivity
  have hy : (0 : ℤ) ≤ y := by positivity
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hi' : (i : ℤ) ≤ p := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ p := by exact_mod_cast hj
  have hF' : (F x y : ℤ) ≤ (T : ℤ) ^ 2 := by exact_mod_cast hF
  have hgrow' : (x : ℤ) + y + 1 ≤ K * T := by exact_mod_cast hgrow
  set s : ℤ := (x : ℤ) + y + 1 with hs
  have hs1 : 1 ≤ s := by linarith
  have e1 := h.eq x y
  have e2 := h.eq (x + i) (y + j)
  push_cast at e2
  have hdiff : 2 * (F (x + i) (y + j) : ℤ) - 2 * (F x y : ℤ)
      = i * (2 * a * x + 2 * b * y + d) + j * (2 * b * x + 2 * c * y + e)
        + (a * i ^ 2 + 2 * b * i * j + c * j ^ 2) := by
    rw [e1, e2]; ring
  have hby : b * y ≤ B * s := by
    have : b * y ≤ B * y := mul_le_mul_of_nonneg_right hbB hy
    have : B * (y : ℤ) ≤ B * s := mul_le_mul_of_nonneg_left (by linarith) hB0
    linarith
  have hbx : b * x ≤ B * s := by
    have : b * x ≤ B * x := mul_le_mul_of_nonneg_right hbB hx
    have : B * (x : ℤ) ≤ B * s := mul_le_mul_of_nonneg_left (by linarith) hB0
    linarith
  have hax : a * x ≤ a * s := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hcy : c * y ≤ c * s := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hds : d ≤ |d| * s := by
    have : |d| * 1 ≤ |d| * s := mul_le_mul_of_nonneg_left hs1 hd0
    have := le_abs_self d
    linarith
  have hes : e ≤ |e| * s := by
    have : |e| * 1 ≤ |e| * s := mul_le_mul_of_nonneg_left hs1 he0
    have := le_abs_self e
    linarith
  have hX1 : 2 * a * x + 2 * b * y + d ≤ R1 * s := by
    have : R1 * s = 2 * (a * s) + 2 * (B * s) + |d| * s := by rw [hR1]; ring
    linarith
  have hX2 : 2 * b * x + 2 * c * y + e ≤ R2 * s := by
    have : R2 * s = 2 * (B * s) + 2 * (c * s) + |e| * s := by rw [hR2]; ring
    linarith
  have hR1s : 0 ≤ R1 * s := by positivity
  have hR2s : 0 ≤ R2 * s := by positivity
  have t1 : i * (2 * a * x + 2 * b * y + d) ≤ p * (R1 * s) :=
    (mul_le_mul_of_nonneg_left hX1 hi0).trans (mul_le_mul_of_nonneg_right hi' hR1s)
  have t2 : j * (2 * b * x + 2 * c * y + e) ≤ p * (R2 * s) :=
    (mul_le_mul_of_nonneg_left hX2 hj0).trans (mul_le_mul_of_nonneg_right hj' hR2s)
  have hii : (i : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ hi0 hi' 2
  have hjj : (j : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ hj0 hj' 2
  have hij : (i : ℤ) * j ≤ (p : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul hi' hj' hj0 hp0
  have hij0 : (0 : ℤ) ≤ (i : ℤ) * j := by positivity
  have t3 : a * i ^ 2 + 2 * b * i * j + c * j ^ 2 ≤ R3 * (p : ℤ) ^ 2 * s := by
    have u1 : a * (i : ℤ) ^ 2 ≤ a * (p : ℤ) ^ 2 := mul_le_mul_of_nonneg_left hii ha.le
    have u2 : c * (j : ℤ) ^ 2 ≤ c * (p : ℤ) ^ 2 := mul_le_mul_of_nonneg_left hjj hc.le
    have u3 : b * ((i : ℤ) * j) ≤ B * (p : ℤ) ^ 2 :=
      (mul_le_mul_of_nonneg_right hbB hij0).trans (mul_le_mul_of_nonneg_left hij hB0)
    have u4 : R3 * (p : ℤ) ^ 2 * 1 ≤ R3 * (p : ℤ) ^ 2 * s :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    have : R3 * (p : ℤ) ^ 2 = a * (p : ℤ) ^ 2 + 2 * (B * (p : ℤ) ^ 2) + c * (p : ℤ) ^ 2 := by
      rw [hR3]; ring
    have : a * (i : ℤ) ^ 2 + 2 * b * i * j + c * (j : ℤ) ^ 2
        = a * (i : ℤ) ^ 2 + 2 * (b * ((i : ℤ) * j)) + c * (j : ℤ) ^ 2 := by ring
    linarith
  have hsum : 2 * (F (x + i) (y + j) : ℤ) - 2 * (F x y : ℤ) ≤ R * s := by
    have : R * s = p * (R1 * s) + p * (R2 * s) + R3 * (p : ℤ) ^ 2 * s := by rw [hR]; ring
    linarith
  have hRs : R * s ≤ R * (K * T) := mul_le_mul_of_nonneg_left hgrow' hR0
  have hRKT : 0 ≤ R * (K * T) := by positivity
  have : ((F (x + i) (y + j) : ℕ) : ℤ) ≤ ((T ^ 2 + L * T : ℕ) : ℤ) := by
    push_cast
    rw [← hL]
    have : R * (K * T) = R * K * T := by ring
    linarith
  exact_mod_cast this

/-- The residue class of a lattice point modulo `p`. -/
def cls (p : ℕ) (q : ℕ × ℕ) : ZMod p × ZMod p := ((q.1 : ZMod p), (q.2 : ZMod p))

/-- The number of points of `{F ≤ n}` in a residue class modulo `p`. -/
noncomputable def QuadPairing.cnt (h : QuadPairing a b c d e f F) (p n : ℕ)
    (C : ZMod p × ZMod p) : ℕ :=
  ((h.pts n).filter (fun q => cls p q = C)).card

theorem QuadPairing.sum_cnt (h : QuadPairing a b c d e f F) (p n : ℕ) [NeZero p] :
    ∑ C : ZMod p × ZMod p, h.cnt p n C = n + 1 := by
  rw [← h.card_pts n]
  exact (Finset.card_eq_sum_card_fiberwise (fun q _ => mem_univ (cls p q))).symm

theorem QuadPairing.cnt_le_shift (h : QuadPairing a b c d e f F) (p m n i j : ℕ)
    (C : ZMod p × ZMod p) (hshift : ∀ x y, F x y ≤ m → F (x + i) (y + j) ≤ n) :
    h.cnt p m C ≤ h.cnt p n (C + ((i : ZMod p), (j : ZMod p))) := by
  apply Finset.card_le_card_of_injOn (fun q => (q.1 + i, q.2 + j))
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, h.mem_pts] at hq ⊢
    refine ⟨hshift _ _ hq.1, ?_⟩
    rw [← hq.2]
    simp [cls]
  · intro q _ q' _ hqq
    simp only [Prod.mk.injEq] at hqq
    ext <;> omega

theorem QuadPairing.exists_cnt_lower (h : QuadPairing a b c d e f F) (p : ℕ) [NeZero p] :
    ∃ L : ℕ, ∀ T : ℕ, 1 ≤ T → ∀ C' : ZMod p × ZMod p,
      T ^ 2 + 1 ≤ p ^ 2 * h.cnt p (T ^ 2 + L * T) C' := by
  obtain ⟨L, hL⟩ := h.exists_shift_bound p
  refine ⟨L, fun T hT C' => ?_⟩
  have hle : ∀ C : ZMod p × ZMod p, h.cnt p (T ^ 2) C ≤ h.cnt p (T ^ 2 + L * T) C' := by
    intro C
    have hC : C' = C + ((((C'.1 - C.1).val : ℕ) : ZMod p), (((C'.2 - C.2).val : ℕ) : ZMod p)) := by
      ext <;> simp
    rw [hC]
    apply h.cnt_le_shift
    intro x y hxy
    exact hL _ _ T x y (ZMod.val_lt _).le (ZMod.val_lt _).le hT hxy
  calc T ^ 2 + 1 = ∑ C : ZMod p × ZMod p, h.cnt p (T ^ 2) C := (h.sum_cnt p _).symm
    _ ≤ ∑ _C : ZMod p × ZMod p, h.cnt p (T ^ 2 + L * T) C' := Finset.sum_le_sum fun C _ => hle C
    _ = p ^ 2 * h.cnt p (T ^ 2 + L * T) C' := by
        simp [Finset.sum_const, Fintype.card_prod, ZMod.card, sq]

/-- The reduction of the polynomial `2 F` modulo `p`. -/
def gbar (a b c d e f : ℤ) (p : ℕ) (C : ZMod p × ZMod p) : ZMod p :=
  a * C.1 ^ 2 + 2 * b * C.1 * C.2 + c * C.2 ^ 2 + d * C.1 + e * C.2 + f

theorem QuadPairing.gbar_cls (h : QuadPairing a b c d e f F) (p : ℕ) (q : ℕ × ℕ) :
    gbar a b c d e f p (cls p q) = 2 * (F q.1 q.2 : ZMod p) := by
  have := congrArg (Int.cast : ℤ → ZMod p) (h.eq q.1 q.2)
  push_cast at this
  rw [this]
  simp [gbar, cls]

theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  have hp := (Fact.out : p.Prime)
  have := Nat.le_of_dvd (by norm_num) h3
  have := hp.two_le
  omega

theorem card_residue_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p) (n : ℕ) :
    p * ((range (n + 1)).filter (fun m : ℕ => 2 * (m : ZMod p) = r)).card ≤ n + p := by
  have hp := (Fact.out : p.Prime)
  have hcard : ((range (n + 1)).filter (fun m : ℕ => 2 * (m : ZMod p) = r)).card
      ≤ (range (n / p + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hm
      simp only [coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := p) (show m ≤ n by omega)
      omega
    · intro m hm m' hm' hmm
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hm hm'
      have h1 : (m : ZMod p) = (m' : ZMod p) :=
        mul_left_cancel₀ (two_ne_zero_zmod p hp2) (hm.2.trans hm'.2.symm)
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      have h2 := Nat.div_add_mod m p
      have h3 := Nat.div_add_mod m' p
      simp only at hmm
      rw [hmm, h1] at h2
      omega
  rw [card_range] at hcard
  calc p * _ ≤ p * (n / p + 1) := Nat.mul_le_mul_left p hcard
    _ = p * (n / p) + p := by ring
    _ ≤ n + p := by have := Nat.mul_div_le n p; omega

theorem QuadPairing.fibre_le (h : QuadPairing a b c d e f F) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (r : ZMod p) :
    (univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r)).card ≤ p := by
  have hp := (Fact.out : p.Prime)
  by_contra hcon
  push Not at hcon
  set S := univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r) with hS
  obtain ⟨L, hL⟩ := h.exists_cnt_lower p
  set T : ℕ := p * L + p with hT
  have hT1 : 1 ≤ T := by have := hp.pos; omega
  set n : ℕ := T ^ 2 + L * T with hn
  set X := (h.pts n).filter (fun q => gbar a b c d e f p (cls p q) = r) with hX
  have hXsum : X.card = ∑ C ∈ S, h.cnt p n C := by
    have hmaps : Set.MapsTo (cls p) X S := by
      intro q hq
      simp only [hX, coe_filter, Set.mem_ofPred_eq] at hq
      simp only [hS, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact hq.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro C hC
    simp only [hS, mem_filter, mem_univ, true_and] at hC
    unfold QuadPairing.cnt
    congr 1
    ext q
    simp only [hX, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; exact hC⟩, h2⟩
  have hXle : X.card ≤ ((range (n + 1)).filter (fun m : ℕ => 2 * (m : ZMod p) = r)).card := by
    apply Finset.card_le_card_of_injOn (fun q => F q.1 q.2)
    · intro q hq
      simp only [hX, coe_filter, Set.mem_ofPred_eq, h.mem_pts] at hq
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, by rw [← h.gbar_cls p q]; exact hq.2⟩
    · intro q _ q' _ hqq
      exact Prod.ext (h.inj _ _ _ _ hqq).1 (h.inj _ _ _ _ hqq).2
  have h1 : S.card * (T ^ 2 + 1) ≤ p ^ 2 * X.card := by
    rw [hXsum, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun C _ => hL T hT1 C
  have h2 := card_residue_le p hp2 r n
  have h3 : p ^ 2 * X.card ≤ p * (n + p) := by
    calc p ^ 2 * X.card ≤ p ^ 2 * _ := Nat.mul_le_mul_left _ hXle
      _ = p * (p * _) := by ring
      _ ≤ p * (n + p) := Nat.mul_le_mul_left _ h2
  have h4 : (p + 1) * (T ^ 2 + 1) ≤ p * (n + p) :=
    (Nat.mul_le_mul_right _ hcon).trans (h1.trans h3)
  have h5 : T ^ 2 = p * (L * T) + p * T := by rw [sq]; nth_rewrite 1 [hT]; ring
  have h6 : p * p ≤ p * T := Nat.mul_le_mul_left _ (by omega)
  have h7 : p * (n + p) = p * T ^ 2 + p * (L * T) + p * p := by rw [hn]; ring
  have h8 : (p + 1) * (T ^ 2 + 1) = p * T ^ 2 + T ^ 2 + p + 1 := by ring
  omega

/-- Equidistribution: the reduction of `2 F` modulo an odd prime `p` takes every value
exactly `p` times. -/
theorem QuadPairing.fibre_eq (h : QuadPairing a b c d e f F) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (r : ZMod p) :
    (univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r)).card = p := by
  have hp := (Fact.out : p.Prime)
  have hle := h.fibre_le p hp2
  by_contra hne
  have hlt : (univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r)).card < p :=
    lt_of_le_of_ne (hle r) hne
  have hsum : (univ : Finset (ZMod p × ZMod p)).card
      = ∑ r' : ZMod p,
        (univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r')).card :=
    Finset.card_eq_sum_card_fiberwise (fun C _ => mem_univ (gbar a b c d e f p C))
  have hlt2 : ∑ r' : ZMod p,
      (univ.filter (fun C : ZMod p × ZMod p => gbar a b c d e f p C = r')).card
      < ∑ _r' : ZMod p, p :=
    Finset.sum_lt_sum (fun r' _ => hle r') ⟨r, mem_univ r, hlt⟩
  rw [← hsum] at hlt2
  simp [Fintype.card_prod, ZMod.card] at hlt2

end FueterPolya.Quadratic

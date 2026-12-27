import FueterPolya.Basic

/-!
# Restrictions of injective natural-valued polynomials to polynomial curves

An injective natural-valued polynomial restricted to a nonconstant polynomial curve through
quadrant lattice points has degree at least two.
-/

noncomputable section

namespace FueterPolya

open Polynomial

/-- Ring homomorphisms commute with evaluation of multivariate polynomials. -/
theorem ringHom_eval {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : σ → R) (p : MvPolynomial σ R) :
    f (MvPolynomial.eval g p) = MvPolynomial.eval (f ∘ g) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating the restriction of `P` to the curve `(A, B)`. -/
theorem eval_aeval_pair (P : MvPolynomial (Fin 2) ℚ) (A B : ℚ[X]) (q : ℚ) :
    (MvPolynomial.aeval ![A, B] P).eval q = MvPolynomial.eval ![A.eval q, B.eval q] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, eval_mul, hp, MvPolynomial.eval_X]
    fin_cases i <;> simp

/-- A positive integer multiple of a rational polynomial has integer coefficients. -/
theorem exists_int_multiple (P : MvPolynomial (Fin 2) ℚ) :
    ∃ (D : ℕ) (Pz : MvPolynomial (Fin 2) ℤ), 0 < D ∧
      MvPolynomial.map (Int.castRingHom ℚ) Pz = MvPolynomial.C (D : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, MvPolynomial.C q.num, q.den_pos, ?_⟩
    rw [MvPolynomial.map_C, ← MvPolynomial.C_mul]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨D1, P1, h1, e1⟩ := hp
    obtain ⟨D2, P2, h2, e2⟩ := hq
    refine ⟨D1 * D2, MvPolynomial.C (D2 : ℤ) * P1 + MvPolynomial.C (D1 : ℤ) * P2,
      Nat.mul_pos h1 h2, ?_⟩
    simp only [map_add, map_mul, e1, e2, Nat.cast_mul, map_natCast]
    ring
  | mul_X p i hp =>
    obtain ⟨D, Pz, h, e⟩ := hp
    refine ⟨D, Pz * MvPolynomial.X i, h, ?_⟩
    simp only [map_mul, MvPolynomial.map_X, e]
    ring

/-- Congruence of values on a sufficiently divisible grid. -/
theorem exists_grid_congr (P : MvPolynomial (Fin 2) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x0 y0 m u v : ℕ, ∃ k : ℤ,
      MvPolynomial.eval (pt ℚ (x0 + D * m * u) (y0 + D * m * v)) P
        = MvPolynomial.eval (pt ℚ x0 y0) P + m * k := by
  obtain ⟨D, Pz, hD, hPz⟩ := exists_int_multiple P
  refine ⟨D, hD, fun x0 y0 m u v => ?_⟩
  have key : ∀ x y : ℕ, (D : ℚ) * MvPolynomial.eval (pt ℚ x y) P
      = ((MvPolynomial.eval (pt ℤ x y) Pz : ℤ) : ℚ) := by
    intro x y
    have h1 := congrArg (MvPolynomial.eval (pt ℚ x y)) hPz
    rw [map_mul, MvPolynomial.eval_C] at h1
    rw [← h1]
    have h2 := ringHom_eval (Int.castRingHom ℚ) (pt ℤ x y) Pz
    have h3 : (Int.castRingHom ℚ) ∘ pt ℤ x y = pt ℚ x y := by
      funext i; fin_cases i <;> simp [pt]
    rw [h3] at h2
    rw [← h2]; rfl
  have hdvd : ((D * m : ℕ) : ℤ) ∣ MvPolynomial.eval (pt ℤ (x0 + D * m * u) (y0 + D * m * v)) Pz
      - MvPolynomial.eval (pt ℤ x0 y0) Pz := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h1 := ringHom_eval (Int.castRingHom (ZMod (D * m))) (pt ℤ x0 y0) Pz
    have h2 := ringHom_eval (Int.castRingHom (ZMod (D * m)))
      (pt ℤ (x0 + D * m * u) (y0 + D * m * v)) Pz
    have h3 : (Int.castRingHom (ZMod (D * m))) ∘ pt ℤ (x0 + D * m * u) (y0 + D * m * v)
        = (Int.castRingHom (ZMod (D * m))) ∘ pt ℤ x0 y0 := by
      have hz : ((D : ZMod (D * m)) * (m : ZMod (D * m))) = 0 := by
        have := ZMod.natCast_self (D * m)
        rwa [Nat.cast_mul] at this
      funext i; fin_cases i <;> simp [pt, hz]
    rw [h3] at h2
    have h1' : ((MvPolynomial.eval (pt ℤ x0 y0) Pz : ℤ) : ZMod (D * m)) = _ := h1
    have h2' : ((MvPolynomial.eval (pt ℤ (x0 + D * m * u) (y0 + D * m * v)) Pz : ℤ) :
        ZMod (D * m)) = _ := h2
    rw [h1', h2']
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have e1 := key (x0 + D * m * u) (y0 + D * m * v)
  have e0 := key x0 y0
  have hk' : ((MvPolynomial.eval (pt ℤ (x0 + D * m * u) (y0 + D * m * v)) Pz : ℤ) : ℚ)
      = ((MvPolynomial.eval (pt ℤ x0 y0) Pz : ℤ) : ℚ) + (D : ℚ) * m * k := by
    have : MvPolynomial.eval (pt ℤ (x0 + D * m * u) (y0 + D * m * v)) Pz
      = MvPolynomial.eval (pt ℤ x0 y0) Pz + ((D * m : ℕ) : ℤ) * k := by linarith
    rw [this]; push_cast; ring
  rw [← e1, ← e0] at hk'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply mul_left_cancel₀ hD'
  linarith

/-- If the restriction to a curve is affine and nonconstant, all but finitely many points of a
suitable grid lie on the curve. -/
theorem grid_on_curve (P : MvPolynomial (Fin 2) ℚ) (hN : NatValued P) (hI : InjOnQuadrant P)
    (A B : ℚ[X]) (N : ℕ)
    (h : ∀ t : ℕ, N ≤ t → ∃ x y : ℕ, A.eval (t : ℚ) = x ∧ B.eval (t : ℚ) = y)
    (a b : ℚ) (ha : a ≠ 0) (hR : MvPolynomial.aeval ![A, B] P = C a * X + C b) :
    ∃ x0 y0 E : ℕ, 0 < E ∧
      {p : ℕ × ℕ | ¬ ∃ t : ℕ, A.eval (t : ℚ) = ((x0 + E * p.1 : ℕ) : ℚ) ∧
        B.eval (t : ℚ) = ((y0 + E * p.2 : ℕ) : ℚ)}.Finite := by
  -- values of the restriction at large naturals
  have hval : ∀ t : ℕ, N ≤ t → ∀ x y : ℕ, A.eval (t : ℚ) = x → B.eval (t : ℚ) = y →
      MvPolynomial.eval (pt ℚ x y) P = a * t + b := by
    intro t _ x y hx hy
    have := eval_aeval_pair P A B t
    rw [hR, hx, hy] at this
    simp only [eval_add, eval_mul, eval_C, eval_X] at this
    exact this.symm
  have hnat : ∀ t : ℕ, N ≤ t → ∃ n : ℕ, a * t + b = n := by
    intro t ht
    obtain ⟨x, y, hx, hy⟩ := h t ht
    obtain ⟨n, hn⟩ := hN x y
    exact ⟨n, by rw [← hval t ht x y hx hy, hn]⟩
  -- the slope is a positive integer
  obtain ⟨n0, hn0⟩ := hnat N le_rfl
  obtain ⟨n1, hn1⟩ := hnat (N + 1) (Nat.le_succ N)
  have haZ : a = (((n1 : ℤ) - n0 : ℤ) : ℚ) := by push_cast at hn1 ⊢; linarith
  set a' : ℤ := (n1 : ℤ) - n0 with ha'
  have hbZ : b = (((n0 : ℤ) - a' * N : ℤ) : ℚ) := by push_cast; rw [← haZ]; linarith
  set b' : ℤ := (n0 : ℤ) - a' * N with hb'
  have hapos : 0 < a' := by
    rcases lt_trichotomy a' 0 with hneg | hzero | hpos
    · exfalso
      obtain ⟨n2, hn2⟩ := hnat (N + b'.toNat + 1) (by omega)
      rw [haZ, hbZ] at hn2
      have hn2' : a' * ((N + b'.toNat + 1 : ℕ) : ℤ) + b' = n2 := by exact_mod_cast hn2
      have h1 : b' ≤ (b'.toNat : ℤ) := Int.self_le_toNat b'
      have h2 : (0 : ℤ) ≤ n2 := Int.natCast_nonneg n2
      push_cast at hn2'
      nlinarith
    · exact absurd (by rw [haZ, hzero]; simp) ha
    · exact hpos
  obtain ⟨a'', ha''⟩ := Int.eq_ofNat_of_zero_le hapos.le
  have ha''pos : 0 < a'' := by omega
  have haN : a = (a'' : ℚ) := by rw [haZ, ha'']; simp
  obtain ⟨D, hD, hgrid⟩ := exists_grid_congr P
  obtain ⟨x0, y0, hx0, hy0⟩ := h N le_rfl
  refine ⟨x0, y0, D * a'', Nat.mul_pos hD ha''pos, ?_⟩
  have hP0 : MvPolynomial.eval (pt ℚ x0 y0) P = n0 := by
    rw [hval N le_rfl x0 y0 hx0 hy0, hn0]
  -- natural values on the grid
  choose val hvalnat using fun p : ℕ × ℕ => hN (x0 + D * a'' * p.1) (y0 + D * a'' * p.2)
  have hinj : Function.Injective val := by
    intro p q hpq
    have := hI _ _ _ _ ((hvalnat p).trans (by rw [hpq, ← hvalnat q]))
    have hE : 0 < D * a'' := Nat.mul_pos hD ha''pos
    obtain ⟨h1, h2⟩ := this
    ext
    · exact Nat.eq_of_mul_eq_mul_left hE (by omega)
    · exact Nat.eq_of_mul_eq_mul_left hE (by omega)
  refine ((Set.finite_Iio n0).preimage hinj.injOn).subset ?_
  intro p hp
  simp only [Set.mem_preimage, Set.mem_Iio]
  by_contra hlt
  push Not at hlt
  apply hp
  obtain ⟨k, hk⟩ := hgrid x0 y0 a'' p.1 p.2
  rw [hvalnat p, hP0] at hk
  have hk' : (val p : ℤ) = n0 + a'' * k := by exact_mod_cast hk
  have hk0 : 0 ≤ k := by
    have h1 : (n0 : ℤ) ≤ val p := by exact_mod_cast hlt
    have h2 : (0 : ℤ) < a'' := by exact_mod_cast ha''pos
    by_contra hneg
    push Not at hneg
    nlinarith
  obtain ⟨x, y, hx, hy⟩ := h (N + k.toNat) (Nat.le_add_right _ _)
  have hv := hval (N + k.toNat) (Nat.le_add_right _ _) x y hx hy
  have hkk : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    exact_mod_cast this
  have hsame : MvPolynomial.eval (pt ℚ x y) P
      = MvPolynomial.eval (pt ℚ (x0 + D * a'' * p.1) (y0 + D * a'' * p.2)) P := by
    rw [hv, hvalnat p, hk]
    push_cast
    rw [hkk, ← hn0, haN]
    ring
  obtain ⟨rfl, rfl⟩ := hI _ _ _ _ hsame
  exact ⟨N + k.toNat, hx, hy⟩

/-- A nonconstant rational polynomial takes each value at only finitely many naturals. -/
theorem finite_eval_eq (A : ℚ[X]) (hA : A.natDegree ≠ 0) (c : ℚ) :
    {t : ℕ | A.eval (t : ℚ) = c}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {t : ℕ | A.eval (t : ℚ) = c} := hinf
  apply hA
  have : A = C c := by
    apply eq_of_infinite_eval_eq
    refine ((hinf'.image Nat.cast_injective.injOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    simpa using ht
  rw [this, natDegree_C]

/-- Along a fixed value of a nonconstant coordinate only finitely many grid points lie on the
curve. -/
theorem finite_on_curve (A B : ℚ[X]) (hA : A.natDegree ≠ 0) (c : ℚ) (y0 E : ℕ) (hE : 0 < E) :
    {v : ℕ | ∃ t : ℕ, A.eval (t : ℚ) = c ∧ B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)}.Finite := by
  have hsub : {v : ℕ | ∃ t : ℕ, A.eval (t : ℚ) = c ∧ B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)}
      ⊆ ⋃ t ∈ {t : ℕ | A.eval (t : ℚ) = c}, {v : ℕ | B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)} := by
    rintro v ⟨t, ht, hv⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨t, ht, hv⟩
  refine ((finite_eval_eq A hA c).biUnion fun t _ => ?_).subset hsub
  apply Set.Subsingleton.finite
  intro v hv w hw
  simp only [Set.mem_ofPred_eq] at hv hw
  have : ((y0 + E * v : ℕ) : ℚ) = ((y0 + E * w : ℕ) : ℚ) := by rw [← hv, ← hw]
  have h' : y0 + E * v = y0 + E * w := by exact_mod_cast this
  exact Nat.eq_of_mul_eq_mul_left hE (by omega)

/-- The restriction of an injective natural-valued polynomial to a nonconstant polynomial curve
through quadrant lattice points has degree at least two. -/
theorem two_le_natDegree_aeval (P : MvPolynomial (Fin 2) ℚ) (hN : NatValued P)
    (hI : InjOnQuadrant P) (A B : ℚ[X]) (hAB : ¬ (A.natDegree = 0 ∧ B.natDegree = 0))
    (h : ∀ᶠ t : ℕ in Filter.atTop, ∃ x y : ℕ, A.eval (t : ℚ) = x ∧ B.eval (t : ℚ) = y) :
    2 ≤ (MvPolynomial.aeval ![A, B] P).natDegree := by
  by_contra hlt
  have hle : (MvPolynomial.aeval ![A, B] P).natDegree ≤ 1 := by omega
  obtain ⟨N, hNt⟩ := Filter.eventually_atTop.1 h
  have hR := eq_X_add_C_of_natDegree_le_one hle
  set a := (MvPolynomial.aeval ![A, B] P).coeff 1 with ha
  set b := (MvPolynomial.aeval ![A, B] P).coeff 0 with hb
  by_cases ha0 : a = 0
  · -- constant restriction
    obtain ⟨x0, y0, hx0, hy0⟩ := hNt N le_rfl
    have hconst : ∀ t : ℕ, N ≤ t → A.eval (t : ℚ) = x0 ∧ B.eval (t : ℚ) = y0 := by
      intro t ht
      obtain ⟨x, y, hx, hy⟩ := hNt t ht
      have e1 := eval_aeval_pair P A B t
      have e0 := eval_aeval_pair P A B N
      rw [hR, hx, hy] at e1
      rw [hR, hx0, hy0] at e0
      simp only [ha0, eval_add, eval_mul, eval_C, eval_X, zero_mul, zero_add] at e1 e0
      obtain ⟨rfl, rfl⟩ := hI x y x0 y0 (e1.symm.trans e0)
      exact ⟨hx, hy⟩
    have hinf : (Set.Ici N).Infinite := Set.Ici_infinite N
    apply hAB
    constructor
    · by_contra hA
      exact hinf ((finite_eval_eq A hA x0).subset fun t ht => (hconst t ht).1)
    · by_contra hB
      exact hinf ((finite_eval_eq B hB y0).subset fun t ht => (hconst t ht).2)
  · obtain ⟨x0, y0, E, hE, hfin⟩ := grid_on_curve P hN hI A B N hNt a b ha0 hR
    by_cases hA : A.natDegree = 0
    · have hB : B.natDegree ≠ 0 := fun hB => hAB ⟨hA, hB⟩
      -- vary the first coordinate
      have h1 : {u : ℕ | ∃ t : ℕ, B.eval (t : ℚ) = ((y0 : ℕ) : ℚ) ∧
          A.eval (t : ℚ) = ((x0 + E * u : ℕ) : ℚ)}.Finite :=
        finite_on_curve B A hB _ x0 E hE
      have h2 : {u : ℕ | ¬ ∃ t : ℕ, B.eval (t : ℚ) = ((y0 : ℕ) : ℚ) ∧
          A.eval (t : ℚ) = ((x0 + E * u : ℕ) : ℚ)}.Finite := by
        refine (hfin.preimage (f := fun u : ℕ => (u, 0)) ?_).subset ?_
        · intro u _ w _ huw
          simpa using huw
        · intro u hu
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.mul_zero, Nat.add_zero] at hu ⊢
          exact fun ⟨t, ht1, ht2⟩ => hu ⟨t, ht2, ht1⟩
      have : (Set.univ : Set ℕ).Finite := (h1.union h2).subset fun u _ => by
        by_cases hu : ∃ t : ℕ, B.eval (t : ℚ) = ((y0 : ℕ) : ℚ) ∧
          A.eval (t : ℚ) = ((x0 + E * u : ℕ) : ℚ)
        · exact Or.inl hu
        · exact Or.inr hu
      exact Set.infinite_univ this
    · have h1 : {v : ℕ | ∃ t : ℕ, A.eval (t : ℚ) = ((x0 : ℕ) : ℚ) ∧
          B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)}.Finite :=
        finite_on_curve A B hA _ y0 E hE
      have h2 : {v : ℕ | ¬ ∃ t : ℕ, A.eval (t : ℚ) = ((x0 : ℕ) : ℚ) ∧
          B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)}.Finite := by
        refine (hfin.preimage (f := fun v : ℕ => (0, v)) ?_).subset ?_
        · intro u _ w _ huw
          simpa using huw
        · intro u hu
          simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.mul_zero, Nat.add_zero] using hu
      have : (Set.univ : Set ℕ).Finite := (h1.union h2).subset fun v _ => by
        by_cases hv : ∃ t : ℕ, A.eval (t : ℚ) = ((x0 : ℕ) : ℚ) ∧
          B.eval (t : ℚ) = ((y0 + E * v : ℕ) : ℚ)
        · exact Or.inl hv
        · exact Or.inr hv
      exact Set.infinite_univ this

end FueterPolya

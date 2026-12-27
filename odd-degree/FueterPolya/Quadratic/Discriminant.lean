import FueterPolya.Quadratic.Count

/-!
# The quadratic part of a quadratic pairing function is degenerate

If the discriminant were nonzero, then modulo a suitable prime `p` the polynomial `2 F` would
be a nondegenerate conic, and the fibre through its centre would have `1` or at least `p + 1`
points, contradicting equidistribution.
-/

namespace FueterPolya.Quadratic

open Finset

/-- The zero set of a nondegenerate binary quadratic form over `ZMod p` does not have exactly
`p` points. -/
theorem card_form_zero_ne (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b c : ZMod p) (ha : a ≠ 0)
    (hΔ : a * c - b ^ 2 ≠ 0) :
    (univ.filter (fun C : ZMod p × ZMod p =>
      a * C.1 ^ 2 + 2 * b * C.1 * C.2 + c * C.2 ^ 2 = 0)).card ≠ p := by
  have hp := (Fact.out : p.Prime)
  have h2 := two_ne_zero_zmod p hp2
  set Z := univ.filter (fun C : ZMod p × ZMod p =>
      a * C.1 ^ 2 + 2 * b * C.1 * C.2 + c * C.2 ^ 2 = 0) with hZ
  have hmem : ∀ u v δ : ZMod p, δ ^ 2 = -(a * c - b ^ 2) → a * u = (δ - b) * v → (u, v) ∈ Z := by
    intro u v δ hδ hu
    simp only [hZ, mem_filter, mem_univ, true_and]
    have : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) = 0 := by
      linear_combination (a * u + b * v + δ * v) * hu + v ^ 2 * hδ
    exact (mul_eq_zero.1 this).resolve_left ha
  by_cases hsq : ∃ δ : ZMod p, δ ^ 2 = -(a * c - b ^ 2)
  · obtain ⟨δ, hδ⟩ := hsq
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      apply hΔ
      have : -(a * c - b ^ 2) = 0 := by rw [← hδ]; ring
      exact neg_eq_zero.1 this
    set g : ZMod p → ZMod p × ZMod p := fun v => ((δ - b) * v / a, v) with hg
    have hginj : Function.Injective g := fun v v' hv => congrArg Prod.snd hv
    set P0 : ZMod p × ZMod p := ((-δ - b) / a, 1) with hP0
    have hP0mem : P0 ∈ Z := by
      apply hmem _ _ (-δ) (by rw [neg_sq]; exact hδ)
      field_simp
    have himg : univ.image g ⊆ Z := by
      intro C hC
      obtain ⟨v, -, rfl⟩ := mem_image.1 hC
      apply hmem _ _ δ hδ
      field_simp
    have hnot : P0 ∉ univ.image g := by
      intro hC
      obtain ⟨v, -, hv⟩ := mem_image.1 hC
      have hv1 : v = 1 := congrArg Prod.snd hv
      have hv2 : (δ - b) * v / a = (-δ - b) / a := congrArg Prod.fst hv
      rw [hv1] at hv2
      field_simp at hv2
      have : 2 * δ = 0 := by linear_combination hv2
      rcases mul_eq_zero.1 this with h | h
      · exact h2 h
      · exact hδ0 h
    have hsub : insert P0 (univ.image g) ⊆ Z := insert_subset hP0mem himg
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_image_of_injective _ hginj, card_univ, ZMod.card]
      at hcard
    omega
  · have hsub : Z ⊆ {(0, 0)} := by
      intro C hC
      simp only [hZ, mem_filter, mem_univ, true_and] at hC
      have hv : C.2 = 0 := by
        by_contra hv
        apply hsq
        refine ⟨(a * C.1 + b * C.2) / C.2, ?_⟩
        field_simp
        linear_combination a * hC
      have hu : C.1 = 0 := by
        rw [hv] at hC
        have : a * C.1 ^ 2 = 0 := by linear_combination hC
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h ha
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      rw [mem_singleton]
      exact Prod.ext hu hv
    have hcard := card_le_card hsub
    rw [card_singleton] at hcard
    have := hp.two_le
    omega

variable {a b c d e f : ℤ} {F : ℕ → ℕ → ℕ}

/-- The discriminant of the quadratic part of a quadratic pairing function vanishes. -/
theorem QuadPairing.disc_zero (h : QuadPairing a b c d e f F) : b ^ 2 = a * c := by
  by_contra hne
  have ha := h.a_pos
  have hΔ : a * c - b ^ 2 ≠ 0 := fun h0 => hne (by linarith)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (a.natAbs + (a * c - b ^ 2).natAbs + 3)
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hcast : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → (z : ZMod p) ≠ 0 := by
    intro z hz hlt hz0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hz0
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) hz0
    omega
  have hA : (a : ZMod p) ≠ 0 := hcast a ha.ne' (by omega)
  have hD : (a : ZMod p) * c - (b : ZMod p) ^ 2 ≠ 0 := by
    have := hcast (a * c - b ^ 2) hΔ (by omega)
    push_cast at this
    exact this
  have h2 := two_ne_zero_zmod p hp2
  set A : ZMod p := (a : ZMod p) with hAdef
  set B : ZMod p := (b : ZMod p) with hBdef
  set C : ZMod p := (c : ZMod p) with hCdef
  set D : ZMod p := (d : ZMod p) with hDdef
  set E : ZMod p := (e : ZMod p) with hEdef
  set x0 : ZMod p := (B * E - C * D) / (2 * (A * C - B ^ 2)) with hx0
  set y0 : ZMod p := (B * D - A * E) / (2 * (A * C - B ^ 2)) with hy0
  have h2D : 2 * (A * C - B ^ 2) ≠ 0 := mul_ne_zero h2 hD
  have hx : 2 * (A * C - B ^ 2) * x0 = B * E - C * D := by
    rw [hx0]; exact mul_div_cancel₀ _ h2D
  have hy : 2 * (A * C - B ^ 2) * y0 = B * D - A * E := by
    rw [hy0]; exact mul_div_cancel₀ _ h2D
  have h1 : 2 * A * x0 + 2 * B * y0 + D = 0 := by
    have : (A * C - B ^ 2) * (2 * A * x0 + 2 * B * y0 + D) = 0 := by
      linear_combination A * hx + B * hy
    exact (mul_eq_zero.1 this).resolve_left hD
  have h3 : 2 * B * x0 + 2 * C * y0 + E = 0 := by
    have : (A * C - B ^ 2) * (2 * B * x0 + 2 * C * y0 + E) = 0 := by
      linear_combination B * hx + C * hy
    exact (mul_eq_zero.1 this).resolve_left hD
  have hfib := h.fibre_eq p hp2 (gbar a b c d e f p (x0, y0))
  apply card_form_zero_ne p hp2 A B C hA hD
  refine Eq.trans ?_ hfib
  apply Finset.card_bij' (fun q _ => (x0 + q.1, y0 + q.2)) (fun q _ => (q.1 - x0, q.2 - y0))
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    simp only [gbar]
    linear_combination hq + q.1 * h1 + q.2 * h3
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    simp only [gbar] at hq
    linear_combination hq - (q.1 - x0) * h1 - (q.2 - y0) * h3
  · intro q _
    ext <;> simp
  · intro q _
    ext <;> simp

end FueterPolya.Quadratic

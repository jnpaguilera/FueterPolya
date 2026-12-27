import FueterPolya.Defs

/-!
# Basic facts about pairing polynomials
-/

noncomputable section

namespace FueterPolya

open MvPolynomial

variable {R : Type*} [CommSemiring R]

theorem pt_injective [CharZero R] {x y x' y' : ℕ} (h : pt R x y = pt R x' y') :
    x = x' ∧ y = y' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [pt] at h0 h1
  exact ⟨h0, h1⟩

/-- A pairing polynomial is exactly one that is natural-valued, injective and surjective on
the quadrant lattice. -/
theorem pairing_iff [CharZero R] (P : MvPolynomial (Fin 2) R) :
    Pairing P ↔ NatValued P ∧ InjOnQuadrant P ∧ SurjOnQuadrant P := by
  constructor
  · rintro ⟨hm, hi, hs⟩
    refine ⟨fun x y => ?_, fun x y x' y' h => ?_, fun n => ?_⟩
    · obtain ⟨n, hn⟩ := hm (show pt R x y ∈ quadrant R from ⟨x, y, rfl⟩)
      exact ⟨n, hn.symm⟩
    · exact pt_injective (hi ⟨x, y, rfl⟩ ⟨x', y', rfl⟩ h)
    · obtain ⟨v, ⟨x, y, rfl⟩, hv⟩ := hs (Set.mem_range_self n)
      exact ⟨x, y, hv⟩
  · rintro ⟨hn, hi, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, y, rfl⟩
      obtain ⟨n, h⟩ := hn x y
      exact ⟨n, h.symm⟩
    · rintro _ ⟨x, y, rfl⟩ _ ⟨x', y', rfl⟩ h
      obtain ⟨rfl, rfl⟩ := hi x y x' y' h
      rfl
    · rintro _ ⟨n, rfl⟩
      obtain ⟨x, y, h⟩ := hs n
      exact ⟨_, ⟨x, y, rfl⟩, h⟩

end FueterPolya

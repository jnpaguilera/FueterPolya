import FueterPolya.Quadratic.Setup
import FueterPolya.Basic

/-!
# Normal form of a pairing polynomial of degree at most two

A rational pairing polynomial of total degree at most two gives rise to a quadratic pairing
function.
-/

namespace FueterPolya.Quadratic

open MvPolynomial Finset

/-- Evaluation of a bivariate polynomial of total degree at most two. -/
theorem eval_of_totalDegree_le_two (Q : MvPolynomial (Fin 2) ℚ) (hdeg : Q.totalDegree ≤ 2) :
    ∃ α β γ δ ε φ : ℚ, ∀ x y : ℚ,
      eval ![x, y] Q = α * x ^ 2 + β * x * y + γ * y ^ 2 + δ * x + ε * y + φ := by
  set m : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun ij => Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2
    with hm
  have hm0 : ∀ ij : ℕ × ℕ, m ij 0 = ij.1 := fun ij => by simp [hm]
  have hm1 : ∀ ij : ℕ × ℕ, m ij 1 = ij.2 := fun ij => by simp [hm]
  have hminj : Function.Injective m := by
    intro ij ij' h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [hm0, hm0] at h0
    rw [hm1, hm1] at h1
    exact Prod.ext h0 h1
  have hdegm : ∀ ij : ℕ × ℕ, 2 < ij.1 + ij.2 → Q.coeff (m ij) = 0 := by
    intro ij hij
    by_contra hne
    have hmem : m ij ∈ Q.support := mem_support_iff.2 hne
    have h1 := le_totalDegree hmem
    have h2 : ((m ij).sum fun _ e => e) = ij.1 + ij.2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm0, hm1]
    omega
  have hsub : Q.support ⊆ (range 3 ×ˢ range 3).image m := by
    intro s hs
    have h1 := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    refine mem_image.2 ⟨(s 0, s 1), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      omega
    · ext i
      fin_cases i
      · exact hm0 _
      · exact hm1 _
  have heval : ∀ x y : ℚ, eval ![x, y] Q
      = ∑ ij ∈ range 3 ×ˢ range 3, Q.coeff (m ij) * (x ^ ij.1 * y ^ ij.2) := by
    intro x y
    have e1 : ∑ ij ∈ range 3 ×ˢ range 3, Q.coeff (m ij) * (x ^ ij.1 * y ^ ij.2)
        = ∑ s ∈ (range 3 ×ˢ range 3).image m, Q.coeff s * (x ^ s 0 * y ^ s 1) := by
      rw [Finset.sum_image (fun ij _ ij' _ h => hminj h)]
      simp only [hm0, hm1]
    rw [eval_eq', e1]
    have : ∀ s : Fin 2 →₀ ℕ, ∏ i, ![x, y] i ^ s i = x ^ s 0 * y ^ s 1 := by
      intro s; simp [Fin.prod_univ_two]
    simp only [this]
    apply Finset.sum_subset hsub
    intro s _ hs
    rw [notMem_support_iff.1 hs, zero_mul]
  refine ⟨Q.coeff (m (2, 0)), Q.coeff (m (1, 1)), Q.coeff (m (0, 2)), Q.coeff (m (1, 0)),
    Q.coeff (m (0, 1)), Q.coeff (m (0, 0)), fun x y => ?_⟩
  rw [heval]
  simp only [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hdegm (1, 2) (by norm_num), hdegm (2, 1) (by norm_num), hdegm (2, 2) (by norm_num)]
  ring

/-- A rational pairing polynomial of total degree at most two yields a quadratic pairing
function. -/
theorem exists_quadPairing (Q : MvPolynomial (Fin 2) ℚ) (h : Pairing Q)
    (hdeg : Q.totalDegree ≤ 2) :
    ∃ (a b c d e f : ℤ) (F : ℕ → ℕ → ℕ), QuadPairing a b c d e f F ∧
      ∀ x y : ℕ, eval (pt ℚ x y) Q = (F x y : ℚ) := by
  obtain ⟨hnat, hinj, hsurj⟩ := (pairing_iff Q).1 h
  choose F hF using hnat
  obtain ⟨α, β, γ, δ, ε, φ, hform⟩ := eval_of_totalDegree_le_two Q hdeg
  have hv : ∀ x y : ℕ, (F x y : ℚ)
      = α * x ^ 2 + β * x * y + γ * y ^ 2 + δ * x + ε * y + φ := by
    intro x y
    rw [← hF x y, ← hform]
    rfl
  have h00 := hv 0 0
  have h10 := hv 1 0
  have h20 := hv 2 0
  have h01 := hv 0 1
  have h02 := hv 0 2
  have h11 := hv 1 1
  norm_num at h00 h10 h20 h01 h02 h11
  refine ⟨(F 2 0 : ℤ) - 2 * F 1 0 + F 0 0, (F 1 1 : ℤ) - F 1 0 - F 0 1 + F 0 0,
    (F 0 2 : ℤ) - 2 * F 0 1 + F 0 0,
    2 * (F 1 0 : ℤ) - 2 * F 0 0 - ((F 2 0 : ℤ) - 2 * F 1 0 + F 0 0),
    2 * (F 0 1 : ℤ) - 2 * F 0 0 - ((F 0 2 : ℤ) - 2 * F 0 1 + F 0 0),
    2 * (F 0 0 : ℤ), F, ⟨?_, ?_, ?_⟩, hF⟩
  · intro x y
    have : ((2 * (F x y : ℤ) : ℤ) : ℚ)
        = ((((F 2 0 : ℤ) - 2 * F 1 0 + F 0 0) * x ^ 2
          + 2 * ((F 1 1 : ℤ) - F 1 0 - F 0 1 + F 0 0) * x * y
          + ((F 0 2 : ℤ) - 2 * F 0 1 + F 0 0) * y ^ 2
          + (2 * (F 1 0 : ℤ) - 2 * F 0 0 - ((F 2 0 : ℤ) - 2 * F 1 0 + F 0 0)) * x
          + (2 * (F 0 1 : ℤ) - 2 * F 0 0 - ((F 0 2 : ℤ) - 2 * F 0 1 + F 0 0)) * y
          + 2 * (F 0 0 : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [hv x y, h00, h10, h20, h01, h02, h11]
      ring
    exact_mod_cast this
  · intro x y x' y' hxy
    apply hinj
    rw [hF, hF, hxy]
  · intro n
    obtain ⟨x, y, hxy⟩ := hsurj n
    refine ⟨x, y, ?_⟩
    rw [hF] at hxy
    exact_mod_cast hxy

end FueterPolya.Quadratic

import FueterPolya.DegreeFive.Chart
import FueterPolya.DegreeFive.FormPos
import FueterPolya.DegreeFive.Rational.Main
import FueterPolya.DegreeFive.Irrational.Main
import FueterPolya.RationalDescent

/-!
# A pairing polynomial does not have total degree five

The quadrant is covered by thin sectors around the directions `τ = y / (x + y) ∈ [0, 1]`.  For
each direction a unimodular integer chart is chosen whose height axis points along it (for a
rational direction) or whose slope parameter hits it (for an irrational one).  In that chart the
polynomial is a coefficient table satisfying the admissibility package, and one of three results
gives a power saving for the number of lattice points of the sector with small values:

* the top form is positive at the direction;
* the top form vanishes at a rational direction (`saving_rational`);
* the top form vanishes at an irrational direction (`saving_irrational`).

Compactness of `[0, 1]` glues the sectors, and a power saving on the whole quadrant is
incompatible with surjectivity onto the natural numbers.
-/


noncomputable section

namespace FueterPolya.DegreeFive

open Polynomial

/-- The value of a rational polynomial at a lattice point of the quadrant, as a real number. -/
def valR (Q : MvPolynomial (Fin 2) ℚ) (w : ℕ × ℕ) : ℝ :=
  ((MvPolynomial.eval (pt ℚ w.1 w.2) Q : ℚ) : ℝ)

/-- The direction parameter `y / (x + y)` of a lattice point of the quadrant. -/
def dir (w : ℕ × ℕ) : ℝ := (w.2 : ℝ) / ((w.1 : ℝ) + w.2)

/-! ## Transport from a chart to the quadrant -/

/-- A power saving on a cone of a unimodular chart gives a power saving on every set of quadrant
points whose chart coordinates lie in that cone. -/
theorem saving_of_chart (Q : MvPolynomial (Fin 2) ℚ) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (a : Coeffs)
    (ha : ∀ n u : ℚ, MvPolynomial.eval ![(p : ℚ) * n + r * u, (q : ℚ) * n + s * u] Q = pvalQ a n u)
    (S : Set (ℕ × ℕ)) (s₀ δ : ℝ) (os : Bool)
    (hS : ∀ w ∈ S, ((p * s - q * r) * (s * w.1 - r * w.2), (p * s - q * r) * (-q * w.1 + p * w.2))
      ∈ cone s₀ δ os)
    (hps : PowerSaving (pv a) (cone s₀ δ os)) : PowerSaving (valR Q) S := by
  have hε2 : (p * s - q * r) ^ 2 = 1 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  have hε0 : p * s - q * r ≠ 0 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  have hε2Q : ((p : ℚ) * s - q * r) ^ 2 = 1 := by exact_mod_cast hε2
  refine PowerSaving.comap
    (fun w : ℕ × ℕ =>
      ((p * s - q * r) * (s * w.1 - r * w.2), (p * s - q * r) * (-q * w.1 + p * w.2)))
    ?_ (fun w hw => hS w hw) (fun w _ => ?_) hps
  · intro w _ w' _ hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨e1, e2⟩ := hEq
    have e1' := mul_left_cancel₀ hε0 e1
    have e2' := mul_left_cancel₀ hε0 e2
    have k1 : (p * s - q * r) * ((w.1 : ℤ) - w'.1) = 0 := by
      linear_combination p * e1' + r * e2'
    have k2 : (p * s - q * r) * ((w.2 : ℤ) - w'.2) = 0 := by
      linear_combination q * e1' + s * e2'
    have l1 := (mul_eq_zero.1 k1).resolve_left hε0
    have l2 := (mul_eq_zero.1 k2).resolve_left hε0
    exact Prod.ext (by omega) (by omega)
  · have h1 : (p : ℚ) * (((p * s - q * r) * (s * w.1 - r * w.2) : ℤ) : ℚ)
        + r * (((p * s - q * r) * (-q * w.1 + p * w.2) : ℤ) : ℚ) = (w.1 : ℚ) := by
      push_cast
      linear_combination (w.1 : ℚ) * hε2Q
    have h2 : (q : ℚ) * (((p * s - q * r) * (s * w.1 - r * w.2) : ℤ) : ℚ)
        + s * (((p * s - q * r) * (-q * w.1 + p * w.2) : ℤ) : ℚ) = (w.2 : ℚ) := by
      push_cast
      linear_combination (w.2 : ℚ) * hε2Q
    rw [pv_eq_cast]
    dsimp only
    rw [← ha, h1, h2]
    exact le_rfl

/-! ## The three sources of a power saving in a chart -/

/-- In an admissible chart whose top form is not identically zero, a thin cone around the axis,
or around a positive irrational slope, has a power saving. -/
theorem saving_of_adm {a : Coeffs} {s₀ δ₀ : ℝ} {os : Bool} (h : Adm a s₀ δ₀ os)
    (hne : form a 5 ≠ 0) (hs : s₀ = 0 ∨ (os = false ∧ Irrational s₀ ∧ 0 < s₀)) :
    ∃ δ > 0, PowerSaving (pv a) (cone s₀ δ os) := by
  have hnn : 0 ≤ aeval s₀ (form a 5) := by
    refine h.form5_nonneg s₀ (by simpa using h.pos.le) fun ho => ?_
    rcases hs with rfl | ⟨h1, -, -⟩
    · exact le_rfl
    · rw [h1] at ho
      cases ho
  rcases hnn.lt_or_eq with hpos | hz
  · exact powerSaving_of_form_pos a s₀ δ₀ os h.pos 5 (by norm_num) le_rfl
      (fun z _ => by simp) hpos
  · rcases hs with rfl | ⟨rfl, hirr, hpos⟩
    · refine saving_rational h ?_ hne
      have h0 : ((form a 5).coeff 0 : ℝ) = 0 := by
        have := coeff_zero_eq_aeval_zero' (A := ℝ) (form a 5)
        rw [← hz] at this
        simpa using this
      rw [coeff_form_five a 0 (by norm_num)] at h0
      exact_mod_cast h0
    · exact saving_irrational h hirr hpos hz.symm hne

/-! ## From directions to chart cones -/

/-- Real-variable form of the passage from a sector of directions to a chart cone: near the
direction `q / (p + q)` the height coordinate of the chart is positive and dominates the
transverse coordinate. -/
theorem cone_of_dir (p q r s E : ℝ) (hpq : 0 < p + q) (hE : E = p * s - q * r)
    (hE1 : E = 1 ∨ E = -1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ x y : ℝ, 0 < x + y → |y / (x + y) - q / (p + q)| < δ' →
      0 < E * (s * x - r * y) ∧ |E * (-q * x + p * y)| ≤ δ * (E * (s * x - r * y)) := by
  set P : ℝ := p + q with hP
  set T : ℝ := |r + s| + 1 with hT
  have hT0 : 0 < T := by positivity
  have hE2 : E ^ 2 = 1 := by rcases hE1 with h | h <;> rw [h] <;> norm_num
  have hEabs : |E| = 1 := by rcases hE1 with h | h <;> rw [h] <;> norm_num
  refine ⟨min (1 / (2 * P * T)) (δ / (2 * P ^ 2)), lt_min (by positivity) (by positivity),
    fun x y hS hd => ?_⟩
  set δ' : ℝ := min (1 / (2 * P * T)) (δ / (2 * P ^ 2)) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by positivity)
  have k1 : 2 * P * T * δ' ≤ 1 := by
    have := min_le_left (1 / (2 * P * T)) (δ / (2 * P ^ 2))
    rw [← hδ', le_div_iff₀ (by positivity)] at this
    linarith
  have k2 : 2 * P ^ 2 * δ' ≤ δ := by
    have := min_le_right (1 / (2 * P * T)) (δ / (2 * P ^ 2))
    rw [← hδ', le_div_iff₀ (by positivity)] at this
    linarith
  set S : ℝ := x + y with hSdef
  set d : ℝ := y / S - q / P with hddef
  have hdabs : |d| ≤ δ' := hd.le
  have hd' : P * y = P * S * d + q * S := by
    rw [hddef]
    field_simp
    ring
  have hx : x = S - y := by rw [hSdef]; ring
  have hu : E * (-q * x + p * y) = E * P * S * d := by
    rw [hx]
    linear_combination E * hd'
  have hn : P * (E * (s * x - r * y)) = S - E * (r + s) * P * S * d := by
    rw [hx, hE]
    rw [hE] at hE2
    linear_combination (-(p * s - q * r) * (r + s)) * hd' + S * hE2
  have hPS : 0 ≤ P * S * δ' := by positivity
  have h1 : |E * (r + s) * P * S * d| ≤ S / 2 := by
    have e : |E * (r + s) * P * S * d| = |r + s| * (P * S * |d|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hEabs, abs_of_pos hpq, abs_of_pos hS]
      ring
    rw [e]
    have b1 : |r + s| * (P * S * |d|) ≤ T * (P * S * δ') :=
      mul_le_mul (by rw [hT]; linarith) (mul_le_mul_of_nonneg_left hdabs (by positivity))
        (by positivity) hT0.le
    have b2 := mul_nonneg hS.le (sub_nonneg.2 k1)
    nlinarith
  have hn2 : S / 2 ≤ P * (E * (s * x - r * y)) := by
    rw [hn]
    linarith [(abs_le.1 h1).2]
  have hnpos : 0 < E * (s * x - r * y) :=
    (mul_pos_iff_of_pos_left hpq).1 (lt_of_lt_of_le (by positivity) hn2)
  refine ⟨hnpos, le_of_mul_le_mul_left ?_ hpq⟩
  have e : P * |E * (-q * x + p * y)| = P ^ 2 * S * |d| := by
    rw [hu, abs_mul, abs_mul, abs_mul, hEabs, abs_of_pos hpq, abs_of_pos hS]
    ring
  rw [e]
  have b1 : P ^ 2 * S * |d| ≤ P ^ 2 * S * δ' :=
    mul_le_mul_of_nonneg_left hdabs (by positivity)
  have b2 := mul_nonneg hS.le (sub_nonneg.2 k2)
  have b3 := mul_le_mul_of_nonneg_left hn2 hδ.le
  nlinarith

/-- Integer-chart form of `cone_of_dir`: a thin sector around the direction `q / (p + q)` is
carried by the chart into a thin two-sided cone around the axis. -/
theorem mem_cone_of_dir (p q r s : ℤ) (hpq : 0 < p + q)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ w : ℕ × ℕ, 0 < w.1 + w.2 → |dir w - (q : ℝ) / ((p : ℝ) + q)| < δ' →
      ((p * s - q * r) * (s * w.1 - r * w.2), (p * s - q * r) * (-q * w.1 + p * w.2))
        ∈ cone 0 δ false := by
  obtain ⟨δ', hδ', hg⟩ := cone_of_dir (p : ℝ) q r s ((p : ℝ) * s - q * r)
    (by exact_mod_cast hpq) rfl
    (by rcases hdet with h | h
        · exact Or.inl (by exact_mod_cast h)
        · exact Or.inr (by exact_mod_cast h)) δ hδ
  refine ⟨δ', hδ', fun w hw hd => ?_⟩
  obtain ⟨g1, g2⟩ := hg (w.1 : ℝ) (w.2 : ℝ) (by exact_mod_cast hw) hd
  refine ⟨?_, ?_, fun ho => by cases ho⟩
  · have : (0 : ℝ) < (((p * s - q * r) * (s * w.1 - r * w.2) : ℤ) : ℝ) := by
      push_cast
      exact g1
    exact_mod_cast this
  · simp only [zero_mul, sub_zero]
    push_cast
    exact g2

/-! ## Local power saving at every direction -/

/-- The quadrant points in a thin sector around `τ₀` have a power saving, given a unimodular
chart that maps a cone into the quadrant and receives every thin sector around `τ₀`. -/
theorem saving_of_sector (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree = 5)
    (hN : NatValued Q) (hI : InjOnQuadrant Q) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) (s₀ δ₀ : ℝ) (os : Bool) (hδ₀ : 0 < δ₀)
    (hquad : ∀ z ∈ cone s₀ δ₀ os, 0 ≤ p * z.1 + r * z.2 ∧ 0 ≤ q * z.1 + s * z.2)
    (hs : s₀ = 0 ∨ (os = false ∧ Irrational s₀ ∧ 0 < s₀)) (τ₀ : ℝ)
    (hgeo : ∀ δ > 0, ∃ δ' > 0, ∀ w : ℕ × ℕ, 0 < w.1 + w.2 → |dir w - τ₀| < δ' →
      ((p * s - q * r) * (s * w.1 - r * w.2), (p * s - q * r) * (-q * w.1 + p * w.2))
        ∈ cone s₀ δ os) :
    ∃ δ > 0, PowerSaving (valR Q) {w | 0 < w.1 + w.2 ∧ |dir w - τ₀| < δ} := by
  obtain ⟨a, ha⟩ := exists_coeffs Q hd.le p q r s
  have hadm := adm_of_chart Q hN hI p q r s hdet a ha s₀ δ₀ os hδ₀ hquad
  have hne := form5_ne_zero Q hd p q r s hdet a ha
  obtain ⟨δ, hδ, hps⟩ := saving_of_adm hadm hne hs
  obtain ⟨δ', hδ', hg⟩ := hgeo δ hδ
  exact ⟨δ', hδ', saving_of_chart Q p q r s hdet a ha _ s₀ δ os (fun w hw => hg w hw.1 hw.2) hps⟩

/-- **Local power saving.** Around every direction of the quadrant there is a thin sector whose
lattice points have a power saving. -/
theorem local_saving (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree = 5) (hN : NatValued Q)
    (hI : InjOnQuadrant Q) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ > 0, PowerSaving (valR Q) {w | 0 < w.1 + w.2 ∧ |dir w - τ₀| < δ} := by
  by_cases hirr : Irrational τ₀
  · -- irrational direction: the swap chart, with the slope `x / y`
    have h0 : 0 < τ₀ := lt_of_le_of_ne hτ₀.1 (Ne.symm hirr.ne_zero)
    have h1 : τ₀ < 1 := lt_of_le_of_ne hτ₀.2 hirr.ne_one
    set α : ℝ := (1 - τ₀) / τ₀ with hα
    have hαpos : 0 < α := div_pos (by linarith) h0
    have hαirr : Irrational α := by
      have e : α = τ₀⁻¹ - (1 : ℕ) := by
        rw [hα]
        field_simp
        push_cast
        ring
      rw [e]
      exact hirr.inv.sub_natCast 1
    refine saving_of_sector Q hd hN hI 0 1 1 0 (Or.inr (by norm_num)) α α false hαpos ?_
      (Or.inr ⟨rfl, hαirr, hαpos⟩) τ₀ fun δ hδ => ?_
    · rintro ⟨n, u⟩ ⟨hn, hc, -⟩
      simp only at hn hc
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hu : (0 : ℝ) ≤ u := by linarith [(abs_le.1 hc).1]
      have hu' : 0 ≤ u := by exact_mod_cast hu
      simp only [zero_mul, one_mul, zero_add, add_zero]
      exact ⟨hu', hn.le⟩
    · obtain ⟨δ', hδ', hg⟩ := cone_of_dir α 1 1 0 (-1) (by linarith) (by ring) (Or.inr rfl) δ hδ
      refine ⟨δ', hδ', fun w hw hdw => ?_⟩
      have hτ : (1 : ℝ) / (α + 1) = τ₀ := by
        rw [hα]
        field_simp
        ring
      obtain ⟨g1, g2⟩ := hg (w.1 : ℝ) (w.2 : ℝ) (by exact_mod_cast hw) (by rw [hτ]; exact hdw)
      have e : (((0 : ℤ) * 0 - 1 * 1) * (0 * (w.1 : ℤ) - 1 * (w.2 : ℤ)),
          ((0 : ℤ) * 0 - 1 * 1) * (-1 * (w.1 : ℤ) + 0 * (w.2 : ℤ))) = ((w.2 : ℤ), (w.1 : ℤ)) := by
        refine Prod.ext ?_ ?_ <;> simp
      rw [e]
      have g1' : (0 : ℝ) < w.2 := by linarith
      have e2 : (-1 : ℝ) * (-1 * (w.1 : ℝ) + α * w.2) = (w.1 : ℝ) - α * w.2 := by ring
      have e3 : (-1 : ℝ) * (0 * (w.1 : ℝ) - 1 * w.2) = (w.2 : ℝ) := by ring
      rw [e2, e3] at g2
      refine ⟨show (0 : ℤ) < (w.2 : ℤ) by exact_mod_cast g1', ?_, fun ho => by cases ho⟩
      simpa using g2
  · -- rational direction
    obtain ⟨t, ht⟩ : ∃ t : ℚ, (t : ℝ) = τ₀ := by
      simpa [Irrational] using hirr
    subst ht
    have ht0 : 0 ≤ t := by exact_mod_cast hτ₀.1
    have ht1 : t ≤ 1 := by exact_mod_cast hτ₀.2
    rcases ht0.lt_or_eq with ht0 | rfl
    swap
    · -- the horizontal axis: identity chart, one-sided cone
      refine saving_of_sector Q hd hN hI 1 0 0 1 (Or.inl (by norm_num)) 0 1 true one_pos ?_
        (Or.inl rfl) _ fun δ hδ => ?_
      · rintro ⟨n, u⟩ ⟨hn, -, hu⟩
        simp only at hn hu
        simp only [zero_mul, one_mul, zero_add, add_zero]
        exact ⟨hn.le, hu trivial⟩
      · obtain ⟨δ', hδ', hg⟩ := mem_cone_of_dir 1 0 0 1 (by norm_num) (Or.inl (by norm_num)) δ hδ
        refine ⟨δ', hδ', fun w hw hdw => ?_⟩
        obtain ⟨g1, g2, -⟩ := hg w hw (by simpa using hdw)
        refine ⟨g1, g2, fun _ => ?_⟩
        simp
    rcases ht1.lt_or_eq with ht1 | rfl
    swap
    · -- the vertical axis: swap chart, one-sided cone
      refine saving_of_sector Q hd hN hI 0 1 1 0 (Or.inr (by norm_num)) 0 1 true one_pos ?_
        (Or.inl rfl) _ fun δ hδ => ?_
      · rintro ⟨n, u⟩ ⟨hn, -, hu⟩
        simp only at hn hu
        simp only [zero_mul, one_mul, zero_add, add_zero]
        exact ⟨hu trivial, hn.le⟩
      · obtain ⟨δ', hδ', hg⟩ := mem_cone_of_dir 0 1 1 0 (by norm_num) (Or.inr (by norm_num)) δ hδ
        refine ⟨δ', hδ', fun w hw hdw => ?_⟩
        obtain ⟨g1, g2, -⟩ := hg w hw (by simpa using hdw)
        refine ⟨g1, g2, fun _ => ?_⟩
        simp
    -- an interior rational direction: a chart whose height axis points along it
    have hnum : 0 < t.num := Rat.num_pos.2 ht0
    have hden : t.num < t.den := by
      have hd' : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
      have := ht1
      rw [← Rat.num_div_den t, div_lt_one hd'] at this
      exact_mod_cast this
    obtain ⟨A, B, hAB⟩ := Rat.isCoprime_num_den t
    set p : ℤ := t.den - t.num with hp
    set q : ℤ := t.num with hq
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hdet : p * B - q * (-(A + B)) = 1 := by
      rw [hp]
      linear_combination hAB
    have hτ : (q : ℝ) / ((p : ℝ) + q) = (t : ℝ) := by
      rw [hp, hq, Rat.cast_def t]
      push_cast
      ring_nf
    set δ₀ : ℝ := 1 / (|((-(A + B) : ℤ) : ℝ)| + |(B : ℝ)| + 1) with hδ₀
    have hδ₀pos : 0 < δ₀ := by positivity
    refine saving_of_sector Q hd hN hI p q (-(A + B)) B (Or.inl hdet) 0 δ₀ false hδ₀pos ?_
      (Or.inl rfl) _ fun δ hδ => ?_
    · rintro ⟨n, u⟩ ⟨hn, hc, -⟩
      simp only [zero_mul, sub_zero] at hn hc
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hc' : |(u : ℝ)| * (|((-(A + B) : ℤ) : ℝ)| + |(B : ℝ)| + 1) ≤ n := by
        rw [hδ₀, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hc
        exact hc
      have hau := abs_nonneg (u : ℝ)
      have key : ∀ (c : ℤ) (m : ℤ), 1 ≤ m → |(c : ℝ)| * |(u : ℝ)| ≤ n →
          0 ≤ m * n + c * u := by
        intro c m hm hcu
        have h1 : (0 : ℝ) ≤ (m : ℝ) * n + c * u := by
          have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have h2 : -(|(c : ℝ)| * |(u : ℝ)|) ≤ (c : ℝ) * u := by
            rw [← abs_mul]
            exact neg_abs_le _
          nlinarith
        exact_mod_cast h1
      refine ⟨key _ p hp1 ?_, key _ q hq1 ?_⟩
      · nlinarith [abs_nonneg (B : ℝ), abs_nonneg ((-(A + B) : ℤ) : ℝ)]
      · nlinarith [abs_nonneg (B : ℝ), abs_nonneg ((-(A + B) : ℤ) : ℝ)]
    · obtain ⟨δ', hδ', hg⟩ := mem_cone_of_dir p q (-(A + B)) B (by omega) (Or.inl hdet) δ hδ
      exact ⟨δ', hδ', fun w hw hdw => hg w hw (by rw [hτ]; exact hdw)⟩

/-! ## Gluing over directions and the contradiction -/

/-- **Global power saving.** The number of quadrant points with value at most `N` is bounded by
a power of `N` with exponent less than one. -/
theorem global_saving (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree = 5) (hN : NatValued Q)
    (hI : InjOnQuadrant Q) : PowerSaving (valR Q) Set.univ := by
  have hmain : PowerSaving (valR Q) {w | 0 < w.1 + w.2 ∧ dir w ∈ Set.Icc (0 : ℝ) 1} := by
    refine isCompact_Icc.induction_on
      (p := fun T : Set ℝ => PowerSaving (valR Q) {w | 0 < w.1 + w.2 ∧ dir w ∈ T}) ?_ ?_ ?_ ?_
    · exact PowerSaving.empty.mono fun w hw => hw.2
    · intro T T' hTT' hT'
      exact hT'.mono fun w hw => ⟨hw.1, hTT' hw.2⟩
    · intro T T' hT hT'
      exact (hT.union hT').mono fun w hw => hw.2.elim (fun h => Or.inl ⟨hw.1, h⟩)
        (fun h => Or.inr ⟨hw.1, h⟩)
    · intro τ₀ hτ₀
      obtain ⟨δ, hδ, hps⟩ := local_saving Q hd hN hI τ₀ hτ₀
      refine ⟨Metric.ball τ₀ δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hδ), ?_⟩
      exact hps.mono fun w hw => ⟨hw.1, by simpa [Real.dist_eq] using hw.2⟩
  have hzero : PowerSaving (valR Q) {((0, 0) : ℕ × ℕ)} :=
    PowerSaving.of_finite (Set.finite_singleton _)
  refine (hzero.union hmain).mono fun w _ => ?_
  rcases Nat.eq_zero_or_pos (w.1 + w.2) with h0 | hpos
  · left
    exact Prod.ext (by simp; omega) (by simp; omega)
  · right
    have hs : (0 : ℝ) < (w.1 : ℝ) + w.2 := by exact_mod_cast hpos
    refine ⟨hpos, div_nonneg (Nat.cast_nonneg _) hs.le, ?_⟩
    rw [dir, div_le_one hs]
    linarith [(Nat.cast_nonneg w.1 : (0 : ℝ) ≤ w.1)]

/-- A rational polynomial of total degree five is not a pairing polynomial. -/
theorem quintic_not_pairing (Q : MvPolynomial (Fin 2) ℚ) (hd : Q.totalDegree = 5)
    (h : Pairing Q) : False := by
  obtain ⟨hN, hI, hS⟩ := (pairing_iff Q).1 h
  have hglob := global_saving Q hd hN hI
  choose val hval using hN
  refine not_surjective_of_powerSaving (fun w => val w.1 w.2) (fun n => ?_) ?_
  · obtain ⟨x, y, hxy⟩ := hS n
    refine ⟨(x, y), ?_⟩
    rw [hval x y] at hxy
    exact_mod_cast hxy
  · have e : (fun w : ℕ × ℕ => ((val w.1 w.2 : ℕ) : ℝ)) = valR Q := by
      funext w
      rw [valR, hval w.1 w.2]
      norm_cast
    rw [e]
    exact hglob

end FueterPolya.DegreeFive

namespace FueterPolya

open DegreeFive in
/-- A pairing polynomial over `ℝ` does not have total degree five.  This proof is independent of
the general odd-degree argument: it goes through the direction-by-direction analysis of quintic
coefficient tables. -/
theorem not_pairing_of_totalDegree_eq_five (P : MvPolynomial (Fin 2) ℝ) (h : Pairing P) :
    P.totalDegree ≠ 5 := by
  intro h5
  obtain ⟨Q, rfl⟩ := exists_rat_of_natValued P ((pairing_iff P).1 h).1
  rw [totalDegree_map_rat] at h5
  rw [pairing_map_iff] at h
  exact quintic_not_pairing Q h5 h

end FueterPolya

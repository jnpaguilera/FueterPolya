# Pairing polynomials: the Fueter–Pólya problem in odd degree

A Lean 4 / mathlib formalization of the following theorem.

> **Theorem.** A polynomial `P ∈ ℝ[x, y]` whose evaluation restricts to a bijection
> `ℕ × ℕ → ℕ` (a *pairing polynomial*) cannot have odd total degree.

The full Fueter–Pólya conjecture is **not** proved here: even degrees `≥ 4` are not covered. The case d = 2 is formalized separately, as are the cases d = 3 and d = 5.

The proof relies only on elementary algebra, analysis, Diophantine approximation and
lattice-point counting.

## Main statements

All in the namespace `FueterPolya`.

| Declaration | Statement | File |
| --- | --- | --- |
| `not_odd_totalDegree_of_pairing` | `Pairing P → ¬ Odd P.totalDegree` | `FueterPolya/Odd/Main.lean` |
| `not_pairing_of_odd_totalDegree_gt_one` | `Odd P.totalDegree → 1 < P.totalDegree → ¬ Pairing P` | `FueterPolya/Odd/Main.lean` |
| `eq_cantor_or_even_totalDegree_of_pairing` | `Pairing P → P = cantorX ∨ P = cantorY ∨ (Even P.totalDegree ∧ 4 ≤ P.totalDegree)` | `FueterPolya/Summary.lean` |
| `fueterPolyaConjecture_of_even` | the conjecture follows from the exclusion of even degrees `≥ 4` | `FueterPolya/Summary.lean` |
| `fueterPolya_quadratic` | `Pairing P → P.totalDegree ≤ 2 → P = cantorX ∨ P = cantorY` | `FueterPolya/Reduction.lean` |
| `pairing_cantorX`, `pairing_cantorY` | the Cantor polynomials are pairing polynomials | `FueterPolya/Cantor.lean` |
| `not_pairing_of_totalDegree_eq_three` | `Pairing P → P.totalDegree ≠ 3` (separate direct proof) | `FueterPolya/DegreeThree/Main.lean` |
| `not_pairing_of_totalDegree_eq_five` | `Pairing P → P.totalDegree ≠ 5` (separate direct proof) | `FueterPolya/DegreeFive/Main.lean` |

Here `P : MvPolynomial (Fin 2) ℝ`, and

```lean
def Pairing (P : MvPolynomial (Fin 2) R) : Prop :=
  Set.BijOn (fun v => eval v P) (quadrant R) (Set.range ((↑) : ℕ → R))
```

where `quadrant R` is the set of points with natural-number coordinates
(`FueterPolya/Defs.lean`).

## Separate proofs by degree

Besides the general odd-degree theorem, the cases d = 2, d = 3 and d = 5 each have their own
proof, where d is the total degree. The proofs for d = 3 and d = 5 do not use the general
theorem, so those two degrees are proved twice. All paths are under `FueterPolya/`.

| Case | Main theorem | Files specific to it | Shared files it also uses |
| --- | --- | --- | --- |
| d ≤ 2 | `fueterPolya_quadratic` in `Reduction.lean` | `Quadratic/` (7 files), `Reduction.lean`, `LowDegree.lean`, `Cantor.lean` | `Defs`, `Basic`, `RationalDescent`, `Affine` |
| d = 3 | `not_pairing_of_totalDegree_eq_three` in `DegreeThree/Main.lean` | `DegreeThree/` (5 files) | `Defs`, `Basic`, `RationalDescent`, `Affine` |
| d = 5 | `not_pairing_of_totalDegree_eq_five` in `DegreeFive/Main.lean` | `DegreeFive/` (24 files) | `Defs`, `Basic`, `RationalDescent`, `Affine`, `Progression` |
| all odd d | `not_odd_totalDegree_of_pairing` in `Odd/Main.lean` | `Odd/` (31 files), `Analysis/` (3), `Branches/` (8), `Auxiliary/` (5) | `Defs`, `Basic`, `RationalDescent`, `Affine`, `LowDegree`, `Progression` |

The case d ≤ 2 is the classification: a pairing polynomial of total degree at most two is one
of the two Cantor polynomials. `Cantor.lean` also proves the converse, that both Cantor
polynomials are pairing polynomials. `Summary.lean` combines the d ≤ 2 case with the general
odd-degree theorem.

## Layout

- `Defs`, `Basic`, `Cantor` — definitions; the Cantor polynomials are pairing polynomials.
- `RationalDescent`, `Affine`, `LowDegree`, `Progression` — a natural-valued polynomial has
  rational coefficients; degree at most one is impossible; arithmetic-progression lemmas.
- `Quadratic/`, `Reduction` — the quadratic classification.
- `DegreeThree/` — a self-contained proof for degree three, independent of `Odd/`.
- `DegreeFive/` — a self-contained proof for degree five, independent of `Odd/`: a power-saving
  count by cases on the zero directions of the leading form (rational directions by order of
  vanishing, irrational directions through a quadratic factor and Pell orbits).
- `Analysis/`, `Branches/`, `Auxiliary/`, `Odd/` — the general odd-degree theorem: a
  power-saving count of lattice points with `P ≤ N`, by induction over Newton-polygon faces in
  polynomial charts, with divided differences on real algebraic branches.
- `Summary` — the combined statements above.

## Building

Pinned to Lean `v4.37.0` and the mathlib commit recorded in `lakefile.toml` and
`lake-manifest.json`.

From this directory (`odd-degree/`):

```
lake exe cache get   # optional: prebuilt mathlib
lake build
```

Every declaration is proved in full: no `sorry`, no added axioms. `#print axioms` on the main
statements reports only `propext`, `Classical.choice` and `Quot.sound`.

## Acknowledgements

The Lean formalization was carried out with Claude (Anthropic), prompted by the author. It is built with [Lean 4](https://lean-lang.org) and
[mathlib](https://github.com/leanprover-community/mathlib4), both released under the Apache 2.0
license.

## Copyright

Copyright © 2026 J. P. Aguilera. All rights reserved.

Do feel free to get in touch if you want to use the code, however. A later release will publish the code and pdf under a more permissive license.

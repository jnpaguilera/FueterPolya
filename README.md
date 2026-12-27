# FueterPolya, v0.1

Lean 4 / mathlib formalizations around the Fueter–Pólya conjecture: the only polynomial bijections `ℕ × ℕ → ℕ` are the two Cantor polynomials
`(x + y)(x + y + 1)/2 + x` and `(x + y)(x + y + 1)/2 + y`. 

- The conjecture for polynomials of degree d = 2 was solved by Fueter and Pólya in 1923. 
- The cases d = 3 and d = 4 were solved by Lew and Rosenberg in 1978. 
- On October 7th 2026, the author obtained a proof of the case d = 5 using GPT-6 ASTRA.
- On December 7th 2026, Alpöge announced a proof of the Fueter–Pólya conjecture and of the Lang–Vojta conjecture.
- Independently on December 11th 2026, the author completed a proof of Fueter–Pólya for polynomials of odd degree, as well as a proof of the conjecture for even degrees conditioned on the Lang–Vojta conjecture, using GPT-6.2 ASTRA.
- On December 12th 2026, OpenAI released a proof of the Lang–Vojta conjecture, and Alpöge–Anonymous–Claude released their proofs of Lang–Vojta and Fueter–Pólya. 

I have no interest in claiming priority and that's not my intention, but I'm uploading this proof because it might be of independent interest, particularly given the elementary tools the odd-degree case relies on.

## Contents of v0.1

- [`odd-degree/`](odd-degree/) — a complete, self-contained Lean project proving that such a
  polynomial cannot have odd total degree, together with separate proofs for the cases d = 2, d = 3, and d = 5. See its [README](odd-degree/README.md) for the statements and for build
  instructions.

The repository does not yet contain a proof of the full conjecture: even degrees `≥ 4` are not covered. It also does not yet contain any natural-language proofs.

## Relation to the Alpöge–Anonymous–Claude proof

Both proofs count the points `(x, y)` of `ℕ × ℕ` with `P(x, y) ≤ N`, region by region, following the Newton polygon of `P`; a bijection onto `ℕ` needs at least `N + 1` such points, so a count below that is a contradiction. The shared ingredients are: windows around roots of face polynomials, coordinate changes by shears and swaps, a derivative-based count, and the fact that nonnegativity forces positive roots of face polynomials to have even multiplicity.

They differ in how they count near those roots. The Alpöge–Anonymous–Claude proof uses a Jacobian bound at integer points, derived from a Vojta-type height inequality, and a bound for integer points on a fixed curve. The proof here uses rows, an auxiliary polynomial with an elementary count on the resulting curve, and divided differences with Liouville's inequality. This works because in odd degree the even multiplicity leaves a gap in the weights; it does not extend to even degrees. The proof here relies only on elementary algebra, analysis, Diophantine approximation and lattice-point counting.

This comparison is based on a partial reading of the [readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude) of the release (commit `d4095ec`), not on a full study of it.

## Future plans

The author eventually plans to:

- Produce a human-written account of the proof for odd degrees and add the pdf to this repository.

Later: 

- Add to this repository a Lean proof of the conjecture for even degrees and produce a human-written account of it.

## Acknowledgements

The Lean formalization was carried out with Claude (Anthropic), prompted by the author. It is built with [Lean 4](https://lean-lang.org) and
[mathlib](https://github.com/leanprover-community/mathlib4), both released under the Apache 2.0
license.

## Copyright

Copyright © 2026 J. P. Aguilera. All rights reserved.

Do feel free to get in touch if you want to use the code, however. A later release will publish the code and pdf under a more permissive license.

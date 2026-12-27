import FueterPolya.Odd.Top
import FueterPolya.Odd.Tree.Induction
import FueterPolya.Odd.GapFace.Main

/-!
# Odd degree: the chain from the middle range of the gap-face lemma
-/

namespace FueterPolya

/-- An injective natural-valued rational polynomial of odd total degree at least three is not
surjective onto the natural numbers, given the middle range of the gap-face lemma. -/
theorem not_surjOn_of_odd_of_middle (P : Poly2) (hN : NatValued P) (hI : InjOnQuadrant P)
    (hodd : Odd P.totalDegree) (h3 : 3 ≤ P.totalDegree) (hM : GapFaceMiddleStatement P) :
    ¬ SurjOnQuadrant P :=
  have hG : GapFaceStatement P := gapFaceStatement_of_middle P hN hI hM
  not_surjOn_of_odd P hN hI hodd h3 (treeStatement_of_gapFace P hN hI hG) hG

end FueterPolya

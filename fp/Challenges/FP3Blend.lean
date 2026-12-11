import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.E1.Binary64

/-! FP3 blend statement. The two products and following sum are part of the frozen type. -/

set_option warningAsError false

namespace CFDLeanFP.BurgersFE

open CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori

/-- A priori rounding bound for two binary64 products followed by their sum. -/
def blendBound (amplitude a b : ℚ) : Bound :=
  ((Bound.input |a|).product (Bound.input amplitude)).sum
    ((Bound.input |b|).product (Bound.input amplitude))

theorem blend_cell_finite {aWord bWord xWord yWord : Float} {a b x y amplitude : ℚ}
    (decodeA : E1.value aWord = some a) (decodeB : E1.value bWord = some b)
    (decodeX : E1.value xWord = some x) (decodeY : E1.value yWord = some y)
    (boundX : |x| ≤ amplitude) (boundY : |y| ≤ amplitude)
    (safe : (blendBound amplitude a b).peak ≤ maxFinite) :
    (aWord*xWord).isFinite = true ∧ (bWord*yWord).isFinite = true ∧
      ∃ output, E1.value ((aWord*xWord) + (bWord*yWord)) = some output ∧
        |output - (a*x + b*y)| ≤ (blendBound amplitude a b).error := sorry

end CFDLeanFP.BurgersFE

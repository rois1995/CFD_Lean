import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.E1.SSPRK3

namespace CFDLean.Exec.FV.Contracts.APriori

open E1.SSPRK3

/-- Bounds for the FE operator and each blend, in tableau evaluation order. -/
structure SSPRK3Bounds where
  euler : Bound
  middle : Bound
  final : Bound

/-- Each blend performs two binary64 products followed by their sum. -/
def blendBound (amplitude a b : ℚ) : Bound :=
  ((Bound.input |a|).product (Bound.input amplitude)).sum
    ((Bound.input |b|).product (Bound.input amplitude))

def ssprk3Bounds (amplitude width timeCap : ℚ) : SSPRK3Bounds :=
  ⟨forwardEuler amplitude width timeCap, blendBound amplitude (3/4) (1/4),
    blendBound amplitude thirdQ twoThirdsQ⟩

def SSPRK3Bounds.stageBudgets (b : SSPRK3Bounds) : Budgets :=
  let D := b.euler.error
  ⟨D, D, b.middle.error, D, b.final.error⟩

def SSPRK3Bounds.growth (b : SSPRK3Bounds) : ℚ :=
  3 * b.euler.error + b.middle.error + b.final.error

def SSPRK3Bounds.localAllowance (b : SSPRK3Bounds) (amplitude : ℚ) : ℚ :=
  localBudget amplitude b.stageBudgets

end CFDLean.Exec.FV.Contracts.APriori

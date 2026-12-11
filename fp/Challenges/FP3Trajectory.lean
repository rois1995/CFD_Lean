import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.E1.SSPRK3
import CFDLean.Exec.E1.RestartArithmetic

/-! FP3 trajectory contract against the exact SSPRK3 schedule. -/

set_option warningAsError false

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec FV.Contracts.APriori
open E1 E1.Interval E1.SSPRK3 Burgers.Rusanov

def blendBound (amplitude a b : ℚ) : Bound :=
  ((Bound.input |a|).product (Bound.input amplitude)).sum
    ((Bound.input |b|).product (Bound.input amplitude))

/-- An array is the binary64 representation of a fixed number of rational cells. -/
structure DecodedCells {n : Nat} (words : Array Float) (q : Fin n → ℚ) : Prop where
  size : words.size = n
  word : ∀ i, words[i.val]?.bind E1.value = some (q i)

def stageBudgets (A d T : ℚ) : Budgets :=
  let D := (forwardEuler A d T).error
  ⟨D, D, (blendBound A (3/4) (1/4)).error, D, (blendBound A thirdQ twoThirdsQ).error⟩

def stageGrowth (A d T : ℚ) : ℚ :=
  let b := stageBudgets A d T
  3*b.e1+b.r2+b.r3

/-- The box and weighted error bound hold at every prefix of the decoded SSPRK3 schedule. -/
theorem ssprk3_trajectory_prefix {n : Nat} [NeZero n] {width : Float} {d A T B₀ : ℚ}
    (steps K : Nat) (count : steps ≤ K) (native : Nat → Array Float) (dt : Nat → Float)
    (times : Nat → ℚ) (initial : Fin n → ℚ)
    (inputDecoded : DecodedCells (native 0) initial) (initialBound : ∀ i, |initial i| ≤ B₀)
    (w : E1.value width = some d) (hd : 0 < d) (hA : 0 ≤ A) (nonnegCap : 0 ≤ T)
    (schedule : ∀ j < steps, E1.value (dt j) = some (times j) ∧ 0 ≤ times j ∧ times j ≤ T)
    (observed : ∀ j < steps,
      native (j+1) = (observe width (dt j) (native j) (stageBudgets A d T)).output)
    (feSafe : (forwardEuler A d T).peak ≤ maxFinite)
    (midSafe : (blendBound A (3/4) (1/4)).peak ≤ maxFinite)
    (endSafe : (blendBound A thirdQ twoThirdsQ).peak ≤ maxFinite)
    (cap : 4*A*T ≤ d) (retained : B₀ + (K : ℚ)*stageGrowth A d T ≤ A)
    (words : kernelCoefficientWords = coefficientWords) (k : Nat) (within : k ≤ steps) :
    let exactState := exactTrajectory (d : ℝ) (fun j => (times j : ℝ)) (Restart.real initial) k
    ∃ qs : Fin n → ℚ, DecodedCells (native k) qs ∧
      (∀ i, |qs i| ≤ B₀ + (k : ℚ)*stageGrowth A d T) ∧
      exactState ∈ Box n (B₀ : ℝ) ∧
      (d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤
        (k : ℝ) * n * (d : ℝ) * (localBudget A (stageBudgets A d T) : ℝ) := sorry

end CFDLeanFP.BurgersFE

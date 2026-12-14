import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.E1.SSPRK3
import CFDLean.Exec.E1.RestartArithmetic

/-! FP3 staged observation and exact-step bound. The comparator follows the budget and
word representation definitions in the type of the theorem. -/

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

/-- All five outputs of the binary64 SSPRK3 observation are finite and obey the stage bounds. -/
theorem step_bound {n : Nat} [NeZero n] {old : Array Float} {u : Fin n → ℚ}
    {width dt : Float} {d t A T M : ℚ} (decoded : DecodedCells old u)
    (inputBound : ∀ i, |u i| ≤ M) (hM : 0 ≤ M) (hA : 0 ≤ A) (nonnegCap : 0 ≤ T)
    (w : E1.value width = some d) (time : E1.value dt = some t)
    (ht : 0 ≤ t) (hT : t ≤ T) (hd : 0 < d)
    (feSafe : (forwardEuler A d T).peak ≤ maxFinite)
    (midSafe : (blendBound A (3/4) (1/4)).peak ≤ maxFinite)
    (endSafe : (blendBound A thirdQ twoThirdsQ).peak ≤ maxFinite)
    (cap : 4*A*T ≤ d) (retained : M + stageGrowth A d T ≤ A)
    (words : kernelCoefficientWords = coefficientWords) :
    let b := stageBudgets A d T
    let obs := observe width dt old b
    ∃ y₁ y₂ z y₃ final : Fin n → ℚ,
      DecodedCells obs.first y₁ ∧ DecodedCells obs.second y₂ ∧ DecodedCells obs.blend z ∧
      DecodedCells obs.third y₃ ∧ DecodedCells obs.output final ∧
      (∀ i, |y₁ i| ≤ M+b.e1) ∧ (∀ i, |y₂ i| ≤ M+2*b.e1) ∧
      (∀ i, |z i| ≤ M+2*b.e1+b.r2) ∧ (∀ i, |y₃ i| ≤ M+3*b.e1+b.r2) ∧
      (∀ i, |final i| ≤ M+stageGrowth A d T) ∧
      (d : ℝ) * Time.l1Distance (Restart.real final) (Restart.realStep .ssprk3 d t (Restart.real u)) ≤
        (n : ℝ) * (d : ℝ) * (localBudget A b : ℝ) := sorry

end CFDLeanFP.BurgersFE

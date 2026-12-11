import CFDLean.Exec.E1.Budget
import Init.Data.List.Scan.Lemmas

namespace CFDLean.Exec.E1

namespace Propagation

def stateOK (A : ℚ) (n : ℕ) (state : Array Float) : Bool :=
  decide (state.size = n) &&
    (state.mapM value).any fun qs => decide (qs.size = n ∧ ∀ i : Fin n, |qs[i.val]!| ≤ A)

def stepOKWith (step : Float → Float → Array Float → Array Float)
    (budgetOK : Float → Float → Array Float → ℚ → Bool)
    (dx dt : Float) (old next : Array Float) (b : ℚ) : Bool :=
  decide (next.map Float.toBits = (step dx dt old).map Float.toBits) && budgetOK dx dt old b

def stepOK (dx dt : Float) (old next : Array Float) (b : ℚ) : Bool :=
  stepOKWith eulerStepArray checkStep dx dt old next b

open FV1D.Compatibility in
def sharedStepOK (dx dt : Float) (old next : Array Float) (b : ℚ) : Bool :=
  stepOKWith uniformBurgersFirstOrder sharedCheckStep dx dt old next b

open FV1D.Compatibility in
theorem sharedPropagationStepOK_eq (dx dt : Float) (old next : Array Float) (b : ℚ) :
    sharedStepOK dx dt old next b = stepOK dx dt old next b := by
  simp only [sharedStepOK, stepOK, stepOKWith, sharedCheckStep_eq, eulerStepArray_eqGeneric]

def prefixBounds (dx : ℚ) (n : ℕ) (budgets : Array ℚ) : List ℚ :=
  budgets.toList.scanl (fun s b => s + (n : ℚ) * dx * b) 0

end Propagation

open Propagation

def checkPropagationWith
    (stageOK : Float → Float → Array Float → Array Float → ℚ → Bool)
    (dx dt A : Float) (states : Array (Array Float)) (budgets : Array ℚ) : Option (List ℚ) :=
  match value dx, value dt, value A with
  | some x, some t, some a =>
    let n := (states[0]?.getD #[]).size
    if decide (0 < n ∧ states.size = budgets.size + 1 ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) &&
        decide (∀ k : Fin states.size, stateOK a n states[k] = true) &&
        decide (∀ k : Fin budgets.size,
          stageOK dx dt (states[k.val]?.getD #[]) (states[k.val+1]?.getD #[]) budgets[k] = true) then
      some (prefixBounds x n budgets)
    else
      none
  | _, _, _ => none

/-- Check a binary64 trace and return exact weighted L¹ bounds for its prefixes. -/
def checkPropagation (dx dt A : Float) (states : Array (Array Float))
    (budgets : Array ℚ) : Option (List ℚ) :=
  checkPropagationWith stepOK dx dt A states budgets

def sharedCheckPropagation (dx dt A : Float) (states : Array (Array Float))
    (budgets : Array ℚ) : Option (List ℚ) :=
  checkPropagationWith sharedStepOK dx dt A states budgets

theorem sharedCheckPropagation_eq (dx dt A : Float) (states : Array (Array Float)) (budgets : Array ℚ) :
    sharedCheckPropagation dx dt A states budgets = checkPropagation dx dt A states budgets := by
  have same : sharedStepOK = stepOK := funext fun dx => funext fun dt =>
    funext fun old => funext fun next => funext fun budget => sharedPropagationStepOK_eq dx dt old next budget
  simp only [sharedCheckPropagation, checkPropagation, same]

end CFDLean.Exec.E1

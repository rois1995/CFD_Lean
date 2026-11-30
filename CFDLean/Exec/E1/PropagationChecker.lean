import CFDLean.Exec.E1.Budget
import Init.Data.List.Scan.Lemmas

namespace CFDLean.Exec.E1

namespace Propagation

def stateOK (A : ℚ) (n : ℕ) (state : Array Float) : Bool :=
  decide (state.size = n) &&
    (state.mapM value).any fun qs => decide (qs.size = n ∧ ∀ i : Fin n, |qs[i.val]!| ≤ A)

def stepOK (dx dt : Float) (old next : Array Float) (b : ℚ) : Bool :=
  decide (next.map Float.toBits = (eulerStepArray dx dt old).map Float.toBits) &&
    checkStep dx dt old b

def prefixBounds (dx : ℚ) (n : ℕ) (budgets : Array ℚ) : List ℚ :=
  budgets.toList.scanl (fun s b => s + (n : ℚ) * dx * b) 0

end Propagation

open Propagation

/-- Check a binary64 trace and return exact weighted L¹ bounds for its prefixes. -/
def checkPropagation (dx dt A : Float) (states : Array (Array Float))
    (budgets : Array ℚ) : Option (List ℚ) :=
  match value dx, value dt, value A with
  | some x, some t, some a =>
    let n := (states[0]?.getD #[]).size
    if decide (0 < n ∧ states.size = budgets.size + 1 ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) &&
        decide (∀ k : Fin states.size, stateOK a n states[k] = true) &&
        decide (∀ k : Fin budgets.size,
          stepOK dx dt (states[k.val]?.getD #[]) (states[k.val+1]?.getD #[]) budgets[k] = true) then
      some (prefixBounds x n budgets)
    else
      none
  | _, _, _ => none

end CFDLean.Exec.E1

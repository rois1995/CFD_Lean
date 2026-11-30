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
def checkPropagation (dx dt A : Float) (trace : Array (Array Float))
    (budgets : Array ℚ) : Option (List ℚ) := do
  let x ← value dx
  let t ← value dt
  let a ← value A
  let n := trace[0]!.size
  if decide (0 < n ∧ trace.size = budgets.size + 1 ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) &&
      decide (∀ k : Fin trace.size, stateOK a n trace[k] = true) &&
      decide (∀ k : Fin budgets.size, stepOK dx dt trace[k.val]! trace[k.val+1]! budgets[k] = true) then
    some (prefixBounds x n budgets)
  else
    none

end CFDLean.Exec.E1

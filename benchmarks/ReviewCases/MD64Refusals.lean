import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineChecker
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay

/-! Negative controls on the unchanged native decode and slot-bound arithmetic. -/

open Lean CFDLean.Exec CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV.Contracts.Multidimensional
open NativeReplay

private def exercise (trace : Json) : Except String Json := do
  let nonfiniteWord := Float.ofBits 0x7FF8000000000000
  match certifySlot 1 #[nonfiniteWord] #[constant 160 1] with
  | .error (.interval .nonfinite) => pure ()
  | _ => throw "nonfinite word was admitted"
  let words ← nativeRow 3 (← field trace "initial")
  let n := words.size / 3
  unless 5 ≤ n && words.size == 3*n do throw "unexpected control shape"
  let initial ← words.mapM floatValue
  let states := Array.ofFn fun i : Fin n =>
    triple (constant 1024 initial[3*i.val]!) (constant 1024 initial[3*i.val+1]!) (constant 1024 initial[3*i.val+2]!)
  let rows ← (← field trace "steps").getArr?
  let some first := rows[0]? | throw "unexpected empty control trace"
  let bound ← decodeStep 3 n first
  let dt ← floatValue bound.timestep
  let gamma ← floatValue (← rawWord (← field trace "gamma_word"))
  let eps ← floatValue (← rawWord (← field trace "weno_epsilon_word"))
  let enclosures ← (intervalEulerLineStages .weno (constant 1024 (1 / (n : ℚ))) (constant 1024 gamma)
    (constant 1024 eps) (constant 1024 dt) states).mapError refusalCode
  let _ ← (certifySlot (1 / (n : ℚ)) bound.slots[4] (packEuler enclosures[4])).mapError refusalCode
  let tiny : ℚ := 1 / 2^100
  let tight := certifySlotWithLimits (1 / (n : ℚ)) ⟨tiny, tiny⟩ tiny
    bound.slots[4] (packEuler enclosures[4])
  match tight with
  | .error (.interval .widthBudget) | .error (.interval .errorBudget) | .error .componentBudget => pure ()
  | _ => throw "tight width and error budgets were admitted"
  return Json.mkObj [("nonfinite_word", toJson "nonfinite-word"), ("tight_weno_slot", toJson "budget-exceeded"),
    ("tight_limit", toJson (toString tiny)), ("prefix", toJson (1 : Nat)), ("produced_slot", toJson (4 : Nat))]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the successful native Euler line WENO trace")
  IO.println (← IO.ofExcept (exercise (← readJson path))).compress

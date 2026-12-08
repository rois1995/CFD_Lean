import CFDLean.Exec.E1.SharedInterval
import Lean.Data.Json

open CFDLean.Exec
open CFDLean.Exec.E1.Interval

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked {α : Type} (value : Except Failure α) : IO α :=
  match value with
  | .ok result => pure result
  | .error failure => throw (IO.userError s!"unexpected arithmetic failure: {repr failure}")

private def endpoints (method : Method) : IO (Array (Array (String × String))) := do
  let adapter := sharedBurgersAdapter method 80 3 3
  let dt : Array ℚ := if method == .forwardEuler then #[1/4, 1/4, 1/4] else #[1/4, 1/8]
  let mut box ← #[1, 2, 0].mapM fun q => checked (singleton q)
  let mut trace := #[]
  for step in dt do
    box ← checked (adapter.enclose step box)
    trace := trace.push (box.map fun cell => (toString cell.lo, toString cell.hi))
  return trace

private def controls : IO Unit := do
  let one ← checked (singleton 1)
  let touching ← checked (round 80 0 (1/3))
  let crossing ← checked (round 80 (-1/3) (1/3))
  for denominator in #[touching, crossing] do
    match div 80 one denominator with
    | .error .undefinedDivision => pure ()
    | _ => throw (IO.userError "division accepted a denominator containing zero")
  let hull ← checked (maximum 80 touching crossing)
  let magnitude ← checked (absolute 80 crossing)
  require (hull.lo == 0 && hull.hi == touching.hi && magnitude.lo == 0 &&
    magnitude.hi == crossing.hi) "outward max or absolute value differs at zero"
  let big : ℚ := 2^200
  let initial ← #[big, 0, 0].mapM fun q => checked (singleton q)
  let fe := sharedBurgersAdapter .forwardEuler 80 1 1
  let ssp := sharedBurgersAdapter .ssprk3 80 1 1
  let first ← checked (fe.enclose 1 initial)
  let second ← checked (fe.enclose 1 first)
  let embed (box : Array E1.Interval.Dyadic) : Array (Eval 80) := box.map fun i => ⟨.ok i⟩
  let blend ← checked (collect (axpby Scalar.threeQuarters (embed initial)
    Scalar.quarter (embed second)))
  match fe.enclose 1 blend, ssp.enclose 1 initial with
  | .error .endpointLimit, .error .endpointLimit => pure ()
  | _, _ => throw (IO.userError "SSPRK3 did not preserve the third FE stage's arithmetic failure")

def main : IO Unit := do
  controls
  let fe ← endpoints .forwardEuler
  let ssp ← endpoints .ssprk3
  IO.println (Lean.Json.compress (Lean.Json.mkObj [
    ("FE", Lean.toJson fe), ("SSPRK3", Lean.toJson ssp),
    ("zero_boundary", .bool true), ("late_stage_failure", .bool true)]))

import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.LongHorizon.Basis
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.NativeChecks

/-! Installed controls for the arithmetic operations used by F6 replay. -/

open Lean CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV.Contracts
open LongHorizon
open scoped Matrix

private def interval (lower upper : ℚ) : Eval 160 :=
  ⟨round 160 lower upper⟩

private def checkSign (value : Eval 160) (nativePositive : Bool) : Except ArithmeticRefusal Unit :=
  (HighOrderBinary64.checkBranch value nativePositive).mapError fun
    | .interval error => ArithmeticRefusal.interval error
    | .branchMismatch => ⟨.numerical, "native-branch-mismatch", some 0⟩
    | .certificateCfl => ⟨.inconclusive, "interval-inconclusive", some 0⟩

private def selectControl (name : String) : Except ArithmeticRefusal Unit :=
  match name with
  | "overlap-budget" =>
    (checkedFrame 1 0 #[0] #[interval 0 (1/2^25)]).map fun _ => ()
  | "proved-error" =>
    (checkedFrame 1 0 #[0] #[interval (1/2^20) (1/2^20)]).map fun _ => ()
  | "cfl-overlap" =>
    (requireUpper ⟨1/4, 3/4⟩ (1/2) "cfl" 0).map fun _ => ()
  | "floor-overlap" =>
    (requireLower ⟨0, 2 * eulerMargin⟩ eulerMargin "density-margin" 0).map fun _ => ()
  | "basis-singular" =>
    ((changeBoxBasis (⟨0, 0⟩ : Basis 2) (fun _ => interval 0 0)).map fun _ => ()).mapError
      fun reason => ⟨.invalid, reason, none⟩
  | "branch-mismatch" => checkSign (interval 1 2) false
  | "branch-undecided" => checkSign (interval (-1) 1) true
  | _ => .error ⟨.invalid, "unsupported-control", none⟩

def main (args : List String) : IO UInt32 := do
  let ["--control", name] := args | do
    IO.eprintln "usage: cfdlean-f6-replay --control NAME"
    return 2
  match selectControl name with
  | .ok () =>
    IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)), ("control", toJson name),
      ("status", toJson "accepted")]).compress
    return 0
  | .error failure =>
    let (status, code) : String × UInt32 := match failure.kind with
      | .invalid => ("invalid", 2)
      | .numerical => ("refused", 1)
      | .inconclusive => ("inconclusive", 3)
      | .resource => ("resource-exhausted", 4)
    IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)), ("control", toJson name),
      ("status", toJson status), ("reason", toJson failure.reason)]).compress
    return code

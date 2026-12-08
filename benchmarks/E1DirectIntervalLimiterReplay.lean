import CFDLean.Exec.E1.SharedIntervalLimiter
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval Lean

private def lateAudit : IO Unit := do
  -- Use the original binary64 values as singleton intervals.
  let words : Array Float := #[0.3, 0.3, 0.3, 0.3, 0.3, 0.7]
  let some values := words.mapM E1.value | throw (IO.userError "nonfinite plateau")
  let .ok initial := values.mapM singleton | throw (IO.userError "invalid plateau singleton")
  let u := initial.map (fun d => Eval.mk (p := 80) (.ok d))
  let dx : Eval 80 := ⟨singleton 3⟩
  let dt : Eval 80 := ⟨singleton (1/4)⟩
  let .ok first := sharedAuditedStep .vanAlbada .forwardEuler dx dt u
    | throw (IO.userError "first FE audit rejected")
  let .ok _ := collect first | throw (IO.userError "first FE enclosure failed")
  match audit .vanAlbada first, sharedAuditedStep .vanAlbada .ssprk3 dx dt u with
  | .error .undecidedSign, .error .undecidedSign => pure ()
  | _, _ => throw (IO.userError "second FE audit did not reject the plateau")

private def measureChecker (legacy : Bool) : IO Unit := do
  let n := 4096
  let count := 64
  let initial := Array.ofFn fun i : Fin n => 1 + (i.val % 64).toFloat / 128
  let dx : Float := 1 / n.toFloat
  let dt : Float := 1 / 268435456
  let mut old := initial
  let mut trace := #[]
  for _ in [:count] do
    let next := sharedMusclStep .vanAlbada .ssprk3 dx dt old
    trace := trace.push (⟨dt, next⟩ : Step)
    old := next
  let limits : Limits := ⟨1/2^40, 1/2^40⟩
  let checker := if legacy then checkMuscl else checkSharedMuscl
  let start ← IO.monoNanosNow
  let result := checker .vanAlbada .ssprk3 count limits dx initial trace
  let elapsed := (← IO.monoNanosNow) - start
  let .ok summaries := result | throw (IO.userError "cost fixture rejected")
  unless summaries.length == count + 1 do throw (IO.userError "cost summaries incomplete")
  let words := trace.map fun step => step.output.map (fun x => toString x.toBits.toNat)
  let reports := summaries.map fun row => toJson (toString row.width, toString row.error)
  IO.println (Json.mkObj [("checker_ns", toJson elapsed), ("summaries", toJson reports),
    ("words", toJson words), ("cells", toJson n), ("steps", toJson count),
    ("precision", toJson musclPrecision), ("late_stage_failure", .bool true)]).compress

def main (args : List String) : IO Unit := do
  lateAudit
  match args with
  | ["--legacy"] => measureChecker true
  | ["--measure"] => measureChecker false
  | [] => IO.println "second FE audit rejected the plateau"
  | _ => throw (IO.userError "usage: e1DirectIntervalLimiterReplay [--legacy | --measure]")

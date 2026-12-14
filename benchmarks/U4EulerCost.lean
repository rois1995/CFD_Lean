import CFDLean.Exec.E1.EulerIntervalTrajectory
import Lean.Data.Json

open Lean CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.Interval CFDLean.Exec.FV1D

private structure WordsStep where
  dt : Nat
  output : Array Nat
  deriving FromJson

private structure Trace where
  method : String
  dx : Nat
  gamma : Nat
  cfl : Nat
  cflMax : Nat
  initial : Array Nat
  count : Nat
  widthBudget : Int × Nat
  errorBudget : Int × Nat
  steps : Array WordsStep
  deriving FromJson

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def word (n : Nat) : IO Float := do
  require (n < 2^64) "invalid binary64 word"
  return Float.ofBits n.toUInt64

private def budget (parts : Int × Nat) : IO Rat := do
  require (parts.2 != 0) "zero budget denominator"
  return (parts.1 : Rat) / parts.2

@[noinline] private def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := f ()
  return (result, (← IO.monoNanosNow) - start)

private def observeChecker : Except Rejection (List Summary) → IO Json
  | .error e => pure (Json.mkObj [("status", toJson "rejected"),
      ("reason", toJson ((reprStr e.reason).splitOn ".").getLast!), ("step", toJson e.step)])
  | .ok values => pure (Json.mkObj [("status", toJson "accepted"), ("summaries", toJson (values.map fun r =>
      Json.mkObj [("width", toJson (toString r.width)), ("bound", toJson (toString r.error))]))])

private def measureCase
    (archive : Json) (label : String) : IO Unit := do
  let row ← IO.ofExcept (archive.getObjVal? label)
  let t : Trace ← IO.ofExcept (fromJson? (← IO.ofExcept (row.getObjVal? "trace")))
  let method ← match t.method with
    | "fe" => pure Method.forwardEuler
    | "ssprk3" => pure Method.ssprk3
    | _ => throw (IO.userError "unrecognized Euler method")
  let params : EulerParameters Float := ⟨← word t.dx, ← word t.gamma, ← word t.cfl, ← word t.cflMax⟩
  let initial ← t.initial.mapM word
  let limits : Limits := ⟨← budget t.widthBudget, ← budget t.errorBudget⟩
  let steps : Array Step ← t.steps.mapM fun step => do
    return ⟨← word step.dt, ← step.output.mapM word⟩
  let run := fun _ => checkSharedEuler method t.count limits params initial steps
  let expected ← IO.ofExcept (row.getObjVal? "result")
  require ((← observeChecker (run ())) == expected) s!"{label}: warm-up result differs"
  let (result, elapsed) ← timed run
  require ((← observeChecker result) == expected) s!"{label}: timed result differs"
  IO.println (Json.mkObj [("case", toJson label), ("ns", toJson elapsed), ("result", expected)]).compress

def main (args : List String) : IO Unit := do
  let "--whole-shared" :: path :: cases := args | throw (IO.userError
    "usage: U4EulerCost --whole-shared ARCHIVE CASE...")
  require (!cases.isEmpty) "at least one Euler case is required"
  let archive ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let shared ← IO.ofExcept (archive.getObjVal? "shared")
  let traces ← IO.ofExcept (shared.getObjVal? "traces")
  for label in cases do
    measureCase traces label

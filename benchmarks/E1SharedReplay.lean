import CFDLean.Exec.E1.SharedStep
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.FV1D.Compatibility Lean

private def expectBudget (label : String) (dx dt : Float) (u : Array Float)
    (budget : Rat) (expected : Bool) : IO Unit := do
  unless checkStep dx dt u budget == expected do
    throw (IO.userError s!"shared E1 budget disagreement: {label}")

private def compareWords (label : String) (dx dt : Float) (u : Array Float) : IO (Array UInt64) := do
  let shared := (uniformBurgersFirstOrder dx dt u).map Float.toBits
  let legacy := (eulerStepArray dx dt u).map Float.toBits
  unless shared == legacy do
    throw (IO.userError s!"shared E1 word disagreement: {label}")
  return shared

def main : IO Unit := do
  let rounding := #[1, 2, 0]
  let budget : Rat := 1 / 6755399441055744
  let words ← compareWords "rounding" 3 1 rounding
  unless words == #[0x3feaaaaaaaaaaaab, 0x3ff1555555555556, 0x3ff1555555555555] do
    throw (IO.userError "shared E1 replay differs from the accepted independent words")
  expectBudget "rounding budget" 3 1 rounding budget true
  expectBudget "too small" 3 1 rounding (budget / 2) false
  expectBudget "zero budget" 3 1 rounding 0 false

  let signedZero := Float.ofBits 0x8000000000000000
  let tiny := Float.ofBits 1
  let checks := [
    ("singleton seam", (1 : Float), (0.125 : Float), #[3]),
    ("signed zero", 1, 0, #[signedZero, 0]),
    ("zero timestep", 1, 0, #[1, -2, 3]),
    ("finite underflow", 1, 1, #[tiny, 0, 0])]
  for (label, dx, dt, u) in checks do
    discard <| compareWords label dx dt u
  expectBudget "singleton" 1 0.125 #[3] 0 true
  expectBudget "signed zero" 1 0 #[signedZero, 0] 0 true
  expectBudget "zero timestep" 1 0 #[1, -2, 3] 0 true
  expectBudget "finite underflow" 1 1 #[tiny, 0, 0] ((2 : Rat) ^ (-2148 : Int)) true
  expectBudget "underflow without budget" 1 1 #[tiny, 0, 0] 0 false
  let negative := [
    ("empty state", (1 : Float), (0 : Float), #[], (0 : Rat)),
    ("zero width", 0, 0, #[1], 0),
    ("negative width", -1, 0, #[1], 0),
    ("negative timestep", 1, -1, #[1], 0),
    ("negative budget", 1, 0, #[1], -1),
    ("nonfinite state", 1, 0, #[Float.ofBits 0x7ff8000000000000], 1),
    ("nonfinite width", Float.ofBits 0x7ff0000000000000, 0, #[1], 1),
    ("overflow", 1, 0, #[Float.ofBits 0x7fefffffffffffff, 0], 1)]
  for (label, dx, dt, u, b) in negative do
    expectBudget label dx dt u b false

  IO.println (Json.compress (Json.mkObj [
    ("output_words", toJson (words.map UInt64.toNat)),
    ("extra_cases", toJson (checks.map (·.1))),
    ("rejected_cases", toJson (["too small", "zero budget", "underflow without budget"] ++ negative.map (·.1)))]))

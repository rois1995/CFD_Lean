import CFDLean.Exec.E1.PropagationChecker
import CFDLean.Exec.FV.SpatialCompatibility
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.FV1D.Compatibility Lean

private def trace (step : Array Float → Array Float) (initial : Array Float)
    (steps : Nat) : Array (Array Float) := Id.run do
  let mut states := #[initial]
  let mut state := initial
  for _ in [:steps] do
    state := step state
    states := states.push state
  return states

private def words (states : Array (Array Float)) : Array (Array UInt64) :=
  states.map (·.map Float.toBits)

private def compareTrace (label : String) (dx dt A : Float) (initial : Array Float) (steps : Nat)
    (budget weightedBudget : Rat) : IO (Array (Array Float) × Json) := do
  let legacy := trace (eulerStepArray dx dt) initial steps
  let shared := trace (uniformBurgersFirstOrder dx dt) initial steps
  let observed := words shared
  unless observed == words legacy do
    throw (IO.userError s!"E1P successor word mismatch: {label}")
  let budgets := Array.replicate steps budget
  let expected := (List.range (steps + 1)).map fun (k : Nat) => (k : Rat) * weightedBudget
  let some bounds := checkPropagation dx dt A shared budgets
    | throw (IO.userError s!"E1P rejected the shared trace: {label}")
  unless bounds == expected && checkPropagation dx dt A legacy budgets == some bounds do
    throw (IO.userError s!"E1P prefix bound mismatch: {label}")
  return (shared, Json.mkObj [
    ("output_words", toJson ((observed.extract 1 observed.size).map (·.map UInt64.toNat))),
    ("prefix_bounds", toJson (bounds.map fun b => s!"{b.num}/{b.den}"))])

def main : IO Unit := do
  let initial : Array Float := #[1, 2, 0]
  let budget : Rat := 1 / 4503599627370496
  let (states, short) ← compareTrace "three-step" 3 0.25 2 initial 3 budget (9 * budget)
  let expected : Array (Array UInt64) := #[
    #[0x3feeaaaaaaaaaaab, 0x3ffc555555555555, 0x3fd1555555555555],
    #[0x3fedaa38e38e38e4, 0x3ff9e28e38e38e39, 0x3fdd215555555555],
    #[0x3fecf709ca28086e, 0x3ff81a7740f14044, 0x3fe2d407b3f5770c]]
  unless words (states.extract 1 4) == expected do
    throw (IO.userError "E1P shared trace differs from the independent words")

  let (_, boundary) ← compareTrace "CFL boundary" 3 0.375 2 initial 1 0 0
  let longInitial : Array Float := Array.ofFn fun i : Fin 64 => ((i.val % 16).toFloat - 8) / 16
  let longBudget : Rat := 1 / 281474976710656
  let (_, long) ← compareTrace "64 cells, 256 steps" (1/64) (1/256) 1 longInitial 256 longBudget longBudget

  let infinity := Float.ofBits 0x7ff0000000000000
  let rejected := [
    ("CFL", checkPropagation 3 1 2 (trace (uniformBurgersFirstOrder 3 1) initial 3) (Array.replicate 3 budget)),
    ("box", checkPropagation 3 0 1 #[initial] #[]),
    ("nonfinite state", checkPropagation 3 0 2 #[#[infinity, 2, 0]] #[]),
    ("empty trace", checkPropagation 3 0 2 #[] #[]),
    ("state count", checkPropagation 3 0 2 #[initial] #[budget]),
    ("cell count", checkPropagation 3 0 2 #[initial, #[1, 2]] #[budget]),
    ("successor words", checkPropagation 3 0 2 #[initial, #[1, 2, Float.ofBits 0x8000000000000000]] #[budget]),
    ("zero budget on a rounded step", checkPropagation 3 0.25 2 (states.extract 0 2) #[0]),
    ("nonfinite timestep", checkPropagation 3 infinity 2 #[initial] #[])]
  for (label, result) in rejected do
    unless result.isNone do throw (IO.userError s!"E1P accepted {label}")

  IO.println (Json.compress (Json.mkObj [
    ("cases", Json.mkObj [("three_step", short), ("cfl_boundary", boundary), ("long", long)]),
    ("rejected_cases", toJson (rejected.map (·.1)))]))

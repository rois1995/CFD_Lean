import CFDLean.Exec.E1.PropagationChecker

open CFDLean.Exec CFDLean.Exec.E1

private def replay (dx dt : Float) (initial : Array Float) (steps : Nat) : Array (Array Float) := Id.run do
  let mut states := #[initial]
  let mut state := initial
  for _ in [:steps] do
    state := eulerStepArray dx dt state
    states := states.push state
  return states

def main : IO Unit := do
  let initial : Array Float := #[1, 2, 0]
  let budget : Rat := 1 / 4503599627370496
  let budgets := Array.replicate 3 budget
  let states := replay 3 0.25 initial 3
  let expected : Array (Array UInt64) := #[
    #[0x3feeaaaaaaaaaaab, 0x3ffc555555555555, 0x3fd1555555555555],
    #[0x3fedaa38e38e38e4, 0x3ff9e28e38e38e39, 0x3fdd215555555555],
    #[0x3fecf709ca28086e, 0x3ff81a7740f14044, 0x3fe2d407b3f5770c]]
  unless (states.extract 1 4).map (·.map Float.toBits) == expected do
    throw (IO.userError "E1P companion word mismatch")
  unless checkPropagation 3 0.25 2 states budgets == some [0, 9*budget, 18*budget, 27*budget] do
    throw (IO.userError "E1P companion bounds mismatch")
  let rejected : List (String × Option (List Rat)) := [
    ("CFL", checkPropagation 3 1 2 (replay 3 1 initial 3) budgets),
    ("box", checkPropagation 3 0 1 #[initial] #[]),
    ("nonfinite", checkPropagation 3 0 2 #[#[Float.ofBits 0x7ff0000000000000, 2, 0]] #[]),
    ("empty trace", checkPropagation 3 0 2 #[] #[]),
    ("state count", checkPropagation 3 0 2 #[initial] #[budget]),
    ("cell count", checkPropagation 3 0 2 #[initial, #[1, 2]] #[budget]),
    ("successor words", checkPropagation 3 0 2 #[initial, #[1, 2, Float.ofBits 0x8000000000000000]] #[budget]),
    ("zero budget on a rounded step", checkPropagation 3 0.25 2 (states.extract 0 2) #[0])]
  for (label, result) in rejected do
    unless result.isNone do throw (IO.userError s!"E1P accepted {label}")
  unless checkPropagation 3 0.375 2 (replay 3 0.375 initial 1) #[0] == some [0, 0] do
    throw (IO.userError "E1P rejected an exact update at the CFL boundary")
  let longInitial : Array Float := Array.ofFn fun i : Fin 64 => ((i.val % 16).toFloat - 8) / 16
  let long := replay (1/64) (1/256) longInitial 256
  let start ← IO.monoMsNow
  let some bounds := checkPropagation (1/64) (1/256) 1 long
      (Array.replicate 256 (1 / 281474976710656)) | throw (IO.userError "E1P rejected the long trace")
  let elapsed := (← IO.monoMsNow) - start
  unless bounds.length == 257 && bounds.getLast? == some (1 / 1099511627776) do
    throw (IO.userError "E1P long bound mismatch")
  IO.println s!"E1P: 64 cells, 256 steps, bound {bounds.getLast?}, checker {elapsed} ms"

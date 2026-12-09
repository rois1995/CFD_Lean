import CFDLean.Exec.E1.SharedSSPRK3
import Lean.Data.Json

open CFDLean.Exec.E1 CFDLean.Exec.E1.SSPRK3 Lean

private def words (state : Array Float) : Array Nat :=
  state.map (·.toBits.toNat)

private def stageWords (s : Step) : Array (Array Nat) :=
  #[s.first, s.second, s.blend, s.third, s.output].map words

private def fraction (b : Rat) : String := s!"{b.num}/{b.den}"

private def replay (dx : Float) (initial : Array Float) (schedule : Array (Float × Budgets)) :
    IO (Array Step) := do
  let mut state := initial
  let mut steps := #[]
  for (dt, b) in schedule do
    let s := observeShared dx dt state b
    unless stageWords s == stageWords (observe dx dt state b) do
      throw (IO.userError "E1S shared and legacy stage words differ")
    steps := steps.push s
    state := s.output
  return steps

private def report (dx radius : Float) (initial : Array Float) (coeffs : Array UInt64)
    (steps : Array Step) : IO (List (String × Json)) := do
  let some bounds := checkTrace dx radius initial steps.size coeffs steps
    | throw (IO.userError "E1S rejected a shared trace")
  let some width := value dx | throw (IO.userError "E1S width did not decode")
  return [
    ("coefficient_words", toJson (coeffs.map UInt64.toNat)),
    ("timestep_words", toJson (steps.map (·.dt.toBits.toNat))),
    ("stage_words", toJson (steps.map stageWords)),
    ("prefix_bounds", toJson (bounds.map fraction)),
    ("per_cell_prefix_bounds", toJson (bounds.map fun b => fraction (b / width)))]

private structure ReplayStep where
  dt : Nat
  budgets : Array (Int × Nat)
  deriving FromJson

private structure ReplayInput where
  dx : Nat
  radius : Nat
  initial : Array Nat
  coefficients : Array Nat
  steps : Array ReplayStep
  deriving FromJson

private def checkedWord (n : Nat) : IO UInt64 := do
  if n ≥ 2^64 then throw (IO.userError "E1S word exceeds binary64 width")
  return n.toUInt64

private def inputFloat (n : Nat) : IO Float :=
  Float.ofBits <$> checkedWord n

private def structured (path : String) : IO Json := do
  let text ← IO.FS.readFile path
  let input : ReplayInput ← IO.ofExcept (Json.parse text >>= fromJson?)
  let dx ← inputFloat input.dx
  let radius ← inputFloat input.radius
  let initial ← input.initial.mapM inputFloat
  let coefficients ← input.coefficients.mapM checkedWord
  let schedule ← input.steps.mapM fun step => do
    let dt ← inputFloat step.dt
    let #[e1, e2, r2, e3, r3] := step.budgets
      | throw (IO.userError "E1S trace needs five budgets per step")
    if step.budgets.any (fun pair => pair.2 == 0) then
      throw (IO.userError "E1S trace budget has zero denominator")
    let rat (pair : Int × Nat) : Rat := (pair.1 : Rat) / (pair.2 : Rat)
    return (dt, ⟨rat e1, rat e2, rat r2, rat e3, rat r3⟩)
  let steps ← replay dx initial schedule
  return Json.mkObj (← report dx radius initial coefficients steps)

private def replayControl : IO Json := do
  let u : Array Float := #[1, 2, 0]
  let b : Rat := 1 / 2^52
  let budgets : Budgets := ⟨b, b, b, b, b⟩
  let steps ← replay 3 u #[(0.25, budgets), (0.125, budgets)]
  let first := steps[0]!
  let check := checkTrace 3 2 u
  let nonfinite : Array Float := #[Float.ofBits 0x7ff8000000000000, 2, 0]
  let rejected := [
    ("CFL", check 1 coefficientWords #[observeShared 3 1 u ⟨1, 1, 1, 1, 1⟩]),
    ("box", checkTrace 3 1.5 u 2 coefficientWords steps),
    ("nonfinite input", checkTrace 3 2 nonfinite 1 coefficientWords #[observeShared 3 0.25 nonfinite budgets]),
    ("wrong coefficient word", check 2 (coefficientWords.set! 2 0) steps),
    ("wrong stage word", check 1 coefficientWords #[{first with output := u}]),
    ("step count", check 3 coefficientWords steps),
    ("cell size", check 1 coefficientWords #[{first with second := #[1, 2]}]),
    ("zero Euler budget", check 1 coefficientWords #[{first with budget := {budgets with e1 := 0}}]),
    ("zero affine budget", check 1 coefficientWords #[{first with budget := {budgets with r3 := 0}}])]
  for (label, result) in rejected do
    unless result.isNone do throw (IO.userError s!"E1S accepted {label}")
  return Json.mkObj (("rejected_cases", toJson (rejected.map (·.1))) ::
    (← report 3 2 u kernelCoefficientWords steps))

def main (args : List String) : IO Unit := do
  let data ← match args with
    | [] => replayControl
    | [path] => structured path
    | _ => throw (IO.userError "usage: e1SharedSSPRK3Replay [structured-input.json]")
  IO.println data.compress

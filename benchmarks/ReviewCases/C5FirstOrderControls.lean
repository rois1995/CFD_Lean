import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.Entropy.SSP

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open CFDLean.Scalar.FiniteVolume CFDLean.Exec.FV.Contracts.Entropy
open scoped CFDLean.Exec.E1

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def entropyFluxAt (a b : ℚ) : ℚ :=
  (a + b) / 2 * Scalar.rusanov a b - (a^3 / 6 + b^3 / 6) / 2

private def cflPass (u : Array ℚ) (ratio : ℚ) : Bool :=
  (List.finRange u.size).all fun i =>
    ratio * (max |u[prevIdx i]| |u[i]| + max |u[i]| |u[nextIdx i]|) ≤ 1 / 3

private def cellChanges (u : Array ℚ) (ratio : ℚ) : Array ℚ :=
  let dx : ℚ := 1 / u.size
  let next := uniformBurgersFirstOrder dx (dx * ratio) u
  Array.ofFn fun i : Fin u.size =>
    quadraticEntropy next[i.val]! - quadraticEntropy u[i] +
      ratio * (entropyFluxAt u[i] u[nextIdx i] - entropyFluxAt u[prevIdx i] u[i])

private def check (name : String) (u : Array ℚ) (ratio : ℚ) (expected : Array ℚ) : IO Unit := do
  require (cflPass u ratio) (name ++ " CFL")
  let dx : ℚ := 1 / u.size
  let next := uniformBurgersFirstOrder dx (dx * ratio) u
  require (next.sum == u.sum) (name ++ " mass")
  require (cellChanges u ratio == expected) (name ++ " local entropy balance")

private def checkSchedule (method : FV1D.TimeIntegrator) (slots : List Nat) (u : Array ℚ) : IO Unit := do
  let dx : ℚ := 1/4
  let ratio : ℚ := 1/12
  let dt := ratio * dx
  let .ok run := checkedFirstOrder method dx dt u |
    throw (IO.userError "the nonconstant SSP fixture did not pass")
  require (run.stages.size == ((tableau (α := ℚ) method).count + 1)) "the tableau lost an instruction"
  require (run.result.sum == u.sum) "SSP mass changed"
  let recorded := (List.range run.stages.size).filter (fun i => run.stages[i]!.decision.isSome)
  require (recorded == slots) "SSP FE action labels differ"
  let traceFlux (slot : Nat) (i : Fin u.size) : ℚ :=
    let values := run.stages[slot]!.values
    entropyFluxAt values[i.val]! values[(nextIdx i).val]!
  let face (i : Fin u.size) : ℚ :=
    match method with
    | .ssprk2 => (traceFlux 0 i + traceFlux 1 i) / 2
    | .ssprk3 => (traceFlux 0 i + traceFlux 1 i) / 6 + 2/3 * traceFlux 3 i
    | .forwardEuler => traceFlux 0 i
  let changes := Array.ofFn fun i : Fin u.size =>
    quadraticEntropy run.result[i.val]! - quadraticEntropy u[i] + ratio * (face i - face (prevIdx i))
  require (changes.all (· ≤ 0)) "SSP local entropy balance failed"
  require (dx * changes.sum < 0) "SSP step did not strictly dissipate entropy"
  for slot in slots do
    let bad := runCheckedTableau method dx dt (fun label state =>
      checkedFirstOrderStage dx dt label (if label == slot then state.map (100 * ·) else state)) u
    match bad with
    | .ok _ => throw (IO.userError "a bad SSP stage returned a successor")
    | .error why => require (why == ⟨slot, .firstOrderCfl, none⟩) "wrong SSP refusal slot"
  match checkedFirstOrder method dx (-1/24) u with
  | .ok _ => throw (IO.userError "a negative step returned a successor")
  | .error why => require (why == ⟨0, .negativeTimestep, none⟩) "wrong negative step refusal"
  for badWidth in ([0, -1/4] : List ℚ) do
    match checkedFirstOrder method badWidth (1/24) u with
    | .ok _ => throw (IO.userError "an invalid width returned a successor")
    | .error why => require (why == ⟨0, .invalidWidth, none⟩) "wrong invalid width refusal"

def main : IO Unit := do
  check "one cell" #[-1/2] (1/3) #[0]
  check "constant at bound" (Array.replicate 4 (3/4)) (2/9) (Array.replicate 4 0)
  check "zero wave speed" (Array.replicate 4 0) 1 (Array.replicate 4 0)
  let u : Array ℚ := #[0,1,0,-1]
  check "zero time step" u 0 (Array.replicate 4 0)
  let changes : Array ℚ := #[-5/72,-5/72,-7/72,-5/72]
  check "nonconstant at bound" u (1/6) changes
  require (changes.sum / 4 == -11/144) "unexpected strict total dissipation"
  require (!cflPass u (1/6 + 1/1024)) "C5 CFL did not refuse above the limit"
  checkSchedule .ssprk2 [1,2] u
  checkSchedule .ssprk3 [1,2,4] u
  IO.println "C5 first-order and SSP exact rational controls passed"

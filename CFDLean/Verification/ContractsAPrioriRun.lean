import CFDLean.Exec.FV.Contracts.APrioriRun

namespace CFDLean.Verification.ContractsAPrioriRun

open CFDLean.Exec FV.Contracts.APriori

private def width : Float := 0.25
private def dt : Float := 0.03125
private def initial : Array Float := #[-1, 0, 1, 0.5]
private def defect : ℚ := (forwardEuler (17/16) (1/4) (1/32)).error
private def parameters : Request := ⟨1.0625, dt, 4, 4 * defect⟩

private def frame (i : Nat) (old : Array Float) : FV1DDriver.SavedStep Float :=
  ⟨i, i.toFloat * dt, dt, 0, i == 4, old, eulerStepArray width dt old⟩

private def savedSteps (count : Nat) : List (FV1DDriver.SavedStep Float) :=
  ((List.range count).foldl (fun (old, saved) i =>
    let step := frame (i+1) old
    (step.output, step :: saved)) (initial, [])).2.reverse

private def check (req : Request) (count : Nat) (steps : List (FV1DDriver.SavedStep Float))
    (planned : Option Nat := none) : Except Rejection Unit := do
  let params ← (prepare req 4 planned width initial).mapError fun r => ⟨r, 0⟩
  let _ ← validateRun params count steps
  pure ()

#guard check parameters 4 (savedSteps 4) = .ok ()
#guard check { parameters with budget := 7 * defect / 2 } 4 (savedSteps 4) = .error ⟨.errorBudget, 4⟩
#guard check { parameters with maxSteps := 3 } 4 (savedSteps 4) (some 4) = .error ⟨.resourceLimit, 0⟩
#guard check { parameters with maxSteps := 3 } 4 (savedSteps 3) = .error ⟨.stepExcess, 4⟩
#guard check parameters 0 [] = .error ⟨.emptyRun, 0⟩
#guard check parameters 4 ((savedSteps 4).modify 1 fun step =>
  { step with input := step.input.set! 0 (Float.ofBits (step.input[0]!.toBits ^^^ 1)) }) =
  .error ⟨.wordBinding, 2⟩
#guard check parameters 4 ((savedSteps 4).modify 2 fun step => { step with dt := 0.0625 }) =
  .error ⟨.timestep, 3⟩

end CFDLean.Verification.ContractsAPrioriRun

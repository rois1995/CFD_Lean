import CFDLean.Exec.FV.Contracts.APrioriRun

namespace CFDLean.Verification.ContractsAPrioriRun

open CFDLean.Exec FV.Contracts.APriori

private def width : Float := 0.25
private def dt : Float := 0.03125
private def initial : Array Float := #[-1, 0, 1, 0.5]
private def defect : ℚ := (forwardEuler (17/16) (1/4) (1/32)).error
private def parameters : Request := ⟨1.0625, dt, 4, 4 * defect⟩

private def frame (i : Nat) (old : Array Float) : FV1DDriver.SavedStep Float :=
  let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
  ⟨i, i.toFloat * dt, dt, 0, i == 4, old,
    FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ()) (physics.fe dt) physics.blend old⟩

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

#guard check { parameters with maxSteps := 0 } 0 [] (some 4) = .error ⟨.invalidParameters, 0⟩
#guard check { parameters with budget := 2^2048 } 0 [] (some 0) = .error ⟨.resourceLimit, 0⟩
#guard check { parameters with budget := -1 } 0 [] (some 0) = .error ⟨.invalidParameters, 0⟩
#guard (prepare { parameters with maxSteps := 4097 } 0 none width #[]).map (fun _ => ()) =
  .error .resourceLimit
#guard check { parameters with amplitudeWord := 0.9375 } 4 (savedSteps 4) = .error ⟨.envelope, 0⟩
#guard check { parameters with amplitudeWord := 1.0 } 4 (savedSteps 4) = .error ⟨.retention, 0⟩
#guard check { parameters with amplitudeWord := 1.0e200 } 4 (savedSteps 4) = .error ⟨.overflow, 0⟩
#guard check { parameters with timestepCapWord := 0.0625 } 4 (savedSteps 4) = .error ⟨.cfl, 0⟩
#guard check { parameters with timestepCapWord := Float.ofBits (dt.toBits - 1) } 4 (savedSteps 4) =
  .error ⟨.timestep, 1⟩
#guard check parameters 4 ((savedSteps 4).modify 1 fun step =>
  { step with output := step.output.set! 0 (Float.ofBits 0x7ff0000000000000) }) = .error ⟨.nonfinite, 2⟩
#guard check { parameters with maxSteps := 3, budget := 0 } 4 (savedSteps 3) =
  .error ⟨.errorBudget, 1⟩
#guard check parameters 3 (savedSteps 4) = .error ⟨.shape, 4⟩

private def issued : Except String (Lean.Json × Lean.Json × Lean.Json × Lean.Json) := do
  let row ← (issue parameters 4 (some 4) width initial 4 (savedSteps 4) "fixture").mapError reprStr
  let prefixes ← (← row.getObjVal? "prefixes").getArr?
  let some zero := prefixes[0]? | throw "missing prefix zero"
  return (← row.getObjVal? "norm", ← row.getObjVal? "native_qualification",
    Lean.toJson prefixes.size, ← zero.getObjVal? "weighted_l1_upper_bound")

#guard issued.toOption == some (Lean.toJson "weighted-l1", Lean.toJson "fixture", Lean.toJson (5 : Nat), Lean.toJson "0")

end CFDLean.Verification.ContractsAPrioriRun

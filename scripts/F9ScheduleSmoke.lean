import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalRun

open Lean CFDLean CFDLean.Exec CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerHO

def main : IO Unit := do
  let schedules := [
    FV1DDriver.Schedule.fixedSteps 2, FV1DDriver.Schedule.fixedTime 1, FV1DDriver.Schedule.adaptive 1]
  for schedule in schedules do
    let options : FV1DDriver.NumericalOptions := ⟨0.25, 0.5, .ssprk2, schedule⟩
    for bad in [(0 : Float) / 0, (1 : Float) / 0, -0.5] do
      match plannedFromStage options (fun _ => .ok bad) with
      | .error e => unless e.stage.problem.reason == "invalid-planned-stage-rate" do
          throw (IO.userError e.stage.problem.reason)
      | .ok _ => throw (IO.userError "the F9 planner accepted an invalid rate")
  let zero : FV1DDriver.NumericalOptions := ⟨0.25, 0.5, .ssprk2, .fixedSteps 0⟩
  match plannedFromStage zero (fun _ => .error ⟨0, ⟨{ reason := "bad-first-stage" }, 0, none, true⟩⟩) with
  | .ok plan =>
    unless plan.count == some 0 && plan.dt.isNone do throw (IO.userError "zero-step planner entered a stage")
  | .error error => throw (IO.userError error.stage.problem.reason)
  let decoded ← IO.ofExcept ((Json.parse r#"
    {"schema_version":1,"model":{"name":"euler","gamma":1.5},
     "mesh":{"kind":"bounded-1d","left":0,"right":1,"cells":8,"patches":["wall","open"]},
     "initial_condition":{"fields":{"rho":1,"p":1,"vx":0}},
     "boundary_condition":{"kind":"euler-physical-v2","patches":[
       {"name":"wall","kind":"slip-wall","realization":"pressure"},
       {"name":"open","kind":"far-field"}]},
     "scheme":{"reconstruction":"first-order","flux":"rusanov"},
     "time":{"policy":"fixed","integrator":"ssprk2","steps":0,"cfl":0.25,"cfl_max":0.5},
     "evidence":{"kind":"f9-stage-v1"}}
    "#).bind (decodePhysicalStage 1) |>.mapError IO.userError)
  -- A line case uses the point rule. Fail if the planar integrator is evaluated.
  let unavailable : FaceIntegration 3 := fun _ _ _ => #v[0/0, 0/0, 0/0, 0/0]
  match runPhysical decoded unavailable with
  | .error problem => throw (IO.userError problem.stage.problem.reason)
  | .ok run => unless (run.getObjVal? "steps").toOption == some (.arr #[]) do
      throw (IO.userError "the zero-step case wrote stage visits")
  let .cfl time := decoded.schedule | throw (IO.userError "wrong schedule parser")
  match runPhysical { decoded with schedule := .cfl { time with stop := .steps 1 } } unavailable with
  | .error problem =>
    unless problem.stage.external && problem.stage.label == 0 do
      throw (IO.userError "the same physical case did not reach the failing boundary")
  | .ok _ => throw (IO.userError "the same physical case advanced without its far-field data")
  IO.println "zero steps, realized stage preparation, and invalid CFL rate controls passed"

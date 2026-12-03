import FV1DUnifiedDriver

open CFDLean.Exec CFDLean.Exec.FV1D FV1DDriver

private def reconstructions : List (ReconstructionOption Float) :=
  [.firstOrder, .muscl .none, .muscl .minmod, .muscl .mc, .muscl .superbee,
    .muscl .vanLeer, .muscl .vanAlbada, .wenoJS5 1e-6]


private def checkZeroSpeed : IO Unit := do
  let mesh : MeshOption Float := .uniform 1
  let s := TimeIntegrator.forwardEuler
  let physics : Physics Float := ⟨Float.isFinite, "non-finite Burgers state", burgersRadius .firstOrder mesh,
    burgersStep .firstOrder .forwardEuler mesh, axpby, burgersStep .firstOrder s mesh⟩
  let u := #[0.0, 0.0]
  let target := 0.125
  for schedule in [Schedule.fixedTime target, Schedule.adaptive target] do
    let opts : NumericalOptions := ⟨0.4, CaseFile.defaultCflMax, s, schedule⟩
    let .ok plan := planRun opts 1 physics u | throw (IO.userError "zero-speed plan failed")
    let .ok (1, time, final, _) ← evolve physics opts plan 1 u (fun _ => pure ())
      | throw (IO.userError "zero-speed run did not finish in one step")
    unless time.toBits == target.toBits && final == u do
      throw (IO.userError "zero-speed run changed the time or state")
  let opts : NumericalOptions := ⟨0.4, CaseFile.defaultCflMax, s, .fixedSteps 1⟩
  match planRun opts 1 physics u with
  | .error "zero initial speed requires --final-time" => pure ()
  | _ => throw (IO.userError "fixed steps accepted zero initial speed")

def main : IO Unit := do
  let u := #[0.5, 0.25, 0.75, -0.125, 0.625, 0.125, 1, -0.25]
  let q := u.map fun v => triple (1 + v / 4) (v / 2) 2
  let valid (v : EulerState Float) : Bool := v 0 > 0 && pressure 1 2 2 v > 0
  let dt : Float := 0.001
  let meshes : List (MeshOption Float) :=
    [.uniform 0.125, .explicit #[0.0625, 0.1875, 0.125, 0.25, 0.0625, 0.0625, 0.125, 0.125]]
  let integrators : List TimeIntegrator := [.forwardEuler, .ssprk2, .ssprk3]
  let words := Array.map Float.toBits
  let eulerWords := Array.map fun v : EulerState Float => #[(v 0).toBits, (v 1).toBits, (v 2).toBits]
  for mesh in meshes do
    for (r, i) in reconstructions.zipIdx do
      for (s, j) in integrators.zipIdx do
        let scalar := (stages (m := Id) s (fun _ _ => pure ()) (burgersStageFE r mesh u.size dt) axpby u) ()
        unless words scalar == words (burgersStep r s mesh dt u) do
          throw (IO.userError s!"Burgers stage replay failed for reconstruction {i}, integrator {j}")
        let gas := (stages (m := Id) s (fun _ _ => pure ()) (eulerForwardEuler r mesh 2 Float.sqrt valid dt)
          eulerBlend q) ()
        unless eulerWords gas == eulerWords (eulerStep r s mesh 2 Float.sqrt valid dt q) do
          throw (IO.userError s!"Euler stage replay failed for reconstruction {i}, integrator {j}")
  checkZeroSpeed
  IO.println "96 fv1d stage and dispatch comparisons matched bitwise"

import FV1DUnifiedDriver

open CFDLean.Exec CFDLean.Exec.FV1D FV1DDriver

private def reconstructions : List (ReconstructionOption Float) :=
  [.firstOrder, .muscl .none, .muscl .minmod, .muscl .mc, .muscl .superbee,
    .muscl .vanLeer, .muscl .vanAlbada, .wenoJS5 1e-6]

private def radiusJson (radius : Radius) : Lean.Json :=
  match radius with
  | .error cell => Lean.Json.mkObj [("invalid_cell", Lean.toJson cell)]
  | .ok (speed, cell) => Lean.Json.mkObj [("speed_word", Lean.toJson speed.toBits.toNat),
      ("owner", Lean.toJson cell)]

private def observe {S : Type} (physics : Physics S) (method : TimeIntegrator) (dt : Float)
    (words : Array S → Lean.Json) (initial : Array S) : Array S × Lean.Json :=
  let capture (stage : Nat) (u : Array S) : StateM (Array Lean.Json) Unit :=
    modify (·.push (Lean.Json.mkObj [("stage", Lean.toJson stage), ("words", words u),
      ("radius", radiusJson (physics.radius u))]))
  let (result, stages) := (observedStep method capture (physics.fe dt) physics.blend initial).run #[]
  (result, Lean.Json.mkObj [("stages", Lean.toJson stages), ("output_words", words result)])

private def checkZeroSpeed : IO Unit := do
  let mesh : MeshOption Float := .uniform 1
  let s := TimeIntegrator.forwardEuler
  let u := #[0.0, 0.0]
  let physics := burgersPhysics .firstOrder mesh u.size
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
  let mut records : Array Lean.Json := #[]
  for (mesh, grid) in meshes.zipIdx do
    for (r, i) in reconstructions.zipIdx do
      for (s, j) in integrators.zipIdx do
        let scalarPhysics := burgersPhysics r mesh u.size
        let (scalar, burgersReport) := observe scalarPhysics s dt
          (fun state => Lean.toJson ((words state).map UInt64.toNat)) u
        unless words scalar == words (burgersStep r s mesh dt u) do
          throw (IO.userError s!"Burgers stage replay failed for reconstruction {i}, integrator {j}")
        let gasPhysics := eulerPhysics r mesh q.size 2 valid
        let (gas, eulerReport) := observe gasPhysics s dt
          (fun state => Lean.toJson ((eulerWords state).map fun cell => cell.map UInt64.toNat)) q
        unless eulerWords gas == eulerWords (eulerStep r s mesh 2 Float.sqrt valid dt q) do
          throw (IO.userError s!"Euler stage replay failed for reconstruction {i}, integrator {j}")
        records := records.push (Lean.Json.mkObj [("mesh", Lean.toJson grid),
          ("reconstruction", Lean.toJson i), ("integrator", Lean.toJson j),
          ("burgers", burgersReport), ("euler", eulerReport)])
  unless records.size = 48 do
    throw (IO.userError "incomplete fv1d stage replay")
  checkZeroSpeed
  if let some path ← IO.getEnv "CFDLEAN_FV1D_STAGE_REPORT" then
    IO.FS.writeFile path ((Lean.Json.mkObj [("timestep_word", Lean.toJson dt.toBits.toNat),
      ("runs", Lean.toJson records)]).compress ++ "\n")
  IO.println "96 fv1d stage and dispatch comparisons matched bitwise"

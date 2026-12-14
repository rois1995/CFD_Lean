import FV2Main

open CFDLean.Exec.Mesh2D

private def radiusJson (result : FV1DDriver.Radius) : Lean.Json :=
  match result with
  | .error cell => Lean.Json.mkObj [("invalid_cell", Lean.toJson cell)]
  | .ok (speed, cell) => Lean.Json.mkObj [("speed_word", Lean.toJson speed.toBits.toNat),
      ("owner", Lean.toJson cell)]

/-- Capture the live driver's stages. The paired archive workflow compares the complete words. -/
private def replay : IO Unit := do
  let mut records : Array Lean.Json := #[]
  let cases := ["advection2d-sine-cosine", "advection2d-sine-cosine-sheared",
    "burgers2d-sine", "burgers2d-sine-sheared"]
  for file in cases do
    let c ← IO.ofExcept (CaseFile.Planar.decode (← IO.FS.readFile s!"cases/{file}.json"))
    let r ← IO.ofExcept (CaseFile.Planar.resolve c (n := 8) (by decide))
    let some initial := r.initial.scalar? | throw (IO.userError s!"expected scalar data in {file}")
    let q := CaseFile.Planar.spacing 8
    for (spatial, mode) in [("first", PeriodicMUSCL.Mode.first), ("unlimited", .musclNone), ("BJ", .musclBJ)] do
      for (temporal, integrator) in [("FE", CFDLean.Exec.FV1D.TimeIntegrator.forwardEuler),
          ("SSPRK2", .ssprk2), ("SSPRK3", .ssprk3)] do
        let physics ← match c.model with
          | .advection velocity =>
            let speed := Float.abs (velocity.1 - c.shear * velocity.2) + Float.abs velocity.2
            pure (FV2Driver.physics mode r c.shear velocity speed)
          | .burgers => pure (FV2Driver.burgersPhysics mode r c.shear q)
          | .euler _ => throw (IO.userError s!"expected a scalar model in {file}")
        let (speed, _) ← IO.ofExcept ((physics.radius initial).mapError fun cell =>
          s!"invalid starting speed in {file}, cell {cell}")
        let dt := c.time.cfl * q / speed
        let capture (stage : Nat) (u : Array Float) : StateM (Array (Nat × Array Float)) Unit :=
          modify (·.push (stage, u))
        let (output, stages) := (FV1DDriver.observedStep integrator capture
          (physics.fe dt) physics.blend initial).run #[]
        let observed := output.map Float.toBits
        let observations := stages.map fun (stage, values) => Lean.Json.mkObj [
          ("stage", Lean.toJson stage),
          ("state_words", Lean.toJson (values.map fun (x : Float) => x.toBits.toNat)),
          ("radius", radiusJson (physics.radius values))]
        records := records.push (Lean.Json.mkObj [
          ("case", Lean.toJson file), ("spatial", Lean.toJson spatial), ("temporal", Lean.toJson temporal),
          ("timestep_word", Lean.toJson dt.toBits.toNat),
          ("output_words", Lean.toJson (observed.map UInt64.toNat)), ("stages", Lean.toJson observations)])
  unless records.size = 36 do
    throw (IO.userError "incomplete fv2d stage replay")
  if let some path ← IO.getEnv "CFDLEAN_FV2D_STAGE_REPORT" then
    IO.FS.writeFile path ((Lean.toJson records).compress ++ "\n")
  IO.println "fv2d stage replay: 36 live observations"

#eval replay

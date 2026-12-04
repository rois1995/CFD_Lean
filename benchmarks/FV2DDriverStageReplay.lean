import FV2Main

open CFDLean.Exec.Mesh2D

private def replay : IO Unit := do
  for (family, file) in [("Cartesian", "advection2d-sine-cosine"), ("sheared", "advection2d-sine-cosine-sheared")] do
    let c ← IO.ofExcept (CaseFile.Planar.decode (← IO.FS.readFile s!"cases/{file}.json"))
    let r ← IO.ofExcept (CaseFile.Planar.resolve c (n := 8) (by decide))
    let .advection velocity := c.model
    let speed := Float.abs (velocity.1 - c.shear * velocity.2) + Float.abs velocity.2
    let dt := c.time.cfl * CaseFile.Planar.spacing 8 / speed
    for (spatial, mode) in [("first", PeriodicMUSCL.Mode.first), ("unlimited", .musclNone), ("BJ", .musclBJ)] do
      for (temporal, integrator) in [("FE", CFDLean.Exec.FV1D.TimeIntegrator.forwardEuler),
          ("SSPRK2", .ssprk2), ("SSPRK3", .ssprk3)] do
        let physics := FV2Driver.physics mode r velocity speed integrator
        let compose := FV1DDriver.stages (m := Id) integrator (fun _ _ => pure ())
          (physics.fe dt) physics.blend r.initial
        let observed := (compose ()).map Float.toBits
        let accepted := (physics.step dt r.initial).map Float.toBits
        unless observed == accepted do
          throw (IO.userError s!"stage replay mismatch: {family}, {spatial}, {temporal}")
  IO.println "fv2d stage replay: 18 bitwise matches"

#eval replay

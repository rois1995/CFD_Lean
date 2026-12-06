import FV2Main

open CFDLean.Exec.Mesh2D

private def replay : IO Unit := do
  let cases := ["advection2d-sine-cosine", "advection2d-sine-cosine-sheared",
    "burgers2d-sine", "burgers2d-sine-sheared"]
  for file in cases do
    let c ← IO.ofExcept (CaseFile.Planar.decode (← IO.FS.readFile s!"cases/{file}.json"))
    let r ← IO.ofExcept (CaseFile.Planar.resolve c (n := 8) (by decide))
    let q := CaseFile.Planar.spacing 8
    for (spatial, mode) in [("first", PeriodicMUSCL.Mode.first), ("unlimited", .musclNone), ("BJ", .musclBJ)] do
      for (temporal, integrator) in [("FE", CFDLean.Exec.FV1D.TimeIntegrator.forwardEuler),
          ("SSPRK2", .ssprk2), ("SSPRK3", .ssprk3)] do
        let physics := match c.model with
          | .advection velocity =>
            let speed := Float.abs (velocity.1 - c.shear * velocity.2) + Float.abs velocity.2
            FV2Driver.physics mode r velocity speed integrator
          | .burgers => FV2Driver.burgersPhysics mode r q integrator
        let (speed, _) ← IO.ofExcept ((physics.radius r.initial).mapError fun cell =>
          s!"invalid starting speed in {file}, cell {cell}")
        let dt := c.time.cfl * q / speed
        let observed := (FV1DDriver.observedStep (M := Id) integrator (fun _ _ => ())
          (physics.fe dt) physics.blend r.initial).map Float.toBits
        let field : Values Float (8 * 8) := Vector.ofFn fun i => r.initial[i.val]!
        let accepted := match c.model with
          | .advection velocity =>
            (match integrator with
            | .forwardEuler => PeriodicMUSCL.forwardEuler mode 1 r.grid.mesh r.seam velocity dt field
            | .ssprk2 => PeriodicMUSCL.ssprk2 mode 1 r.grid.mesh r.seam velocity dt field
            | .ssprk3 => PeriodicMUSCL.ssprk3 mode 1 r.grid.mesh r.seam velocity dt field).toArray.map Float.toBits
          | .burgers =>
            (match integrator with
            | .forwardEuler => PeriodicBurgers.forwardEuler mode 1 r.grid.mesh r.seam dt field
            | .ssprk2 => PeriodicBurgers.ssprk2 mode 1 r.grid.mesh r.seam dt field
            | .ssprk3 => PeriodicBurgers.ssprk3 mode 1 r.grid.mesh r.seam dt field).toArray.map Float.toBits
        unless observed == accepted do
          throw (IO.userError s!"stage replay mismatch: {file}, {spatial}, {temporal}")
  IO.println "fv2d stage replay: 36 bitwise matches"

#eval replay

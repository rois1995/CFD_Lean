import FV2Main

open CFDLean.Exec.Mesh2D

open CFDLean.Exec.FV in
theorem advectionPhysics_fe_eq_legacy {n : Nat} (mode : PeriodicMUSCL.Mode)
    (r : CaseFile.Planar.Resolved n) (shear speed dt : Float) (velocity : Area Float) (u : Array Float) :
    (FV2Driver.physics mode r shear velocity speed).fe dt u =
      (PeriodicMUSCL.forwardEuler mode 1 r.grid.mesh r.seam velocity dt
        (Vector.ofFn fun i => u[i.val]!)).toArray :=
  congrArg Vector.toArray (Periodic2D.advectionForwardEuler_eqGeneric r.grid.mesh
    (Periodic2D.generatedTopology n Nat.toFloat shear) r.seam mode 1 velocity dt
    (Vector.ofFn fun i => u[i.val]!))

open CFDLean.Exec.FV in
theorem burgersPhysics_fe_eq_legacy {n : Nat} (mode : PeriodicMUSCL.Mode)
    (r : CaseFile.Planar.Resolved n) (shear q dt : Float) (u : Array Float) :
    (FV2Driver.burgersPhysics mode r shear q).fe dt u =
      (PeriodicBurgers.forwardEuler mode 1 r.grid.mesh r.seam dt
        (Vector.ofFn fun i => u[i.val]!)).toArray :=
  congrArg Vector.toArray (Periodic2D.burgersForwardEuler_eqGeneric r.grid.mesh
    (Periodic2D.generatedTopology n Nat.toFloat shear) r.seam mode 1 dt
    (Vector.ofFn fun i => u[i.val]!))

private def legacyRadius {n : Nat} (model : CaseFile.Planar.Model) (mode : PeriodicMUSCL.Mode)
    (r : CaseFile.Planar.Resolved n) (shear q : Float) (u : Array Float) : FV1DDriver.Radius := do
  match model with
  | .advection (ax, ay) => return (Float.abs (ax - shear * ay) + Float.abs ay, 0)
  | .burgers =>
    let field := Vector.ofFn fun i : Fin (n * n) => u[i.val]!
    let mesh := r.grid.mesh
    let traces := PeriodicBurgers.stageDissipations mode 1 mesh r.seam field
    if let some bad := traces.toArray.findIdx? (fun (l, r, a) => !(l.isFinite && r.isFinite && a.isFinite)) then
      throw (((mesh.interior.toArray[bad]?).map (·.owner.val)).getD 0)
    let rates := PeriodicBurgers.localRates mesh (Vector.ofFn fun j => traces[j].2.2)
    if let some cell := rates.toArray.findIdx? (fun rate => !rate.isFinite) then throw cell
    let result := PeriodicBurgers.speed q rates
    if !result.1.isFinite then throw result.2
    return result

private def radiusBits (result : FV1DDriver.Radius) : Nat ⊕ (UInt64 × Nat) :=
  match result with
  | .error cell => .inl cell
  | .ok (speed, cell) => .inr (speed.toBits, cell)

private def radiusJson (result : FV1DDriver.Radius) : Lean.Json :=
  match result with
  | .error cell => Lean.Json.mkObj [("invalid_cell", Lean.toJson cell)]
  | .ok (speed, cell) => Lean.Json.mkObj [("speed_word", Lean.toJson speed.toBits.toNat),
      ("owner", Lean.toJson cell)]

private def replay : IO Unit := do
  let mut records : Array Lean.Json := #[]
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
            FV2Driver.physics mode r c.shear velocity speed
          | .burgers => FV2Driver.burgersPhysics mode r c.shear q
        let (speed, _) ← IO.ofExcept ((physics.radius r.initial).mapError fun cell =>
          s!"invalid starting speed in {file}, cell {cell}")
        let dt := c.time.cfl * q / speed
        let capture (stage : Nat) (u : Array Float) : StateM (Array (Nat × Array Float)) Unit :=
          modify (·.push (stage, u))
        let (output, stages) := (FV1DDriver.observedStep integrator capture
          (physics.fe dt) physics.blend r.initial).run #[]
        let observed := output.map Float.toBits
        let legacyFE (u : Array Float) :=
          let input : Values Float (8 * 8) := Vector.ofFn fun i => u[i.val]!
          (match c.model with
          | .advection velocity => PeriodicMUSCL.forwardEuler mode 1 r.grid.mesh r.seam velocity dt input
          | .burgers => PeriodicBurgers.forwardEuler mode 1 r.grid.mesh r.seam dt input).toArray
        let legacyBlend (a : Float) (u : Array Float) (b : Float) (v : Array Float) :=
          Array.zipWith (fun x y => a * x + b * y) u v
        let (_, acceptedStages) := (FV1DDriver.observedStep integrator capture
          legacyFE legacyBlend r.initial).run #[]
        let stageWords := fun (saved : Array (Nat × Array Float)) =>
          saved.map (fun (stage, values) => (stage, values.map Float.toBits))
        unless stageWords stages == stageWords acceptedStages do
          throw (IO.userError s!"FE inputs differ: {file}, {spatial}, {temporal}")
        for (stage, values) in stages do
          unless radiusBits (physics.radius values) == radiusBits (legacyRadius c.model mode r c.shear q values) do
            throw (IO.userError s!"CFL observation differs: {file}, {spatial}, {temporal}, stage {stage}")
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
  IO.println "fv2d stage replay: 36 bitwise matches"

#eval replay

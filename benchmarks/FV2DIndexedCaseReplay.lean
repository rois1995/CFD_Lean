import CaseFile.Indexed
import CFDLean.Exec.FixedMeshFixtures

open CaseFile CFDLean.Exec.Mesh2D

private def areaWords (a : Area Float) := (a.1.toBits, a.2.toBits)

private def meshWords {n ni nb : Nat} (m : Mesh Float n ni nb) :=
  (m.volume.toArray.map Float.toBits,
    m.interior.toArray.map (fun f => (f.owner.val, f.neighbor.val, areaWords f.area)),
    m.boundary.toArray.map (fun (i, a) => (i.val, areaWords a)))

private def replay : IO Unit := do
  for (name, fixture) in [("triangles", Fixtures.triangles), ("patch", Fixtures.patch)] do
    let some mesh := decode? (fun v : Float => v.isFinite && v > 0)
      fixture.volumes fixture.faces fixture.boundaries
      | throw (IO.userError s!"invalid fixture: {name}")
    for model in ["scalar", "euler"] do
      let file := s!"cases/fixed-{model}-{name}.json"
      let (header, version) ← IO.ofExcept (Planar.caseHeader (← IO.FS.readFile file))
      let c ← IO.ofExcept (Indexed.decode2 header)
      let .benchmark dt steps := c.time
        | throw (IO.userError s!"expected a fixed benchmark timestep: {file}")
      unless version == 2 && meshWords c.mesh == meshWords mesh &&
          dt.toBits == (0.125 : Float).toBits && steps == 1 do
        throw (IO.userError s!"mesh or time words differ: {file}")
      match c.input with
      | .scalar velocity u exterior =>
        unless model == "scalar" && areaWords velocity == areaWords fixture.velocity &&
            u.toArray.map Float.toBits == fixture.means.map Float.toBits &&
            exterior.toArray.map Float.toBits == fixture.exterior.map Float.toBits do
          throw (IO.userError s!"scalar input words differ: {file}")
      | .burgers .. =>
        throw (IO.userError s!"unexpected Burgers model in historical fixture: {file}")
      | .euler gamma u =>
        let initial := Vector.ofFn fun i : Fin fixture.volumes.size =>
          if name == "triangles" && i.val == 1 then Euler.state 4 4 (-4) 14 else Euler.state 2 2 (-2) 7
        let words (v : Euler.State Float) := (Indexed.eulerCoordinates v).map Float.toBits
        unless model == "euler" && gamma.toBits == (2 : Float).toBits &&
            u.toArray.map words == initial.toArray.map words &&
            (Indexed.copyOwner c.mesh u).toArray.map words ==
              (Indexed.copyOwner mesh initial).toArray.map words do
          throw (IO.userError s!"Euler input words differ: {file}")
  IO.println "fv2d indexed case replay: four bitwise matches"

#eval replay

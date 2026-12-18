import CaseFile.Planar
import CFDLean.Exec.Euler2D

/-! Explicit, ordered 2D face records and binary64 initial conditions. -/
namespace CaseFile.Indexed
open Lean CFDLean.Exec.Mesh2D
variable {α S : Type} {n ni nb : Nat}

structure Cell where
  volume : Float
  vertices : Array (Area Float)
  deriving Inhabited

def Cell.center (c : Cell) : Area Float :=
  let n := c.vertices.size.toFloat
  ((c.vertices.toList.map Prod.fst).sum / n, (c.vertices.toList.map Prod.snd).sum / n)

structure Boundary where
  owner : Nat
  area : Area Float
  name : Option String := none
  deriving Inhabited

structure Records where
  cells : Array Cell
  faces : Array (Nat × Nat × Area Float)
  boundaries : Array Boundary

abbrev Records.volumes (r : Records) := r.cells.map (·.volume)
abbrev Records.boundaryAreas (r : Records) := r.boundaries.map fun b => (b.owner, b.area)

private def finite (p : Area Float) : Bool := p.1.isFinite && p.2.isFinite

abbrev Records.Decoded (r : Records) := CFDLean.Exec.Mesh2D.Mesh Float r.cells.size r.faces.size r.boundaries.size

/-- Validate in-memory records before building the bounded indices used by the face loop. -/
def decodeRecords (r : Records) : D (Records.Decoded r) := do
  let n := r.cells.size
  if n == 0 || n > maxCells then throw s!"$.mesh.cells: expected 1 to {maxCells} cells"
  for i in [:n] do
    let c := r.cells[i]!
    unless c.volume.isFinite && c.volume > 0 do
      throw s!"$.mesh.cells[{i}].volume: must be finite and positive"
    unless c.vertices.size ≥ 3 && c.vertices.all finite && finite c.center do
      throw s!"$.mesh.cells[{i}].vertices: expected at least three finite vertices with a finite center"
  let index (path : String) (i : Nat) : D Unit :=
    unless i < n do throw s!"{path}: cell index {i} is out of range"
  for j in [:r.faces.size] do
    let (owner, neighbour, area) := r.faces[j]!
    let path := s!"$.mesh.faces[{j}]"
    index (path ++ ".owner") owner
    index (path ++ ".neighbour") neighbour
    if owner == neighbour then throw s!"{path}.neighbour: must differ from owner"
    unless finite area do throw s!"{path}.area: must be finite"
  for j in [:r.boundaries.size] do
    let b := r.boundaries[j]!
    index s!"$.mesh.boundaries[{j}].owner" b.owner
    unless finite b.area do throw s!"$.mesh.boundaries[{j}].area: must be finite"
  let some mesh := decode? (fun v => v.isFinite && v > 0) r.volumes r.faces r.boundaryAreas
    | throw "$.mesh: invalid indexed records"
  return (by simpa [Records.Decoded, Records.volumes, Records.boundaryAreas] using mesh)

inductive Input (n nb : Nat) where
  | scalar (velocity : Area Float) (state : Values Float n) (exterior : Values Float nb)
  | burgers (state : Values Float n) (exterior : Values Float nb)
  | euler (gamma : Float) (state : Values (Euler.State Float) n)

inductive TimeControl where
  | benchmark (dt : Float) (steps : Nat)
  | cfl (options : Time)

structure Case where
  records : Records
  mesh : Records.Decoded records
  input : Input records.cells.size records.boundaries.size
  name : String
  time : TimeControl
  snapshotEvery : Option Nat
  flux : Option BurgersFlux := none

def array (path : String) (j : Json) (read : String → Json → D α) : D (Array α) := do
  let .arr xs := j | throw s!"{path}: expected an array"
  xs.mapIdxM fun i x => read s!"{path}[{i}]" x

def point (path : String) (j : Json) : D (Area Float) := do
  let .arr #[x, y] := j | throw s!"{path}: expected two finite numbers"
  return (← number s!"{path}[0]" x, ← number s!"{path}[1]" y)

def readRecords (mesh : Obj) (sampleCentres : Bool := false) : D Records := do
  let cells ← array (mesh.at "cells") (← mesh.req "cells") fun path j => do
    let c ← obj path j ["volume", "vertices"]
    return ⟨← number (c.at "volume") (← c.req "volume"),
      ← array (c.at "vertices") (← c.req "vertices") point⟩
  let faces ← array (mesh.at "faces") (← mesh.req "faces") fun path j => do
    let f ← obj path j ["owner", "neighbour", "area"]
    return (← natAtLeast (f.at "owner") 0 (← f.req "owner"),
      ← natAtLeast (f.at "neighbour") 0 (← f.req "neighbour"), ← point (f.at "area") (← f.req "area"))
  let boundaries ← array (mesh.at "boundaries") (← mesh.req "boundaries") fun path j => do
    let allowed := if sampleCentres then ["owner", "area", "name", "center"] else ["owner", "area", "name"]
    let b ← obj path j allowed
    return ⟨← natAtLeast (b.at "owner") 0 (← b.req "owner"), ← point (b.at "area") (← b.req "area"),
      ← (b.get? "name").mapM (str (b.at "name"))⟩
  return ⟨cells, faces, boundaries⟩

private def values (o : Obj) (n : Nat) (read : String → Json → D α) : D (Values α n) := do
  let path := o.at "values"
  let xs ← array path (← o.req "values") read
  let some v := field? xs n | throw s!"{path}: expected {n} values, got {xs.size}"
  return v

def admissible (gamma : Float) (u : Euler.State Float) : Bool :=
  let p := Euler.pressure gamma u
  [u 0, u 1, u 2, u 3].all (·.isFinite) && u 0 > 0 && p.isFinite && p > 0

def primitive (gamma : Float) (path : String) (j : Json) : D (Euler.State Float) := do
  let o ← obj path j ["density", "velocity", "pressure"]
  let density ← positive (o.at "density") (← o.req "density")
  let (vx, vy) ← point (o.at "velocity") (← o.req "velocity")
  let p ← positive (o.at "pressure") (← o.req "pressure")
  let mx := density * vx
  let my := density * vy
  let u := Euler.state density mx my (p / (gamma - 1) + (mx * vx + my * vy) / 2)
  unless admissible gamma u do throw s!"{path}: inadmissible conserved Euler state"
  return u

private def readInput (o : Obj) (n nb : Nat) : D (Input n nb) := do
  let j ← o.req "model"
  let model ← obj "$.model" j ["name", "velocity", "gamma"]
  let name ← choice (model.at "name") ["advection", "euler", "burgers"] (← model.req "name")
  let initial ← obj "$.initial_condition" (← o.req "initial_condition") ["values"]
  let boundary ← o.req "boundary_condition"
  let prescribed : D Obj := do
    let b ← obj "$.boundary_condition" boundary ["kind", "values"]
    let _ ← choice (b.at "kind") ["prescribed"] (← b.req "kind")
    return b
  if name == "advection" then
    let model ← obj "$.model" j ["name", "velocity"]
    let velocity ← point (model.at "velocity") (← model.req "velocity")
    let b ← prescribed
    return .scalar velocity (← values initial n number) (← values b nb number)
  else if name == "burgers" then
    let _ ← obj "$.model" j ["name"]
    let b ← prescribed
    return .burgers (← values initial n number) (← values b nb number)
  else
    let model ← obj "$.model" j ["name", "gamma"]
    let gamma ← number (model.at "gamma") (← model.req "gamma")
    unless gamma > 1 do throw "$.model.gamma: must be greater than 1"
    let b ← obj "$.boundary_condition" boundary ["kind"]
    let _ ← choice (b.at "kind") ["copy-owner"] (← b.req "kind")
    return .euler gamma (← values initial n (primitive gamma))

def selected (o : Obj) : Bool :=
  ((o.get? "mesh").bind fun j => (j.getObjVal? "kind").toOption) == some (.str "indexed-2d")

def decode2 (o : Obj) : D Case := do
  let _ ← (o.get? "description").mapM (str (o.at "description"))
  for key in ["constants", "exact_solution"] do
    if (o.get? key).isSome then throw s!"{o.at key}: unsupported on indexed-2d"
  let geometry ← obj "$.mesh" (← o.req "mesh") ["kind", "name", "cells", "faces", "boundaries"]
  let _ ← choice (geometry.at "kind") ["indexed-2d"] (← geometry.req "kind")
  let name ← (geometry.get? "name").elim (pure "indexed-2d") (str (geometry.at "name"))
  let records ← readRecords geometry
  let mesh ← decodeRecords records
  let input ← readInput o records.cells.size records.boundaries.size
  let scheme ← obj "$.scheme" (← o.req "scheme") ["reconstruction", "flux"]
  let _ ← choice (scheme.at "reconstruction") ["first-order"] (← scheme.req "reconstruction")
  let isBurgers := match input with | .burgers .. => true | _ => false
  let flux ← decodeBurgersFlux (scheme.get? "flux") isBurgers .firstOrder
  let timeJson ← o.req "time"
  let time ← obj "$.time" timeJson ["integrator", "policy", "dt", "steps", "final_time", "cfl", "cfl_max"]
  let control ← if (time.get? "cfl").isSome || (time.get? "final_time").isSome then do
    let field := if (time.get? "cfl").isSome then "cfl" else "final_time"
    if let .scalar .. := input then
      throw s!"{time.at field}: CFL-controlled indexed runs require Euler or Burgers"
    let options ← decodeTime timeJson
    if isBurgers then checkContractCfl options
    let _ ← choice "$.time.integrator" ["fe"] (toJson options.integrator)
    pure (TimeControl.cfl options)
  else do
    let time ← obj "$.time" timeJson ["integrator", "policy", "dt", "steps"]
    let _ ← choice (time.at "integrator") ["fe"] (← time.req "integrator")
    let _ ← choice (time.at "policy") ["fixed"] (← time.req "policy")
    let dt ← positive (time.at "dt") (← time.req "dt")
    let steps ← natAtLeast (time.at "steps") 0 (← time.req "steps")
    if steps > 10^9 then throw "$.time.steps: must be at most 1000000000"
    unless (dt * steps.toFloat).isFinite do throw "$.time.dt: total run time must be finite"
    pure (TimeControl.benchmark dt steps)
  let snapshotEvery ← match o.get? "output" with
    | none => pure none
    | some j => do
      let out ← obj "$.output" j ["snapshot_every"]
      (out.get? "snapshot_every").mapM (natAtLeast (out.at "snapshot_every") 1)
  return ⟨records, mesh, input, name, control, snapshotEvery, flux⟩

def eulerCoordinates (u : Euler.State Float) : List Float := [u 0, u 1, u 2, u 3]

def eulerComponents : List String :=
  ["density", "x_momentum_density", "y_momentum_density", "total_energy_density"]

def copyOwner (m : CFDLean.Exec.Mesh2D.Mesh Float n ni nb) (u : Values S n) : Values S nb :=
  m.boundary.map fun b => u[b.1]

def report (c : Case) : Json :=
  let pair := fun (x, y) => [word x, word y]
  let volumes := c.mesh.volume.toArray.map word
  let faces := c.mesh.interior.toArray.map fun f =>
    Json.mkObj [("owner", toJson f.owner.val), ("neighbour", toJson f.neighbor.val),
      ("area_words", toJson (pair f.area))]
  let boundaries := c.mesh.boundary.toArray.mapIdx fun i (owner, area) =>
    Json.mkObj [("owner", toJson owner.val), ("area_words", toJson (pair area)),
      ("name", toJson c.records.boundaries[i]!.name)]
  let (model, components, state, exterior) := match c.input with
    | .scalar velocity u ext =>
      (Json.mkObj [("name", toJson "advection"), ("velocity_words", toJson (pair velocity))],
        ["u"], u.toArray.map fun x => [word x], ext.toArray.map fun x => [word x])
    | .burgers u ext =>
      (Json.mkObj [("name", toJson "burgers")], ["u"],
        u.toArray.map fun x => [word x], ext.toArray.map fun x => [word x])
    | .euler gamma u =>
      (Json.mkObj [("name", toJson "euler"), ("gamma_word", toJson (word gamma))], eulerComponents,
        u.toArray.map (fun x => (eulerCoordinates x).map word),
        (copyOwner c.mesh u).toArray.map (fun x => (eulerCoordinates x).map word))
  let hash := fun j : Json => Sha256.hash j.compress.toUTF8
  Json.mkObj ([
    ("schema_version", toJson (2 : Nat)), ("model", model),
    ("mesh", Json.mkObj [("kind", toJson "indexed-2d"), ("name", toJson c.name),
      ("cells", toJson c.records.cells.size)]),
    ("volumes", toJson volumes), ("faces", toJson faces), ("boundaries", toJson boundaries),
    ("centers", toJson (c.records.cells.map (pair ·.center))),
    ("vertices", toJson (c.records.cells.map (·.vertices.map pair))),
    ("initial_condition", Json.mkObj [("components", toJson components), ("state", toJson state)]),
    ("boundary_condition", Json.mkObj [("state", toJson exterior)]),
    ("time", match c.time with
      | .benchmark dt steps => Json.mkObj [("integrator", toJson "fe"), ("policy", toJson "fixed"),
          ("dt_word", toJson (word dt)), ("steps", toJson steps)]
      | .cfl options => Json.mkObj ([("integrator", toJson options.integrator), ("policy", toJson options.policy),
          ("cfl_word", toJson (word options.cfl)), ("cfl_max_word", toJson (word options.cflMax))] ++
          match options.stop with
          | .finalTime t => [("final_time_word", toJson (word t))]
          | .steps n => [("steps", toJson n)])),
    ("volumes_words_sha256", toJson (Planar.wordsHash volumes)),
    ("faces_words_sha256", toJson (hash (toJson faces))),
    ("boundaries_words_sha256", toJson (hash (toJson boundaries))),
    ("initial_state_words_sha256", toJson (Planar.wordsHash (state.flatMap List.toArray))),
    ("exterior_state_words_sha256", toJson (Planar.wordsHash (exterior.flatMap List.toArray)))] ++
    (c.flux.toList.map fun flux => ("scheme", Json.mkObj [
      ("reconstruction", toJson "first-order"), ("flux", toJson flux.name)])))
end CaseFile.Indexed

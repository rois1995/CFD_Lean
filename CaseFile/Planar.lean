import CaseFile
import CFDLean.Exec.PeriodicMeshSeam

/-! Schema version 2 and tensor-product sampling on the periodic affine mesh. -/

namespace CaseFile.Planar
open Lean CFDLean.Exec.Mesh2D

inductive Model where
  | advection (velocity : Area Float)
  | burgers

structure Condition where
  sampling : Sampling
  u : Field

structure Case where
  model : Model
  constants : Array Constant
  cells : Nat
  shear : Float
  initial : Condition
  exact : Option Condition
  scheme : Reconstruction
  time : Time
  snapshotEvery : Option Nat

private def decodeModel (j : Json) : D Model := do
  let o ← obj "$.model" j ["name", "velocity"]
  let name ← choice (o.at "name") ["advection", "burgers"] (← o.req "name")
  if name == "burgers" then
    if (o.get? "velocity").isSome then throw "$.model.velocity: Burgers has a fixed flux direction"
    return .burgers
  let .arr #[x, y] ← o.req "velocity"
    | throw "$.model.velocity: expected two finite numbers [ax, ay]"
  return .advection (← number "$.model.velocity[0]" x, ← number "$.model.velocity[1]" y)

private def decodeCondition (path : String) (names : Array String) (hasTime : Bool) (j : Json) :
    D Condition := do
  let o ← obj path j ["sampling", "u"]
  return ⟨← decodeSampling (o.at "sampling") (← o.req "sampling"),
    ← expression (o.at "u") (.planar names hasTime) (← o.req "u")⟩

def caseHeader (text : String) : D (Obj × Nat) := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw s!"$: invalid JSON: {e}"
  let o ← obj "$" j ["schema_version", "description", "model", "constants", "mesh", "initial_condition",
    "exact_solution", "scheme", "time", "output", "boundary_condition"]
  let version ← natAtLeast (o.at "schema_version") 0 (← o.req "schema_version")
  if version != 2 && (o.get? "boundary_condition").isSome then
    throw "$.boundary_condition: unknown key"
  return (o, version)

private def decodeScheme (j : Json) : D Reconstruction := do
  let o ← obj "$.scheme" j ["reconstruction", "limiter"]
  let scheme ← choice (o.at "reconstruction") ["first-order", "muscl"] (← o.req "reconstruction")
  match scheme, o.get? "limiter" with
  | "muscl", some limiter =>
    return .muscl (← choice (o.at "limiter") ["none", "barth-jespersen"] limiter)
  | "muscl", none => return .muscl "none"
  | _, some _ => throw "$.scheme.limiter: limiter is only used with muscl reconstruction"
  | _, none => return .firstOrder

def decode2 (o : Obj) : D Case := do
  if (o.get? "boundary_condition").isSome then throw "$.boundary_condition: unknown key"
  let _ ← (o.get? "description").mapM (str (o.at "description"))
  let model ← decodeModel (← o.req "model")
  let constants ← (o.get? "constants").elim (pure #[]) decodeConstants
  let names := constants.map (·.name)
  let mesh ← obj "$.mesh" (← o.req "mesh") ["kind", "cells", "shear"]
  let _ ← choice (mesh.at "kind") ["periodic-2d"] (← mesh.req "kind")
  let cells ← natAtLeast (mesh.at "cells") 2 (← mesh.req "cells")
  if cells * cells > maxCells then throw s!"$.mesh.cells: squared cell count must be at most {maxCells}"
  let shear ← (mesh.get? "shear").elim (pure 0) (number (mesh.at "shear"))
  let initial ← decodeCondition "$.initial_condition" names false (← o.req "initial_condition")
  let exact ← (o.get? "exact_solution").mapM (decodeCondition "$.exact_solution" names true)
  let scheme ← decodeScheme (← o.req "scheme")
  let time ← decodeTime (← o.req "time")
  let snapshotEvery ← match o.get? "output" with
    | none => pure none
    | some j => do
      let out ← obj "$.output" j ["snapshot_every"]
      (out.get? "snapshot_every").mapM (natAtLeast (out.at "snapshot_every") 1)
  return { model, constants, cells, shear, initial, exact, scheme, time, snapshotEvery }

def decode (text : String) : D Case := do
  let (o, version) ← caseHeader text
  if version != 2 then throw "$.schema_version: periodic fv2d requires schema version 2"
  decode2 o

private def finitePoint (p : Area Float) : Bool := p.1.isFinite && p.2.isFinite

structure Resolved (n : Nat) where
  grid : Periodic.Generated Float n
  seam : Periodic.SeamData Float n
  vertices : Array (List (Area Float))
  initial : Array Float

def spacing (n : Nat) : Float := 1 / n.toFloat
variable {n : Nat}

private def sample (path : String) (c : Case) (grid : Periodic.Generated Float n) (condition : Condition)
    (t : Float) : D (Array Float) := do
  let consts := c.constants.map (·.value)
  let evaluate (x y : Float) := Expr.eval { x, y, t, consts } condition.u.expr
  let checked (i : Nat) (x y : Float) : D Float := do
    let u := evaluate x y
    if !x.isFinite || !y.isFinite || !u.isFinite then
      throw s!"{path}.u: non-finite value or sample point in cell {i} (x = {x}, y = {y})"
    return u
  let q := spacing n
  let (split, points) := match condition.sampling with
    | .center => (1, 0)
    | .gauss k => (1, k)
    | .composite m k => (m, k)
  let rule := if points == 0 then #[] else gaussRule points
  let h := q / split.toFloat
  let axis (x : Float) : Array (Float × Float) := Id.run do
    let mut samples := #[]
    for j in [0:split] do
      let center := if split == 1 then x else x - q / 2 + (j.toFloat + 0.5) * h
      for (node, weight) in rule do
        samples := samples.push (center + h / 2 * node, weight / (2 * split.toFloat))
    return samples
  let xs := (Array.range n).map fun i => axis ((i.toFloat + 0.5) * q)
  let mut result := #[]
  for i in [:n * n] do
    if points == 0 then
      let (x, y) := grid.centers.toArray[i]!
      result := result.push (← checked i x y)
    else
      let mut sum := 0.0
      for (y, wy) in xs[i / n]! do
        for (xi, wx) in xs[i % n]! do
          let u ← checked i (xi + c.shear * y) y
          sum := sum + (wx * wy) * u
      if !sum.isFinite then throw s!"{path}.u: non-finite average in cell {i}"
      result := result.push sum
  return result

def resolve (c : Case) {n : Nat} (h : 2 ≤ n) : D (Resolved n) := do
  if n * n > maxCells then throw s!"$.mesh.cells: squared cell count must be at most {maxCells}"
  for (path, condition) in [("$.initial_condition", some c.initial), ("$.exact_solution", c.exact)] do
    if let some v := condition then
      let budget := n * n * (v.sampling.pointsPerCell ^ 2)
      if budget > maxPoints then
        throw s!"{path}.sampling: cells × points per cell = {budget} exceeds {maxPoints}"
  let grid := Periodic.generate h Nat.toFloat c.shear
  let seam := Periodic.generateSeam h Nat.toFloat c.shear
  let q := spacing n
  let corner := fun i j : Nat => (i.toFloat * q + c.shear * (j.toFloat * q), j.toFloat * q)
  let vertices := Array.ofFn fun i : Fin (n * n) =>
    let (row, column) := (CFDLean.PeriodicMesh2D.cellIndex n).symm i
    let ix := column.val
    let iy := row.val
    [corner ix iy, corner (ix + 1) iy, corner (ix + 1) (iy + 1), corner ix (iy + 1)]
  if !grid.scaleSquared.isFinite || grid.scaleSquared ≤ 0 ||
      grid.centers.toArray.any (! finitePoint ·) ||
      grid.midpoints.toArray.any (! finitePoint ·) ||
      grid.mesh.interior.toArray.any (fun face => !finitePoint face.area) ||
      seam.displacements.toArray.any (fun p => !(finitePoint p.1 && finitePoint p.2)) ||
      seam.offsets.toArray.any (fun p => !(finitePoint p.1 && finitePoint p.2)) ||
      vertices.any (fun corners => corners.any (! finitePoint ·)) then
    throw "$.mesh.shear: invalid periodic geometry"
  return ⟨grid, seam, vertices, ← sample "$.initial_condition" c grid c.initial 0⟩

def reference (c : Case) (r : Resolved n) (time : Option Float) : D (Option (Array Float)) := do
  match c.exact, time with
  | none, _ => pure none
  | some _, none => throw "$.exact_solution: the case has an exact solution, so a time is required"
  | some condition, some t =>
    if !t.isFinite || t < 0 then throw "time must be finite and nonnegative"
    return some (← sample "$.exact_solution" c r.grid condition t)

def wordsHash (words : Array String) : String :=
  Sha256.hash (Lean.toJson words).compress.toUTF8

def samplingJson (sampling : Sampling) : Json :=
  let rule := match sampling with
    | .center => "affine cell center"
    | .gauss n => s!"tensor-product {n} × {n} Gauss-Legendre per cell"
    | .composite m n => s!"{m} × {m} subcells with {n} × {n} Gauss-Legendre points each"
  match sampling.toJson with
  | .obj fields => .obj (fields.insert "rule" (toJson rule))
  | other => other

private def pointWords (p : Area Float) : List String := [word p.1, word p.2]

def geometryHashes (r : Resolved n) : List (String × Json) :=
  [("widths_words_sha256", toJson (wordsHash (Array.replicate (n * n) (word (spacing n))))),
   ("centers_words_sha256", toJson (wordsHash (r.grid.centers.toArray.flatMap (pointWords · |>.toArray)))),
   ("vertices_words_sha256", toJson (wordsHash (r.vertices.flatMap (fun vs => (vs.flatMap pointWords).toArray)))),
   ("initial_state_words_sha256", toJson (wordsHash (r.initial.map word)))]

def report (c : Case) (r : Resolved n) (t : Option Float) : D Json := do
  let exact ← reference c r t
  let condition (f : Condition) (values : Array Float) (extra : List (String × Json)) :=
    Json.mkObj ([("sampling", samplingJson f.sampling), ("fields", Json.mkObj [("u", toJson f.u.source)]),
      ("components", toJson ["u"]), ("state", toJson (values.map fun x => [word x]))] ++ extra)
  let model := match c.model with
    | .advection (ax, ay) =>
      Json.mkObj [("name", toJson "advection"), ("velocity_words", toJson [word ax, word ay])]
    | .burgers => Json.mkObj [("name", toJson "burgers")]
  let scheme := match c.scheme with
    | .muscl limiter => [("reconstruction", toJson "muscl"), ("limiter", toJson limiter)]
    | _ => [("reconstruction", toJson "first-order")]
  let stop := match c.time.stop with
    | .finalTime finish => ("final_time_word", toJson (word finish))
    | .steps count => ("steps", toJson count)
  return Json.mkObj ([
    ("schema_version", toJson (2 : Nat)),
    ("model", model),
    ("mesh", Json.mkObj [("kind", toJson "periodic-2d"), ("cells", toJson n),
      ("total_cells", toJson (n * n)), ("shear_word", toJson (word c.shear))]),
    ("centers", toJson (r.grid.centers.toArray.map pointWords)),
    ("vertices", toJson (r.vertices.map (·.map pointWords))),
    ("initial_condition", condition c.initial r.initial []),
    ("exact_solution", match c.exact, exact, t with
      | some f, some values, some time =>
        condition f values [("time_word", toJson (word time)),
          ("state_words_sha256", toJson (wordsHash (values.map word)))]
      | _, _, _ => Json.null),
    ("scheme", Json.mkObj scheme),
    ("time", Json.mkObj ([("integrator", toJson c.time.integrator), ("policy", toJson c.time.policy),
      ("cfl_word", toJson (word c.time.cfl)), ("cfl_max_word", toJson (word c.time.cflMax)), stop])),
    ("output", Json.mkObj [("snapshot_every", toJson c.snapshotEvery)])] ++ geometryHashes r)

end CaseFile.Planar

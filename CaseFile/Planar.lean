import CaseFile
import CFDLean.Exec.Euler2D
import CFDLean.Exec.PeriodicMeshSeam

/-! Schema version 2 and tensor-product sampling on the periodic affine mesh. -/

namespace CaseFile.Planar
open Lean CFDLean.Exec.Mesh2D

inductive Model where
  | advection (velocity : Area Float)
  | burgers
  | euler (gamma : Float)

inductive Fields where
  | scalar (u : Field)
  | euler (density vx vy pressure : Field)

structure Condition where
  sampling : Sampling
  fields : Fields

structure Case where
  model : Model
  constants : Array Constant
  cells : Nat
  shear : Float
  initial : Condition
  exact : Option Condition
  scheme : Reconstruction
  flux : Option BurgersFlux := none
  invariantDomain : Option InvariantDomain := none
  time : Time
  snapshotEvery : Option Nat

private def decodeModel (j : Json) : D Model := do
  let o ← obj "$.model" j ["name", "velocity", "gamma"]
  let name ← choice (o.at "name") ["advection", "burgers", "euler"] (← o.req "name")
  if name == "euler" then
    let o ← obj "$.model" j ["name", "gamma"]
    let gamma ← number (o.at "gamma") (← o.req "gamma")
    if gamma ≤ 1 then throw "$.model.gamma: must be greater than 1"
    return .euler gamma
  let o ← obj "$.model" j ["name", "velocity"]
  if name == "burgers" then
    if (o.get? "velocity").isSome then throw "$.model.velocity: Burgers has a fixed flux direction"
    return .burgers
  let .arr #[x, y] ← o.req "velocity"
    | throw "$.model.velocity: expected two finite numbers [ax, ay]"
  return .advection (← number "$.model.velocity[0]" x, ← number "$.model.velocity[1]" y)

private def decodeCondition (model : Model) (path : String) (names : Array String) (hasTime : Bool)
    (j : Json) : D Condition := do
  let vars := Expr.Scope.planar names hasTime
  if let .euler _ := model then
    let o ← obj path j ["sampling", "density", "velocity", "pressure"]
    let sampling ← decodeSampling (o.at "sampling") (← o.req "sampling")
    let rho ← expression (o.at "density") vars (← o.req "density")
    let .arr #[x, y] ← o.req "velocity" | throw s!"{path}.velocity: expected two expressions [vx, vy]"
    let vx ← expression (o.at "velocity" ++ "[0]") vars x
    let vy ← expression (o.at "velocity" ++ "[1]") vars y
    let p ← expression (o.at "pressure") vars (← o.req "pressure")
    return ⟨sampling, .euler rho vx vy p⟩
  let o ← obj path j ["sampling", "u"]
  return ⟨← decodeSampling (o.at "sampling") (← o.req "sampling"),
    .scalar (← expression (o.at "u") vars (← o.req "u"))⟩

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

def decode2With (o : Obj) (affineEuler : Bool) : D Case := do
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
  let initial ← decodeCondition model "$.initial_condition" names false (← o.req "initial_condition")
  let exact ← (o.get? "exact_solution").mapM (decodeCondition model "$.exact_solution" names true)
  let schemeJson ← o.req "scheme"
  let scheme ← CaseFile.decodeScheme schemeJson
  let isBurgers := match model with | .burgers => true | _ => false
  let flux ← decodeBurgersFlux (schemeJson.getObjVal? "flux").toOption isBurgers scheme
  let modelName := match model with | .burgers => "burgers" | .euler _ => "euler" | .advection _ => "advection"
  let invariantDomain ← decodeInvariantDomain schemeJson modelName scheme (shear == 0)
  if let .euler _ := model then
    if shear != 0 && !affineEuler then throw "$.mesh.shear: periodic Euler requires a Cartesian mesh"
  let extended := affineEuler && modelName == "euler"
  if let .muscl limiter := scheme then
    if limiter != "none" && limiter != "barth-jespersen" then
      if let .advection _ := model then
        throw "$.scheme.limiter: directional limiters are available for Burgers and Euler in 2D"
      if shear != 0 && !extended then throw "$.mesh.shear: directional limiters require a Cartesian mesh"
  if let .weno _ := scheme then
    if let .advection _ := model then
      throw "$.scheme.reconstruction: WENO is available for Burgers and Euler in 2D"
    if shear != 0 && !extended then throw "$.mesh.shear: WENO requires a Cartesian mesh"
  let time ← decodeTime (← o.req "time")
  if flux == some .hll then checkContractCfl time
  if invariantDomain.isSome then checkInvariantDomainCfl time
  let snapshotEvery ← match o.get? "output" with
    | none => pure none
    | some j => do
      let out ← obj "$.output" j ["snapshot_every"]
      (out.get? "snapshot_every").mapM (natAtLeast (out.at "snapshot_every") 1)
  return { model, constants, cells, shear, initial, exact, scheme, flux, invariantDomain, time, snapshotEvery }

def decode2 (o : Obj) : D Case := decode2With o false

def decode (text : String) : D Case := do
  let (o, version) ← caseHeader text
  if version != 2 then throw "$.schema_version: periodic fv2d requires schema version 2"
  decode2 o

private def finitePoint (p : Area Float) : Bool := p.1.isFinite && p.2.isFinite

/-- Store density, the two momenta and energy as values at the driver boundary. -/
abbrev EulerCell := Vector Float 4

def eulerCell (u : Euler.State Float) : EulerCell := #v[u 0, u 1, u 2, u 3]

def eulerCoordinates (u : EulerCell) : List Float := u.toArray.toList

def eulerComponents : List String :=
  ["density", "x_momentum_density", "y_momentum_density", "total_energy_density"]

def eulerAdmissible (gamma : Float) (u : EulerCell) : Bool :=
  let p := Euler.pressure gamma u.get
  u.toArray.all (·.isFinite) && u[0] > 0 && p.isFinite && p > 0

inductive Sampled where
  | scalar (values : Array Float)
  | euler (values : Array EulerCell)

def Sampled.scalar? : Sampled → Option (Array Float)
  | .scalar values => some values
  | _ => none

def Sampled.euler? : Sampled → Option (Array EulerCell)
  | .euler values => some values
  | _ => none

private def Sampled.rows : Sampled → Array (List Float)
  | .scalar values => values.map fun u => [u]
  | .euler values => values.map eulerCoordinates

private def Sampled.components : Sampled → List String
  | .scalar _ => ["u"]
  | .euler _ => eulerComponents

structure Resolved (n : Nat) where
  grid : Periodic.Generated Float n
  seam : Periodic.SeamData Float n
  vertices : Array (List (Area Float))
  initial : Sampled

def spacing (n : Nat) : Float := 1 / n.toFloat
variable {n : Nat}

private def sampleField {S : Type} (c : Case) (grid : Periodic.Generated Float n)
    (sampling : Sampling) (zero : S) (add : S → S → S) (scale : Float → S → S)
    (checked : Nat → Float → Float → D S) (valid : S → Bool) (averageError : Nat → String) :
    D (Array S) := do
  let q := spacing n
  let (split, points) := match sampling with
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
      let mut sum := zero
      for (y, wy) in xs[i / n]! do
        for (xi, wx) in xs[i % n]! do
          let u ← checked i (xi + c.shear * y) y
          sum := add sum (scale (wx * wy) u)
      unless valid sum do throw (averageError i)
      result := result.push sum
  return result

private def sample (path : String) (c : Case) (grid : Periodic.Generated Float n) (condition : Condition)
    (t : Float) : D Sampled := do
  let consts := c.constants.map (·.value)
  let evaluate (field : Field) (key : String) (i : Nat) (x y : Float) : D Float := do
    let value := Expr.eval { x, y, t, consts } field.expr
    if !x.isFinite || !y.isFinite || !value.isFinite then
      throw s!"{path}.{key}: non-finite value or sample point in cell {i} (x = {x}, y = {y})"
    return value
  match c.model, condition.fields with
  | .advection _, .scalar u | .burgers, .scalar u =>
    return .scalar (← sampleField c grid condition.sampling 0 (· + ·) (· * ·)
      (evaluate u "u") Float.isFinite (fun i => s!"{path}.u: non-finite average in cell {i}"))
  | .euler gamma, .euler rho vx vy p =>
    let checked (i : Nat) (x y : Float) : D EulerCell := do
      let r ← evaluate rho "density" i x y
      let u ← evaluate vx "velocity[0]" i x y
      let v ← evaluate vy "velocity[1]" i x y
      let pressure ← evaluate p "pressure" i x y
      unless r > 0 do throw s!"{path}.density: must be positive in cell {i}"
      unless pressure > 0 do throw s!"{path}.pressure: must be positive in cell {i}"
      let mx := r * u
      let my := r * v
      let q := #v[r, mx, my, pressure / (gamma - 1) + (mx * u + my * v) / 2]
      unless eulerAdmissible gamma q do throw s!"{path}: inadmissible conserved state in cell {i}"
      return q
    return .euler (← sampleField c grid condition.sampling (#v[0, 0, 0, 0])
      (fun a b => Vector.ofFn fun k => a[k] + b[k]) (fun w a => Vector.ofFn fun k => w * a[k])
      checked (eulerAdmissible gamma)
      (fun i => s!"{path}: inadmissible averaged state in cell {i}"))
  | _, _ => throw s!"{path}: fields do not match the model"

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

def reference (c : Case) (r : Resolved n) (time : Option Float) : D (Option Sampled) := do
  match c.exact, time with
  | none, _ => pure none
  | some _, none => throw "$.exact_solution: the case has an exact solution, so a time is required"
  | some condition, some t =>
    if !t.isFinite || t < 0 then throw "time must be finite and nonnegative"
    return some (← sample "$.exact_solution" c r.grid condition t)

def wordsHash (words : Array String) : String :=
  Sha256.hash (Lean.toJson words).compress.toUTF8

private def Sampled.words : Sampled → Array String
  | .scalar values => values.map word
  | .euler values => (Array.ofFn fun i : Fin 4 => values.map (fun q => word q[i])).flatten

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
   ("initial_state_words_sha256", toJson (wordsHash r.initial.words))]

def report (c : Case) (r : Resolved n) (t : Option Float) : D Json := do
  let exact ← reference c r t
  let condition (f : Condition) (values : Sampled) (extra : List (String × Json)) :=
    let fields := match f.fields with
      | .scalar u => [("u", toJson u.source)]
      | .euler rho vx vy p => [("density", toJson rho.source), ("velocity", toJson [vx.source, vy.source]),
          ("pressure", toJson p.source)]
    Json.mkObj ([("sampling", samplingJson f.sampling), ("fields", Json.mkObj fields),
      ("components", toJson values.components), ("state", toJson (values.rows.map fun row => row.map word))] ++ extra)
  let model := match c.model with
    | .advection (ax, ay) =>
      Json.mkObj [("name", toJson "advection"), ("velocity_words", toJson [word ax, word ay])]
    | .burgers => Json.mkObj [("name", toJson "burgers")]
    | .euler gamma => Json.mkObj [("name", toJson "euler"), ("gamma_word", toJson (word gamma))]
  let scheme := match c.scheme with
    | .muscl limiter => [("reconstruction", toJson "muscl"), ("limiter", toJson limiter)]
    | .weno epsilon => [("reconstruction", toJson "weno-js5"), ("weno_epsilon_word", toJson (word epsilon))]
    | .firstOrder => [("reconstruction", toJson "first-order")]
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
          ("state_words_sha256", toJson (wordsHash values.words))]
      | _, _, _ => Json.null),
    ("scheme", Json.mkObj (scheme ++ (c.flux.toList.map fun flux => ("flux", toJson flux.name)))),
    ("time", Json.mkObj ([("integrator", toJson c.time.integrator), ("policy", toJson c.time.policy),
      ("cfl_word", toJson (word c.time.cfl)), ("cfl_max_word", toJson (word c.time.cflMax)), stop])),
    ("output", Json.mkObj [("snapshot_every", toJson c.snapshotEvery)])] ++ geometryHashes r)

end CaseFile.Planar

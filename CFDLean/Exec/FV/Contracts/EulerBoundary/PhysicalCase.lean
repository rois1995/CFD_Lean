import CaseFile.Indexed
import CaseFile.Mesh
import CFDLean.Exec.FV.Contracts.EulerBoundary.Line
import CFDLean.Exec.FV.Contracts.EulerBoundary.BoundaryExecution
import CFDLean.Exec.FV.Contracts.EulerFace.StageEvidence

/-! Case decoding for the opt-in fixed-schedule physical Euler route. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Lean CaseFile
open Mesh2D (Area Values)
open Multidimensional.NativeReplay (rawWord fitSize)
open CaseFile.Indexed (array point readRecords decodeRecords)

structure Patch where
  name : String
  policy : Policy
  fields : ExteriorField → Option Expr.Expr

structure PhysicalMesh where
  cells : Nat
  inside : Nat
  outside : Nat
  native : Mesh2D.Mesh Float cells inside outside
  exact : Mesh2D.Mesh ℚ cells inside outside
  positiveVolumes : ∀ i : Fin cells, 0 < exact.volume[i]
  closedCells : ∀ i : Fin cells, incidenceAreaSum exact i = (0, 0)
  vertices : Option (Values (Values (Area Float) 4) cells)
  exactVertices : Option (Values (Values (Area ℚ) 4) cells)
  centres : Values (Area Float) cells
  sampling : Values (Area Float) outside
  patchNames : Values String outside
  lineFaces : Array Float := #[]
  exactLineFaces : Array ℚ := #[]

structure Window where
  firstFace : Nat
  lastFace : Nat

structure PhysicalCase where
  dimension : Nat
  mesh : PhysicalMesh
  patches : Array Patch
  patchIndex : Values (Fin patches.size) mesh.outside
  constants : Array Float
  gamma : Float
  gammaExact : ℚ
  method : EulerFace.Method
  dt : Float
  dtExact : ℚ
  steps : Nat
  cflMax : Float
  cflExact : ℚ
  initial : Values (CartesianEuler.State Float) mesh.cells
  empirical : Bool
  window : Option Window

private def decodeWord (x : Float) : D ℚ := (exactWord x).mapError (·.reason)
private def areaWords (a : Area Float) : D (Area ℚ) := (exactArea a).mapError (·.reason)

private def decodeMesh {n ni nb : Nat} (mesh : Mesh2D.Mesh Float n ni nb) :
    D (Mesh2D.Mesh ℚ n ni nb) := do
  let volume ← mesh.volume.mapM decodeWord
  let inside ← mesh.interior.mapM fun f => do
    return ⟨f.owner, f.neighbor, f.distinct, ← areaWords f.area⟩
  let outside ← mesh.boundary.mapM fun (owner, area) => do
    return (owner, ← areaWords area)
  return ⟨volume, inside, outside⟩

private def quadTopology {α : Type} {n ni nb : Nat} (vertices : Fin n → Fin 4 → Area α) :
    Indexed2D.Topology α n ni nb where
  Node := Fin n × Fin 4
  Edge := Indexed2D.Face ni nb
  nodePosition := fun (cell, corner) => vertices cell corner
  cellNodes := fun cell => Array.ofFn fun corner => (cell, corner)
  faceEdges := fun face => #[face]

private def physicalTopology {α : Type} [Zero α] {n ni nb : Nat}
    (quad : Option (Values (Values (Area α) 4) n)) (linePoints : Array α) :
    Indexed2D.Topology α n ni nb :=
  match quad with
  | some vertices => quadTopology (fun i j => vertices[i][j])
  | none =>
    { Node := Fin (n+1)
      Edge := Indexed2D.Face ni nb
      nodePosition := fun i => (linePoints[i.val]?.getD 0, 0)
      cellNodes := fun i => #[i.castSucc, i.succ]
      faceEdges := fun f => #[f] }

def PhysicalMesh.nativeTopology (mesh : PhysicalMesh) :
    Indexed2D.Topology Float mesh.cells mesh.inside mesh.outside :=
  physicalTopology mesh.vertices mesh.lineFaces

def PhysicalMesh.exactTopology (mesh : PhysicalMesh) :
    Indexed2D.Topology ℚ mesh.cells mesh.inside mesh.outside :=
  physicalTopology mesh.exactVertices mesh.exactLineFaces

def physicalFloat (q : Rat) : Float :=
  let magnitude := CaseFile.ofRatio q.num.natAbs q.den
  if q.num < 0 then -magnitude else magnitude

private def indexedMesh (geometry : Obj) (limit : Nat) (copyOwner : Bool := false) : D PhysicalMesh := do
  if limit != 256 then
    let cells ← (← geometry.req "cells").getArr?
    unless cells.size ≤ limit do throw "physical-mesh-scope"
  let records ← readRecords geometry (sampleCentres := !copyOwner)
  unless records.cells.size ≤ limit && records.faces.size ≤ 4 * records.cells.size &&
    records.boundaries.size ≤ 4 * records.cells.size do
    throw "physical-mesh-scope"
  let mesh : CaseFile.Indexed.Records.Decoded records ← decodeRecords records
  let exact ← decodeMesh mesh
  let vertices : Values (Values (Area Float) 4) records.cells.size ← Vector.ofFnM fun i : Fin records.cells.size => fitSize 4 records.cells[i].vertices
  let rational ← vertices.mapM fun v => v.mapM areaWords
  let centres := vertices.map fun v =>
    ((v[0].1 + v[1].1 + v[2].1 + v[3].1)/4, (v[0].2 + v[1].2 + v[2].2 + v[3].2)/4)
  let (samples, exactSamples) ← if copyOwner then do
    let points := exact.boundary.map fun (owner, area) => ownerMidpoint rational[owner].get area
    pure (points.map fun (x, y) => (physicalFloat x, physicalFloat y), points)
  else do
    let raw ← array (geometry.at "boundaries") (← geometry.req "boundaries") fun path j => do
      point (path ++ ".center") (← j.getObjVal? "center")
    let samples ← fitSize records.boundaries.size raw
    let exactSamples ← samples.mapM areaWords
    pure (samples, exactSamples)
  let tags ← if copyOwner then pure (Vector.replicate records.boundaries.size "copy-owner") else
    Vector.ofFnM fun i : Fin records.boundaries.size =>
      records.boundaries[i].name.elim (.error "missing-boundary-patch") Except.ok
  let checked ← (checkGeometry exact (fun i j => rational[i][j]) exactSamples.get).mapError fun
    | .invalidCell => "invalid-boundary-cell"
    | .duplicateIncidence => "duplicate-boundary-incidence"
    | .interiorOrientation | .boundaryOrientation => "boundary-orientation-mismatch"
    | .incompleteIncidences => "incomplete-boundary-incidences"
  return ⟨records.cells.size, records.faces.size, records.boundaries.size, mesh, exact,
    (fun i => (checked.volumes i).2.1), checked.closure,
    some vertices, some rational, centres, samples, tags, #[], #[]⟩

private def boundedMesh (geometry : Obj) : D PhysicalMesh := do
  let count : Nat ← natAtLeast (geometry.at "cells") 1 (← geometry.req "cells")
  let .succ n := count | throw "physical-mesh-scope"
  unless count ≤ 256 do throw "physical-mesh-scope"
  let lo ← number (geometry.at "left") (← geometry.req "left")
  let hi ← number (geometry.at "right") (← geometry.req "right")
  let dx := (hi-lo) / count.toFloat
  let loQ ← decodeWord lo
  let dxQ ← decodeWord dx
  let hiQ ← decodeWord hi
  let Decidable.isTrue positive := (inferInstance : Decidable (0 < dxQ)) | throw "invalid-line-cells"
  unless loQ + (count : ℚ)*dxQ == hiQ do throw "invalid-line-cells"
  let exact := lineRecords n dxQ
  let Decidable.isTrue closed := (inferInstance :
    Decidable (∀ i : Fin (n+1), incidenceAreaSum exact i = (0, 0))) | throw "invalid-line-closure"
  let edges := Vector.ofFn fun i : Fin (n+2) => lo + i.val.toFloat*dx
  let exactEdges ← edges.mapM decodeWord
  for i in List.finRange (n+2) do
    unless exactEdges[i] == loQ + (i.val : ℚ)*dxQ do throw "invalid-line-cells"
  let centres := Vector.ofFn fun i : Fin (n+1) => (lo + (i.val.toFloat+1/2)*dx, 0)
  let tags ← fitSize 2 (← array (geometry.at "patches") (← geometry.req "patches") str)
  return ⟨n+1, n, 2, lineRecords n dx, exact,
    (fun i => by simpa [exact, lineRecords] using positive), closed, none, none,
    centres, #v[(lo, 0), (hi, 0)], tags, edges.toArray, exactEdges.toArray⟩

/-- The selected grading defines the exact physical edges, and each native
location and width is rounded from that geometry. -/
private def gradedBoundedMesh (geometry : Obj) (grading : Grading)
    (constants : Array Float) : D PhysicalMesh := do
  let count ← natAtLeast (geometry.at "cells") 1 (← geometry.req "cells")
  let .succ n := count | throw "physical-mesh-scope"
  unless count ≤ 256 do throw "physical-mesh-scope"
  let lo ← number (geometry.at "left") (← geometry.req "left")
  let hi ← number (geometry.at "right") (← geometry.req "right")
  let loQ ← decodeWord lo
  let hiQ ← decodeWord hi
  unless loQ < hiQ do throw "invalid-line-cells"
  let sample ← CaseFile.resolveMesh count constants grading
  let nominal ← (← fitSize count sample.widths).mapM decodeWord
  let total := nominal.toArray.foldl (· + ·) 0
  unless 0 < total do throw "invalid-line-cells"
  let physical : Values Rat (n+2) := Vector.ofFn fun i : Fin (n+2) =>
    let length := (nominal.toArray.take i.val).foldl (· + ·) 0
    loQ + (hiQ-loQ)*(length/total)
  let edges := physical.map physicalFloat
  unless edges.toArray.all Float.isFinite &&
      (List.finRange (n+1)).all (fun i => edges[i.castSucc] < edges[i.succ]) do
    throw "invalid-line-cells"
  let widths := Vector.ofFn fun i : Fin (n+1) => physical[i.succ] - physical[i.castSucc]
  let Decidable.isTrue positive := (inferInstance : Decidable (∀ i : Fin (n+1), 0 < widths[i]))
    | throw "invalid-line-cells"
  let nativeWidths := widths.map physicalFloat
  unless nativeWidths.toArray.all (fun width => width.isFinite && 0 < width) do throw "invalid-line-cells"
  let exact := { lineRecords n (1 : Rat) with volume := widths }
  let native := { lineRecords n (1 : Float) with volume := nativeWidths }
  let Decidable.isTrue closed := (inferInstance :
    Decidable (∀ i : Fin (n+1), incidenceAreaSum exact i = (0, 0))) | throw "invalid-line-closure"
  let centres := Vector.ofFn fun i : Fin (n+1) =>
    (physicalFloat ((physical[i.castSucc] + physical[i.succ])/2), 0)
  let tags ← fitSize 2 (← array (geometry.at "patches") (← geometry.req "patches") str)
  return ⟨n+1, n, 2, native, exact, positive, closed, none, none, centres, #v[(lo, 0), (hi, 0)],
    tags, edges.toArray, physical.toArray⟩

private def readField (scope : Expr.Scope) (path : String) (value : Json) : D Expr.Expr :=
  match value with
  | .num _ => Expr.Expr.num <$> number path value
  | _ => (·.expr) <$> expression path scope value

private def readFields (dimension : Nat) (scope : Expr.Scope) (path : String) (j : Json) :
    D (ExteriorField → Option Expr.Expr) := do
  let allowed := if dimension == 1 then ["rho", "p", "vx"] else ["rho", "p", "vx", "vy"]
  let fields ← obj path j allowed
  let read (field : ExteriorField) := (fields.get? field.name).mapM (readField scope (fields.at field.name))
  let rho ← read .rho
  let p ← read .p
  let vx ← read .vx
  let vy ← if dimension == 1 then pure (some (.num 0)) else read .vy
  return fun | .rho => rho | .p => p | .vx => vx | .vy => vy

private def readPatch (dimension : Nat) (scope : Expr.Scope) (path : String) (j : Json) : D Patch := do
  let patch ← obj path j ["name", "kind", "realization", "fields"]
  let name ← str (patch.at "name") (← patch.req "name")
  let k ← choice (patch.at "kind") ["slip-wall", "symmetry", "open", "far-field"] (← patch.req "kind")
  let policy ← match k with
    | "slip-wall" => do
      let value ← choice (patch.at "realization") ["pressure", "reflected-rusanov"] (← patch.req "realization")
      pure (Policy.slipWall (if value == "pressure" then .pressure else .reflectedRusanov))
    | "symmetry" => pure Policy.symmetry
    | "open" => pure Policy.openBoundary
    | _ => pure Policy.farField
  if k != "slip-wall" && (patch.get? "realization").isSome then throw s!"{path}: unexpected realization"
  let fields ← match patch.get? "fields" with
    | none => pure fun f => if dimension == 1 && f == .vy then some (.num 0) else none
    | some j =>
      unless k == "open" || k == "far-field" do throw s!"{path}: wall fields are unsupported"
      readFields dimension scope (patch.at "fields") j
  return ⟨name, policy, fields⟩

private def readInitial (dimension : Nat) (scope : Expr.Scope) (constants : Array Float) (gamma : Float)
    {n : Nat} (centres : Values (Area Float) n) (j : Json) : D (Values (CartesianEuler.State Float) n) := do
  let input ← obj "$.initial_condition" j ["values", "fields", "words"]
  let values : Values (CartesianEuler.State Float) n ← match input.kvs with
    | [("values", raw)] => do
      unless dimension == 2 do throw "$.initial_condition.values: use fields or words for bounded-1d"
      fitSize n (← array (input.at "values") raw fun path j =>
        CartesianEuler.pack <$> CaseFile.Indexed.primitive gamma path j)
    | [("words", raw)] => do
      let rows : Array (CartesianEuler.State Float) ← array (input.at "words") raw fun path j => do
        let words ← array path j fun _ word => rawWord word
        if dimension == 1 then
          let line : Values Float 3 ← fitSize 3 words
          return #v[line.get 0, line.get 1, 0, line.get 2]
        fitSize 4 words
      fitSize n rows
    | [("fields", raw)] => do
      let fields ← readFields dimension scope (input.at "fields") raw
      centres.mapM fun p => do
        let read (field : ExteriorField) : D Float :=
          match fields field with
          | none => throw s!"{input.at "fields"}.{field.name}: missing initial field"
          | some f => pure (Expr.eval ⟨p.1, p.2, 0, 0, constants⟩ f)
        let rho ← read .rho
        let p ← read .p
        let vx ← read .vx
        let vy ← read .vy
        return CartesianEuler.pack (BoundaryPrimitive.conserved ⟨rho, p, (vx, vy)⟩ gamma)
    | _ => throw "$.initial_condition: expected exactly one of values, fields or words"
  unless values.toArray.all (admissibleFloat gamma) do throw "inadmissible-initial-state"
  return values

/-- Spatial inputs shared by native stage preparation across case versions. -/
structure PhysicalConfig where
  dimension : Nat
  mesh : PhysicalMesh
  patches : Array Patch
  patchIndex : Values (Fin patches.size) mesh.outside
  constants : Array Float
  gamma : Float
  gammaExact : ℚ

def PhysicalCase.config (c : PhysicalCase) : PhysicalConfig :=
  ⟨c.dimension, c.mesh, c.patches, c.patchIndex, c.constants, c.gamma, c.gammaExact⟩

/-- Validated inputs common to the historical and quadrature case versions. -/
structure PhysicalHeader extends PhysicalConfig where
  initialScope : Expr.Scope

def decodePhysicalHeaderWithLimit (dimension : Nat) (root : Obj) (boundaryKind : String)
    (indexedLimit : Nat) : D PhysicalHeader := do
  let version ← natAtLeast (root.at "schema_version") 1 (← root.req "schema_version")
  unless version == dimension && (dimension == 1 || dimension == 2) do throw "physical-schema-version"
  let _ ← (root.get? "description").mapM (str (root.at "description"))
  let constants : Array Constant ← (root.get? "constants").elim (pure #[]) decodeConstants
  let names := constants.map (·.name)
  let initialScope := if dimension == 1 then Expr.Scope.initial names else Expr.Scope.planar names false
  let boundaryScope := if dimension == 1 then Expr.Scope.exact names else Expr.Scope.planar names true
  let model ← obj "$.model" (← root.req "model") ["name", "gamma"]
  let _ ← choice (model.at "name") ["euler"] (← model.req "name")
  let gamma ← number (model.at "gamma") (← model.req "gamma")
  let g ← decodeWord gamma
  unless 1 < g do throw "physical-gamma"
  let geometricFields := if dimension == 1 then
    ["kind", "left", "right", "cells", "patches"] ++ if boundaryKind == "euler-physical-v2" then ["grading"] else []
    else ["kind", "name", "cells", "faces", "boundaries"]
  let geometry ← obj "$.mesh" (← root.req "mesh") geometricFields
  let _ ← choice (geometry.at "kind") [if dimension == 1 then "bounded-1d" else "indexed-2d"] (← geometry.req "kind")
  let _ ← (geometry.get? "name").mapM (str (geometry.at "name"))
  let copyOwner := boundaryKind == "copy-owner"
  if copyOwner && dimension != 2 then throw "copy-owner-requires-indexed-2d"
  let mesh ← if dimension == 1 then
    if boundaryKind == "euler-physical-v2" then do
      let grading ← (geometry.get? "grading").elim (pure Grading.uniform) (decodeGrading names)
      gradedBoundedMesh geometry grading (constants.map (·.value))
    else boundedMesh geometry
    else indexedMesh geometry indexedLimit copyOwner
  let keys := if copyOwner then ["kind"] else ["kind", "patches"]
  let boundary ← obj "$.boundary_condition" (← root.req "boundary_condition") keys
  let _ ← choice (boundary.at "kind") [boundaryKind] (← boundary.req "kind")
  let patches ← if copyOwner then
    pure (if mesh.outside == 0 then #[] else #[⟨"copy-owner", Policy.copyOwner, fun _ => none⟩])
  else array (boundary.at "patches") (← boundary.req "patches") (readPatch dimension boundaryScope)
  let patchNames := patches.map (·.name)
  unless decide patchNames.toList.Nodup && patchNames.all (fun name => mesh.patchNames.toArray.contains name) do
    throw "invalid-boundary-patch-coverage"
  let ids : Values (Fin patches.size) mesh.outside ← mesh.patchNames.mapM fun name => do
    let some i := patchNames.findIdx? (· == name) | throw "unknown-boundary-patch"
    if h : i < patches.size then pure (⟨i, h⟩ : Fin patches.size) else throw "unknown-boundary-patch"
  return ⟨⟨dimension, mesh, patches, ids, constants.map (·.value), gamma, g⟩, initialScope⟩

def PhysicalHeader.decodeInitial (h : PhysicalHeader) (root : Obj) :
    D (Values (CartesianEuler.State Float) h.mesh.cells) := do
  readInitial h.dimension h.initialScope h.constants h.gamma h.mesh.centres (← root.req "initial_condition")

def decodePhysicalHeader (dimension : Nat) (root : Obj) (boundaryKind : String) : D PhysicalHeader :=
  decodePhysicalHeaderWithLimit dimension root boundaryKind 256

def decodePhysical (dimension : Nat) (json : Json) : D PhysicalCase := do
  let root : Obj ← obj "$" json ["schema_version", "description", "constants", "model", "mesh",
    "initial_condition", "boundary_condition", "scheme", "time", "evidence", "measurement"]
  let h ← decodePhysicalHeader dimension root "euler-physical-v1"
  let scheme ← obj "$.scheme" (← root.req "scheme") ["reconstruction", "flux"]
  let _ ← choice (scheme.at "reconstruction") ["first-order"] (← scheme.req "reconstruction")
  let _ ← (scheme.get? "flux").mapM (choice (scheme.at "flux") ["rusanov"])
  let time ← obj "$.time" (← root.req "time") ["integrator", "policy", "dt", "steps", "cfl_max"]
  let _ ← choice (time.at "policy") ["fixed"] (← time.req "policy")
  let method ← choice (time.at "integrator") ["fe", "ssprk3"] (← time.req "integrator")
  let dt ← positive (time.at "dt") (← time.req "dt")
  let steps ← natAtLeast (time.at "steps") 1 (← time.req "steps")
  unless steps ≤ 256 do throw "physical-step-scope"
  let cflMax ← positive (time.at "cfl_max") (← time.req "cfl_max")
  let cfl ← decodeWord cflMax
  unless cfl ≤ 1/2 do throw "physical-cfl-scope"
  let initial ← h.decodeInitial root
  let evidence ← (root.get? "evidence").elim (pure "certified")
    (choice (root.at "evidence") ["certified", "empirical"])
  let window : Option Window ← (root.get? "measurement").mapM fun j => do
    unless dimension == 1 && evidence == "certified" do throw "window-scope"
    let o ← obj (root.at "measurement") j ["kind", "first_face", "last_face"]
    let _ ← choice (o.at "kind") ["euler1d-moving-shock-v1"] (← o.req "kind")
    return ⟨← natAtLeast (o.at "first_face") 0 (← o.req "first_face"),
      ← natAtLeast (o.at "last_face") 1 (← o.req "last_face")⟩
  let dtExact ← decodeWord dt
  return ⟨dimension, h.mesh, h.patches, h.patchIndex, h.constants, h.gamma, h.gammaExact,
    (if method == "fe" then .fe else .ssprk3), dt, dtExact, steps, cflMax, cfl, initial, evidence == "empirical", window⟩

def PhysicalConfig.patch (c : PhysicalConfig) (face : Fin c.mesh.outside) : Patch :=
  c.patches[c.patchIndex[face]]

def PhysicalConfig.sampleAt (c : PhysicalConfig) (face : Fin c.mesh.outside)
    (point : Area Float) (time : Float) (field : ExteriorField) : Option Float :=
  ((c.patch face).fields field).map (Expr.eval ⟨point.1, point.2, time, 0, c.constants⟩)

def PhysicalCase.patch (c : PhysicalCase) (face : Fin c.mesh.outside) : Patch :=
  c.config.patch face

def PhysicalCase.sampleAt (c : PhysicalCase) (face : Fin c.mesh.outside)
    (point : Area Float) (time : Float) (field : ExteriorField) : Option Float :=
  c.config.sampleAt face point time field

def PhysicalCase.sample (c : PhysicalCase) (face : Fin c.mesh.outside) (time : Float)
    (field : ExteriorField) : Option Float :=
  c.sampleAt face c.mesh.sampling[face] time field

end CFDLean.Exec.FV.Contracts.EulerBoundary

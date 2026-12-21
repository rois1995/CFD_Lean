import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage
import CFDLean.Exec.FV.Contracts.EulerBoundary.RunReport

/-! Native observations read the selected samples and transfers from the executed stage. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Values Area)

private def pointWords (p : Area Float) : Array String :=
  #[CaseFile.word p.1, CaseFile.word p.2]

private def axisName : ChartAxis → String
  | .alongColumns => "columns"
  | .alongRows => "rows"

private def auxiliaryAverageJson {order : Nat} (rule : BoundedReconstruction.AuxiliaryRule order) : Json :=
  Json.mkObj [("source_indices", toJson rule.sources.toArray),
    ("width", toJson (toString rule.width)),
    ("interval", toJson [toString (-rule.width), "0"]),
    ("moment_weights", toJson (rule.coefficients.toArray.map toString))]

/-- These plans are constant across visits. Record the coefficients of the
actual normal lift once per direction, in the inward coordinate of each end. -/
def musclClosureJson (columns : BoundedReconstruction.NormalLine)
    (rows : Option BoundedReconstruction.NormalLine := none) : Array Json :=
  let axis (direction : ChartAxis) : BoundedReconstruction.NormalLine → Option Json
    | .weno _ => none
    | .muscl line => some (Json.mkObj [
      ("axis", toJson (axisName direction)),
      ("configured_degree", toJson (2 : Nat)),
      ("degree", toJson (line.order - 1)),
      ("selection", toJson (if line.order == 2 then "two-cell-direction" else "quadratic-moments")),
      ("coordinate", toJson "inward-from-end"),
      ("left", auxiliaryAverageJson line.stencil.left[0]),
      ("right", auxiliaryAverageJson line.stencil.right[0])])
  #[axis .alongColumns columns, rows.bind (axis .alongRows)].filterMap id

private def siteJson {n : Nat} (site : Side n) : Json :=
  match site.polygonEdge with
  | some edge => Json.mkObj [("cell", toJson site.cell.val), ("edge", toJson edge)]
  | none => Json.mkObj [("cell", toJson site.cell.val), ("axis", toJson (axisName site.axis)),
    ("upper", toJson site.upper)]

private def nodeJson {n q : Nat} (geometry : FaceNodes n q) (j : Fin q) : List (String × Json) :=
  [("index", toJson j.val), ("point_words", toJson (pointWords geometry.locations[j])),
    ("weight_word", toJson (CaseFile.word geometry.weights[j]))]

private def faceJson {n q : Nat} {Node : Type} (face : IntegratedFace n q Node)
    (fields : Fin q → Node → List (String × Json)) (extra : List (String × Json)) : Json :=
  Json.mkObj (extra ++ [
    ("owner", siteJson face.geometry.owner),
    ("area_words", toJson (pointWords face.geometry.area)),
    ("rate_word", toJson (CaseFile.word face.rate)),
    ("transfer_words", toJson (nativeWords face.transfer)),
    ("nodes", .arr (Array.ofFn fun j : Fin q =>
      Json.mkObj (nodeJson face.geometry j ++ fields j face.nodes[j])))])

private def groupJson (line : HighOrderNative.Samples NativeState) : Json :=
  Json.mkObj [("left_words", toJson (nativeWords line.left)),
    ("middle_words", toJson (line.middle.map nativeWords)), ("right_words", toJson (nativeWords line.right))]

def nodeGroupWords {q : Nat} (groups : Array (Values (HighOrderNative.Samples NativeState) q)) : Json :=
  toJson (groups.map (·.toArray.map groupJson))

def nativeQuadratureStageJson {q : Nat} {E : Type} (c : PhysicalConfig) (selectionJson : E → Json)
    (stage : NativeForward c.mesh (IntegratedFace c.mesh.cells q (InteriorNode E))
      (IntegratedFace c.mesh.cells q (BoundaryNode E)) (PhysicalSamples NativeState q)) : Json :=
  Json.mkObj [
    ("label", toJson stage.label), ("kind", toJson "forward"), ("time_word", toJson (CaseFile.word stage.time)),
    ("input_words", statesJson stage.input), ("output_words", statesJson stage.output),
    ("cell_rate_words", toJson (stage.rates.toArray.map CaseFile.word)),
    ("column_samples", nodeGroupWords stage.prepared.columns),
    ("row_samples", nodeGroupWords stage.prepared.rows),
    ("interior", .arr (Array.ofFn fun f : Fin c.mesh.inside => faceJson stage.inside[f]
      (fun _ record => [
        ("left_words", toJson (nativeWords record.left)), ("right_words", toJson (nativeWords record.right)),
        ("coefficient_word", toJson (CaseFile.word record.realized.rate)),
        ("transfer_words", toJson (nativeWords record.realized.transfer)),
        ("selection", selectionJson record.selection)])
      [("face", toJson f.val), ("neighbor", toJson (c.mesh.native.interior[f].neighbor.val))])),
    ("boundary", .arr (Array.ofFn fun f : Fin c.mesh.outside => faceJson stage.outside[f]
      (fun _ record => [
        ("owner_words", toJson (nativeWords record.owner)),
        ("selection", record.selection.elim .null selectionJson),
        ("realized", nativeBoundaryJson record.realized)])
      [("face", toJson f.val), ("patch", toJson (c.patch f).name)]))]

/-- The selected sample rule uses the same normal groups for entropy and the
mean residual, with a separate half weight for each planar direction. -/
def sampleWeights (dimension q : Nat) (lobatto : Bool) : Array Rat :=
  let axis : Rat := if dimension == 2 then 1/2 else 1
  let transverse : Array Rat := if q == 3 then #[5/18, 4/9, 5/18] else #[1]
  let normal : Array Rat := if lobatto then #[1/6, 2/3, 1/6] else #[1/2, 1/2]
  let oneDirection := transverse.flatMap fun t => normal.map fun n => axis * t * n
  if dimension == 2 then oneDirection ++ oneDirection else oneDirection

def physicalSampleAudit {n q : Nat} (gamma : Float) (dimension : Nat) (lobatto : Bool)
    (u : Cells Float n) (samples : PhysicalSamples NativeState q) : Except FaceFailure Json := do
  let weights := sampleWeights dimension q lobatto
  let audited ← (Array.range n).mapM fun i => do
    let some mean := u.toArray[i]? | throw { reason := "missing-sample-mean" }
    let some columns := samples.columns[i]? | throw { reason := "missing-sample-column" }
    let rows := samples.rows[i]?.map (·.toArray) |>.getD #[]
    let groups := columns.toArray ++ rows
    let actual := recordedSampleValues groups
    unless actual.size == weights.size do throw { reason := "entropy-sample-count-mismatch" }
    let reference ← exactState mean
    let decoded ← actual.mapM exactState
    let residual := Vector.ofFn fun component : Fin 4 =>
      (Array.zip weights decoded).foldl (fun sum (weight, state) => sum + weight * state component)
        0 - reference component
    for p in [160, 320, 640, 1024] do
      let report ← recordedSampleEntropy p (p / 2) gamma mean weights groups
      match report.meanEntropy.result, report.averagedEntropy.result, report.deficit.result with
      | .ok average, .ok nodal, .ok deficit =>
        return Json.mkObj [("cell", toJson i), ("precision_bits", toJson p),
          ("sample_weights", toJson (weights.map toString)), ("mean_entropy", boundsJson average),
          ("sample_entropy", boundsJson nodal), ("jensen_deficit", boundsJson deficit),
          ("mean_residual", exactValues residual)]
      | _, _, _ => continue
    throw { reason := "interval-inconclusive-entropy-sample" }
  return .arr audited

def nativeMeanEntropyLedger (c : PhysicalConfig) (dt : Rat) (u v : Cells Float c.mesh.cells)
    (inside : Cells Float c.mesh.inside) (outside : Cells Float c.mesh.outside) :
    Except FaceFailure Json := do
  let before ← decodedCells u
  let after ← decodedCells v
  let internal ← decodedCells inside
  let boundary ← decodedCells outside
  for p in [160, 320, 640, 1024] do
    let report := evaluateMeanStageEntropy p (p / 2) c dt before after internal boundary
    let byPatch : Array (E1.Interval.Eval p) := Array.ofFn fun k : Fin c.patches.size =>
      (List.finRange c.mesh.outside).foldl (fun sum i =>
        if c.patchIndex[i] == k then sum + report.boundary[i] else sum) 0
    let observed : Except E1.Interval.Failure Json := do
      let old ← report.before.result
      let new ← report.after.result
      let patches ← byPatch.mapM (·.result)
      let flux ← report.interior.toArray.mapM (·.result)
      let d ← report.dissipation.result
      let r ← report.remainder.result
      let residual ← report.residual.result
      return Json.mkObj [
        ("level", toJson "decoded-binary64"), ("precision_bits", toJson p),
        ("before", boundsJson old), ("after", boundsJson new),
        ("mean_transfer_by_patch", .arr (patches.map boundsJson)),
        ("mean_transfer_by_interior_face", .arr (flux.map boundsJson)),
        ("signed_dissipation", boundsJson d), ("time_remainder", boundsJson r),
        ("observed_residual", boundsJson residual)]
    if let .ok result := observed then return result
  throw { reason := "interval-inconclusive-mean-entropy-ledger" }

/-- FE weights derived by executing the exact tableau on a vector of unit
contributions. The ledger uses the labels of its actual visits. -/
def tableauTransferWeights (tab : ShuOsherTableau Rat) : Array Rat :=
  (runTableau (M := Id) tab (T := Unit) (fun _ _ _ => ())
    (fun label _ _ counts => counts.modify label.val (· + 1))
    (fun _ a l b r => l.zipWith (fun x y => a*x + b*y) r)
    () () (Array.replicate tab.count 0) : Array Rat)

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.BoundedLineLift
import CFDLean.Exec.FV.AffineChart

/-! Compose the same bounded line lift in both directions of an affine chart. -/

namespace CFDLean.Exec.FV.BoundedReconstruction

private def crossAxis : ChartAxis → ChartAxis
  | .alongColumns => .alongRows
  | .alongRows => .alongColumns

private def lineCoordinates (cell : ChartCell) : ChartAxis → Nat × Nat
  | .alongColumns => (cell.row, cell.column)
  | .alongRows => (cell.column, cell.row)

/-- Equal chart lines share stencil geometry and retain their original cell indices. -/
structure TensorDirection where
  indices : Array (Array Nat)
  normal : NormalLine
  transverse : Option TransverseLine

private def prepareDirection (chart : AffineChart) (lookup : ChartCell → Option Nat)
    (axis : ChartAxis) (weno : Bool) :
    Except String TensorDirection := do
  let size := match axis with
    | .alongColumns => chart.rows.size - 1
    | .alongRows => chart.columns.size - 1
  let lines ← (Array.range size).mapM fun i =>
    (chart.lineUsing lookup axis i).elim (.error "missing-tensor-line") Except.ok
  let some first := lines[0]? | throw "missing-tensor-line"
  let widths := first.map Prod.snd
  unless lines.all (fun line => line.map Prod.snd == widths) do throw "inconsistent-tensor-widths"
  let normal ← NormalLine.prepare weno widths
  let transverse ← if weno then some <$> TransverseLine.prepare widths else pure none
  return ⟨lines.map (·.map Prod.fst), normal, transverse⟩

structure TensorLift where
  chart : AffineChart
  columns : TensorDirection
  rows : TensorDirection

def TensorLift.prepare (chart : AffineChart) (weno : Bool) : Except String TensorLift := do
  let coordinates (cell : ChartCell) := (cell.column, cell.row)
  let index := Std.HashMap.ofList (chart.cells.toList.zipIdx.map fun (cell, ordinal) => (coordinates cell, ordinal))
  unless index.size == chart.cells.size do throw "duplicate-tensor-cell"
  let lookup := fun cell => index[(coordinates cell)]?
  return ⟨chart, ← prepareDirection chart lookup .alongColumns weno,
    ← prepareDirection chart lookup .alongRows weno⟩

def TensorLift.direction (lift : TensorLift) : ChartAxis → TensorDirection
  | .alongColumns => lift.columns
  | .alongRows => lift.rows

private def gatherLines {S : Type} (direction : TensorDirection) (values : Array S) :
    Except String (Array (Array S)) :=
  direction.indices.mapM fun cells =>
    cells.mapM fun i => values[i]?.elim (.error "missing-tensor-cell") Except.ok

/-- Raw states are indexed by original cell order. Each directional group uses
the same normal lift and transverse sample points for both endpoints and its mean. -/
def TensorLift.samples {S : Type} {q : Nat} (lift : TensorLift) (axis : ChartAxis)
    (components : Components Float S) (fromRat : Rat → Float) (limit : Float → Float → Float)
    (epsilon : Float) (points : _root_.Vector Float q) (u : Array S) :
    Except String (Array (_root_.Vector (HighOrderNative.Samples S) q)) := do
  unless u.size == lift.chart.cells.size do throw "invalid-tensor-state-shape"
  let normal := lift.direction axis
  let normalLines ← gatherLines normal u
  let raw ← lift.chart.cells.mapM fun cell => do
    let (line, i) := lineCoordinates cell axis
    let some values := normalLines[line]? | throw "invalid-tensor-line"
    normal.normal.endpoints components Float.isFinite fromRat limit epsilon values i
  let across := lift.direction (crossAxis axis)
  match across.transverse with
  | none =>
    unless points.size == 1 && points.toArray.all (· == 0) do throw "muscl-tensor-face-rule"
    return raw.map fun (left, right) =>
      _root_.Vector.replicate q (HighOrderNative.lineSamples components false left right (fun () => left))
  | some transverse =>
    let leftLines ← gatherLines across (raw.map Prod.fst)
    let rightLines ← gatherLines across (raw.map Prod.snd)
    let meanLines ← gatherLines across u
    lift.chart.cells.mapM fun position => do
      let (line, cell) := lineCoordinates position (crossAxis axis)
      let liftField (lines : Array (Array S)) := do
        let some values := lines[line]? | throw "invalid-tensor-line"
        transverse.lift components Float.isFinite fromRat epsilon points values cell
      let left ← liftField leftLines
      let right ← liftField rightLines
      let means ← liftField meanLines
      return _root_.Vector.ofFn fun node => HighOrderNative.lineSamples components true
        (left.get node) (right.get node) (fun () => means.get node)

end CFDLean.Exec.FV.BoundedReconstruction

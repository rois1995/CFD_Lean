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

private def prepareDirection (chart : AffineChart) (axis : ChartAxis) (weno : Bool) :
    Except String TensorDirection := do
  let size := match axis with
    | .alongColumns => chart.rows.size - 1
    | .alongRows => chart.columns.size - 1
  let lines ← (Array.range size).mapM fun i =>
    (chart.line axis i).elim (.error "missing-tensor-line") Except.ok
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

def TensorLift.prepare (chart : AffineChart) (weno : Bool) : Except String TensorLift :=
  return ⟨chart, ← prepareDirection chart .alongColumns weno, ← prepareDirection chart .alongRows weno⟩

def TensorLift.direction (lift : TensorLift) : ChartAxis → TensorDirection
  | .alongColumns => lift.columns
  | .alongRows => lift.rows

private def onLine {S : Type} (direction : TensorDirection) (values : Array S) (line : Nat) :
    Except String (Array S) := do
  let some cells := direction.indices[line]? | throw "invalid-tensor-line"
  cells.mapM fun i => values[i]?.elim (.error "missing-tensor-cell") Except.ok

/-- Raw states are indexed by original cell order. Each directional group uses
the same normal lift and transverse sample points for both endpoints and its mean. -/
def TensorLift.samples {S : Type} {q : Nat} (lift : TensorLift) (axis : ChartAxis)
    (components : Components Float S) (fromRat : Rat → Float) (limit : Float → Float → Float)
    (epsilon : Float) (points : _root_.Vector Float q) (u : Array S) :
    Except String (Array (_root_.Vector (HighOrderNative.Samples S) q)) := do
  unless u.size == lift.chart.cells.size do throw "invalid-tensor-state-shape"
  let normal := lift.direction axis
  let raw ← lift.chart.cells.mapM fun cell => do
    let (line, i) := lineCoordinates cell axis
    normal.normal.endpoints components Float.isFinite fromRat limit epsilon (← onLine normal u line) i
  let across := lift.direction (crossAxis axis)
  let leftField := raw.map Prod.fst
  let rightField := raw.map Prod.snd
  (Array.range u.size).mapM fun i => do
    let some position := lift.chart.cells[i]? | throw "missing-tensor-position"
    let some (left, right) := raw[i]? | throw "missing-tensor-endpoints"
    match across.transverse with
    | none =>
      unless points.size == 1 && points.toArray.all (· == 0) do throw "muscl-tensor-face-rule"
      return _root_.Vector.replicate q (HighOrderNative.lineSamples components false left right
        (fun () => left))
    | some transverse =>
      let (line, cell) := lineCoordinates position (crossAxis axis)
      let liftField (field : Array S) := do
        transverse.lift components Float.isFinite fromRat epsilon points (← onLine across field line) cell
      let left ← liftField leftField
      let right ← liftField rightField
      let means ← liftField u
      return _root_.Vector.ofFn fun node => HighOrderNative.lineSamples components true
        (left.get node) (right.get node) (fun () => means.get node)

end CFDLean.Exec.FV.BoundedReconstruction

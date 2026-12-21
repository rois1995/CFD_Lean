import CFDLean.Exec.FV.BoundedTensorLift
import CFDLean.Exec.PeriodicMUSCL

/-! Geometric MUSCL on checked physical cell-center displacements. -/

namespace CFDLean.Exec.FV.BoundedReconstruction

open Mesh2D (Area)
open Mesh2D.PeriodicMUSCL (candidate dotPair maxFour minFour minScalar scalePair solve)

structure GeometricLineSample (α : Type) where
  before : α
  center : α
  after : α
  halfWidth : α
  forwardDistance : α

def GeometricLineSample.read {α : Type} {order : Nat} [Scalar α] [OfNat α 1] [LT α] [DecidableLT α]
    (line : LineStencil order 1) (valid : α → Bool) (fromRat : Rat → α)
    (values : Array α) (cell : Nat) : Except String (GeometricLineSample α) := do
  unless cell < line.widths.size do throw "invalid-geometric-cell"
  let read (i : Int) := do
    let sample ← (line.read fromRat values i).mapError fun j => s!"missing-geometric-sample-{j}"
    unless valid sample.1 && 0 < sample.1 && valid sample.2 do throw "invalid-geometric-sample"
    return sample
  let i := Int.ofNat cell
  let (_, before) ← read (i-1)
  let (width, center) ← read i
  let (afterWidth, after) ← read (i+1)
  let forward := (width + afterWidth) / Scalar.two
  unless valid forward && 0 < forward do throw "invalid-geometric-distance"
  return ⟨before, center, after, width / Scalar.two, forward⟩

def GeometricLineSample.endpoints {α : Type} [Scalar α] [OfNat α 1] [LT α] [DecidableLT α]
    (s : GeometricLineSample α) : α × α :=
  let displacement := ((s.after - s.center) / s.forwardDistance) * s.halfWidth
  let lo := minScalar s.center (minScalar s.before s.after)
  let hi := Scalar.max s.center (Scalar.max s.before s.after)
  let factor := minScalar (candidate 1 lo s.center hi (-displacement)) (candidate 1 lo s.center hi displacement)
  (s.center - factor * displacement, s.center + factor * displacement)

/-- Evaluate the existing two-vector solve and Barth–Jespersen ratio at actual
physical offsets. Both axial groups use the same gradient and factor. -/
def geometricTensorCandidates {α : Type} [Scalar α] [OfNat α 1] [LT α] [DecidableLT α]
    (shear : α) (s t : GeometricLineSample α) : _root_.Vector α 4 :=
  let along : Area α := (s.forwardDistance, 0)
  let across : Area α := (shear * t.forwardDistance, t.forwardDistance)
  let gradient := solve along across (s.after - s.center) (t.after - s.center)
  let adjacent : Fin 4 → α := (#v[s.before, s.after, t.before, t.after]).get
  let lo := minScalar s.center (minFour adjacent)
  let hi := Scalar.max s.center (maxFour adjacent)
  let offsets : _root_.Vector (Area α) 4 := #v[
    (-s.halfWidth, 0), (s.halfWidth, 0),
    (-(shear * t.halfWidth), -t.halfWidth), (shear * t.halfWidth, t.halfWidth)]
  let factor := minFour fun i => candidate 1 lo s.center hi (dotPair gradient offsets[i])
  let limited := scalePair factor gradient
  offsets.map fun offset => s.center + dotPair limited offset

private def geometricLine (direction : TensorDirection) (line cell : Nat) (fromRat : Rat → Float)
    (values : Array Float) : Except String (GeometricLineSample Float) := do
  let .muscl lineView := direction.normal | throw "geometric-muscl-requires-muscl-stencil"
  let some sources := direction.indices[line]? | throw "missing-geometric-line"
  let states ← sources.mapM fun i => values[i]?.elim (.error "missing-geometric-cell") Except.ok
  GeometricLineSample.read lineView.stencil Float.isFinite fromRat states cell

def TensorLift.geometricSamples {S : Type} (lift : TensorLift) (coordinates : Components Float S)
    (fromRat : Rat → Float) (u : Array S) :
    Except String (Array (_root_.Vector S 4)) := do
  unless u.size == lift.chart.cells.size do throw "invalid-tensor-state-shape"
  let shear := fromRat lift.chart.shear
  unless shear.isFinite do throw "nonfinite-geometric-shear"
  let fields := _root_.Vector.ofFn fun k : Fin coordinates.count => u.map (fun x => coordinates.unpack x k)
  lift.chart.cells.mapM fun cell => do
    let points ← fields.mapM fun values => do
      let x ← geometricLine lift.columns cell.row cell.column fromRat values
      let y ← geometricLine lift.rows cell.column cell.row fromRat values
      let determinant := x.forwardDistance*y.forwardDistance
      unless determinant.isFinite && 0 < determinant do throw "invalid-geometric-determinant"
      let raw := geometricTensorCandidates shear x y
      unless raw.toArray.all Float.isFinite do throw "nonfinite-geometric-trace"
      return raw
    return _root_.Vector.ofFn fun j => coordinates.materialize (coordinates.pack (fun k => (points.get k).get j))

end CFDLean.Exec.FV.BoundedReconstruction

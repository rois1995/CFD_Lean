import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalLift
import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial

/-! EPO coordinate ranges use the neighboring averages of the selected line stencils. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary BoundedReconstruction
open Mesh2D (Values)

abbrev EpoRange (n : Nat) := Cells Float n → Fin n → Except FaceFailure CoordinateRange

private def field (values : Array (CartesianEuler.State Float)) (k : Fin 4) :=
  values.map (fun v => v[k])

private def lineData {order reach : Nat} (gamma : ℚ) (line : LineStencil order reach)
    (values : Array (CartesianEuler.State Float)) (cell : Nat) :
    Except FaceFailure (CoordinateStencil × Array (CartesianEuler.State ℚ)) := do
  let i := Int.ofNat cell
  let some width := (line.widthAt i).toOption | throw { reason := "missing-epo-stencil-width" }
  let fields := _root_.Vector.ofFn fun k : Fin 4 => field values k
  let read (j : Int) : Except FaceFailure (Option (ℚ × CartesianEuler.State ℚ)) := do
    let some w := (line.widthAt j).toOption | throw { reason := "missing-epo-stencil-width" }
    let components ← _root_.Vector.ofFnM fun k : Fin 4 =>
      (line.read physicalFloat fields[k] j).mapError fun _ => { reason := "missing-epo-stencil-state" }
    let decoded ← CartesianEuler.pack <$> exactState (components.map Prod.snd)
    if admissibleQ gamma decoded.get then return some ((width + w) / 2, decoded)
    return none
  let left ← read (i-1)
  let right ← read (i+1)
  let extra ← if reach == 2 then do
    let distant ← #[i-2, i+2].mapM read
    pure (distant.filterMap (·.map Prod.snd))
    else pure #[]
  return (⟨left, right, width⟩, extra)

private def normalStencilData (line : NormalLine) (gamma : ℚ)
    (values : Array (CartesianEuler.State Float)) (cell : Nat) :
    Except FaceFailure (CoordinateStencil × Array (CartesianEuler.State ℚ)) :=
  match line with
  | .muscl line => lineData gamma line.stencil values cell
  | .weno stencil => lineData gamma stencil values cell

def boundedLineRange {n : Nat} (gamma : ℚ) (line : NormalLine) : EpoRange n :=
  fun values cell => do
    let mean ← CartesianEuler.pack <$> exactState values[cell]
    let (nearby, additional) ← normalStencilData line gamma values.toArray cell.val
    CoordinateRange.fromStencils gamma mean #[nearby] additional

private def tensorLine (direction : TensorDirection) (gamma : ℚ)
    (u : Array (CartesianEuler.State Float)) (line cell : Nat) :
    Except FaceFailure (CoordinateStencil × Array (CartesianEuler.State ℚ)) := do
  let some indices := direction.indices[line]? | throw { reason := "missing-epo-tensor-line" }
  let values ← indices.mapM fun i => u[i]?.elim (.error { reason := "missing-epo-tensor-cell" }) Except.ok
  normalStencilData direction.normal gamma values cell

def boundedTensorRange {n : Nat} (gamma : ℚ) (lift : TensorLift) : EpoRange n :=
  fun values cell => do
    let mean ← CartesianEuler.pack <$> exactState values[cell]
    let some position := lift.chart.cells[cell.val]? | throw { reason := "missing-epo-tensor-position" }
    let (columns, farColumns) ← tensorLine lift.columns gamma values.toArray position.row position.column
    let (rows, farRows) ← tensorLine lift.rows gamma values.toArray position.column position.row
    CoordinateRange.fromStencils gamma mean #[columns, rows] (farColumns ++ farRows)

private structure PeriodicStencil (n : Nat) where
  shift : Equiv.Perm (Fin n)
  width : Fin n → ℚ

private def periodicRange {n : Nat} (gamma : ℚ) (directions : Array (PeriodicStencil n))
    (wide : Bool) : EpoRange n :=
  fun values cell => do
    let read (i : Fin n) : Except FaceFailure (CartesianEuler.State ℚ) :=
      CartesianEuler.pack <$> exactState values[i]
    let center ← read cell
    let lines ← directions.mapM fun direction => do
      let left := direction.shift.symm cell
      let right := direction.shift cell
      let width := direction.width cell
      let sample (neighbor : Fin n) := do
        let value ← read neighbor
        return some ((width + direction.width neighbor) / 2, value)
      return (⟨← sample left, ← sample right, width⟩ : CoordinateStencil)
    let extra ← if wide then directions.flatMapM (fun d =>
      #[d.shift.symm (d.shift.symm cell), d.shift (d.shift cell)].mapM read)
      else pure #[]
    CoordinateRange.fromStencils gamma center lines extra

def periodicLineRange {n : Nat} (gamma : ℚ) (widths : Values ℚ n) (wide : Bool) : EpoRange n :=
  periodicRange gamma #[⟨finRotate n, widths.get⟩] wide

def periodicTensorRange (gamma : ℚ) (n : Nat) (wide : Bool) : EpoRange (n * n) :=
  let index := CFDLean.PeriodicMesh2D.cellIndex n
  let directions := (List.finRange 2).toArray.map fun d =>
    (⟨index.symm.trans ((CFDLean.PeriodicMesh2D.neighbor (N := n) d).trans index),
      fun _ => 1 / (n : ℚ)⟩ : PeriodicStencil (n * n))
  periodicRange gamma directions wide

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.Contracts.EulerBoundary.Geometry

/-! Exact logical line coordinates for admitted rectangular and sheared quad cells. -/

namespace CFDLean.Exec.FV

open Mesh2D (Area)

/-- Position of the lower left corner on the logical tensor grid. -/
structure ChartCell where
  column : Nat
  row : Nat
  deriving BEq, DecidableEq

structure AffineChart where
  shear : Rat
  columns : Array Rat
  rows : Array Rat
  cells : Array ChartCell

def AffineChart.project (chart : AffineChart) (x : Area Rat) : Area Rat :=
  (x.1 - chart.shear*x.2, x.2)

def AffineChart.physical (chart : AffineChart) (x : Area Rat) : Area Rat :=
  (x.1 + chart.shear*x.2, x.2)

theorem AffineChart.physical_project (chart : AffineChart) (x : Area Rat) :
    chart.physical (chart.project x) = x := by
  simp [physical, project]

/-- Check the matched vertices and positive lengths before allowing a line stencil. -/
def AffineChart.checkCell (chart : AffineChart) (cell : ChartCell) (corners : _root_.Vector (Area Rat) 4) :
    Bool :=
  match chart.columns[cell.column]?, chart.columns[cell.column+1]?,
      chart.rows[cell.row]?, chart.rows[cell.row+1]? with
  | some l, some r, some b, some t =>
      l < r && b < t && chart.project corners[0] == (l,b) &&
        chart.project corners[1] == (r,b) && chart.project corners[2] == (r,t) &&
        chart.project corners[3] == (l,t)
  | _, _, _, _ => false

theorem AffineChart.checkCell_vertices (chart : AffineChart) (cell : ChartCell)
    (corners : _root_.Vector (Area Rat) 4) {l r b t : Rat}
    (left : chart.columns[cell.column]? = some l)
    (right : chart.columns[cell.column+1]? = some r)
    (bottom : chart.rows[cell.row]? = some b)
    (top : chart.rows[cell.row+1]? = some t)
    (h : chart.checkCell cell corners = true) :
    l < r ∧ b < t ∧ chart.project corners[0] = (l,b) ∧ chart.project corners[1] = (r,b) ∧
      chart.project corners[2] = (r,t) ∧ chart.project corners[3] = (l,t) := by
  simpa [checkCell, left, right, bottom, top, and_assoc] using h

def AffineChart.check (chart : AffineChart) (corners : Array (_root_.Vector (Area Rat) 4)) : Bool :=
  chart.columns.size ≥ 2 && chart.rows.size ≥ 2 && chart.cells.size == corners.size &&
    corners.size == (chart.columns.size - 1) * (chart.rows.size - 1) &&
    decide chart.cells.toList.Nodup &&
    (chart.cells.zip corners).all (fun (cell, vertices) => chart.checkCell cell vertices)

private def orderedCoordinates (values : Array Rat) : Array Rat :=
  (values.toList.mergeSort (· ≤ ·)).eraseDups.toArray

/-- Infer a chart without reordering cells. Reject a gap, duplicate or unmatched quad
before creating a tensor stencil. This does not replace mesh incidence checks. -/
def inferAffineChart (corners : Array (_root_.Vector (Area Rat) 4)) :
    Option {chart : AffineChart // chart.check corners = true} := do
  let first ← corners[0]?
  let bottom := first[0]
  let top := first[3]
  if top.2 ≤ bottom.2 then none else
    let shear := (top.1-bottom.1)/(top.2-bottom.2)
    let logical := corners.map (·.map (fun x => (x.1-shear*x.2, x.2)))
    let vertices := logical.flatMap (·.toArray)
    let columns := orderedCoordinates (vertices.map Prod.fst)
    let rows := orderedCoordinates (vertices.map Prod.snd)
    let cells ← logical.mapM fun q => do
      let x ← columns.findIdx? (· == q[0].1)
      let y ← rows.findIdx? (· == q[0].2)
      return ⟨x, y⟩
    let chart : AffineChart := ⟨shear, columns, rows, cells⟩
    if witness : chart.check corners = true then some ⟨chart,witness⟩ else none


inductive ChartAxis where
  | alongColumns
  | alongRows

/-- Get original cell indices and oriented logical widths for one tensor line. -/
def AffineChart.line (chart : AffineChart) (axis : ChartAxis) (lineIndex : Nat) :
    Option (Array (Nat × Rat)) := do
  let edges := match axis with
    | .alongColumns => chart.columns
    | .alongRows => chart.rows
  ((List.range (edges.size - 1)).toArray).mapM fun j => do
    let cell := match axis with
      | .alongColumns => { column := j, row := lineIndex : ChartCell }
      | .alongRows => { column := lineIndex, row := j : ChartCell }
    let source ← chart.cells.findIdx? (· == cell)
    let lo ← edges[j]?
    let hi ← edges[j+1]?
    if lo < hi then some (source, hi-lo) else none

end CFDLean.Exec.FV

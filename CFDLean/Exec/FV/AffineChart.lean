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
  deriving BEq, DecidableEq

/-- Get original cell indices and oriented logical widths for one tensor line. -/
def AffineChart.lineUsing (chart : AffineChart) (lookup : ChartCell → Option Nat)
    (axis : ChartAxis) (lineIndex : Nat) : Option (Array (Nat × Rat)) := do
  let edges := match axis with
    | .alongColumns => chart.columns
    | .alongRows => chart.rows
  ((List.range (edges.size - 1)).toArray).mapM fun j => do
    let cell := match axis with
      | .alongColumns => { column := j, row := lineIndex : ChartCell }
      | .alongRows => { column := lineIndex, row := j : ChartCell }
    let source ← lookup cell
    let selected ← chart.cells[source]?
    unless selected == cell do none
    let lo ← edges[j]?
    let hi ← edges[j+1]?
    if lo < hi then some (source, hi-lo) else none

def AffineChart.line (chart : AffineChart) (axis : ChartAxis) (lineIndex : Nat) :
    Option (Array (Nat × Rat)) :=
  chart.lineUsing (fun cell => chart.cells.findIdx? (· == cell)) axis lineIndex

/-- The outward area covector determines which endpoint of a logical line is used. -/
def AffineChart.side (chart : AffineChart) (area : Area Rat) : Option (ChartAxis × Bool) :=
  if area.1 == 0 then
    if area.2 == 0 then none else some (.alongRows, decide (0 < area.2))
  else if area.2 == -chart.shear * area.1 then
    some (.alongColumns, decide (0 < area.1))
  else none

/-- Check the tensor location of a neighbor rather than assuming input face order. -/
def AffineChart.interiorSide (chart : AffineChart) (owner neighbor : Nat) (area : Area Rat) :
    Option (ChartAxis × Bool) := do
  let (axis, upper) ← chart.side area
  let l ← chart.cells[owner]?
  let r ← chart.cells[neighbor]?
  let neighbors := match axis, upper with
    | .alongColumns, true => l.row == r.row && l.column + 1 == r.column
    | .alongColumns, false => l.row == r.row && r.column + 1 == l.column
    | .alongRows, true => l.column == r.column && l.row + 1 == r.row
    | .alongRows, false => l.column == r.column && r.row + 1 == l.row
  if neighbors then some (axis, upper) else none

/-- Only geometric edge cells admit owner-only occurrences on this chart. -/
def AffineChart.boundarySide (chart : AffineChart) (owner : Nat) (area : Area Rat) :
    Option (ChartAxis × Bool) := do
  let (axis, upper) ← chart.side area
  let cell ← chart.cells[owner]?
  let boundary := match axis, upper with
    | .alongColumns, true => cell.column + 2 == chart.columns.size
    | .alongColumns, false => cell.column == 0
    | .alongRows, true => cell.row + 2 == chart.rows.size
    | .alongRows, false => cell.row == 0
  if boundary then some (axis, upper) else none

/-- Physical location at a normalized abscissa on the owner's face.
The transverse abscissa increases along the matching chart direction. -/
def AffineChart.facePoint {α : Type} [Scalar α] (chart : AffineChart)
    (fromRat : Rat → α) (owner : Nat) (axis : ChartAxis) (upper : Bool) (x : α) :
    Option (Area α) := do
  let cell ← chart.cells[owner]?
  let between (lo hi : Rat) := fromRat ((lo+hi)/2) + x * fromRat (hi-lo)
  let endpoint := if upper then 1 else 0
  let logical : Option (Area α) := match axis with
    | .alongColumns => do
      let x ← chart.columns[cell.column + endpoint]?
      let b ← chart.rows[cell.row]?
      let t ← chart.rows[cell.row+1]?
      return (fromRat x, between b t)
    | .alongRows => do
      let y ← chart.rows[cell.row + endpoint]?
      let l ← chart.columns[cell.column]?
      let r ← chart.columns[cell.column+1]?
      return (between l r, fromRat y)
  let (s, y) ← logical
  return (s + fromRat chart.shear * y, y)

/-- The selected owner and neighbor use the same physical quadrature
location for every abscissa, even when their cell widths differ. -/
theorem AffineChart.interiorSide_commonPoint {α : Type} [Scalar α]
    (chart : AffineChart) (fromRat : Rat → α) (owner neighbor : Nat) (area : Area Rat)
    (axis : ChartAxis) (upper : Bool) (x : α)
    (checked : chart.interiorSide owner neighbor area = some (axis, upper)) :
    chart.facePoint fromRat owner axis upper x =
      chart.facePoint fromRat neighbor axis (!upper) x := by
  cases hside : chart.side area with
  | none => simp [interiorSide, hside] at checked
  | some side =>
    obtain ⟨direction, orientation⟩ := side
    cases howner : chart.cells[owner]? with
    | none => simp [interiorSide, hside, howner] at checked
    | some l =>
      cases hneighbor : chart.cells[neighbor]? with
      | none => simp [interiorSide, hside, howner, hneighbor] at checked
      | some r =>
        cases direction <;> cases orientation <;>
          simp [interiorSide, hside, howner, hneighbor] at checked <;>
          rcases checked with ⟨⟨sameLine, adjacent⟩, rfl, rfl⟩ <;>
          simp [facePoint, howner, hneighbor, sameLine, adjacent]

end CFDLean.Exec.FV

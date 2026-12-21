import CFDLean.Exec.FV.BoundedGeometricMUSCL
import CFDLean.Exec.FV.Contracts.EulerBoundary.PhysicalCase
import CaseFile.Sample

import CFDLean.Exec.FV.Contracts.EulerBoundary.StageExecution
/-! Reconstruction and quadrature occurrences for the physical Euler execution path. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Mesh2D (Area Values)
open EulerBoundary BoundedReconstruction

structure Side (cells : Nat) where
  cell : Fin cells
  axis : ChartAxis
  upper : Bool
  polygonEdge : Option Nat := none

def Side.opposite {n : Nat} (side : Side n) (cell : Fin n) : Side n :=
  ⟨cell, side.axis, !side.upper, none⟩

/-- Executed face nodes carry the full oriented area and explicit multiplier.
The owner is present for every face. The indexed interior face has a separate neighbor. -/
structure FaceNodes (cells q : Nat) where
  owner : Side cells
  area : Area Float
  locations : Values (Area Float) q
  weights : Values Float q

structure PhysicalSites (mesh : PhysicalMesh) (q : Nat) where
  interior : Values (FaceNodes mesh.cells q × Side mesh.cells) mesh.inside
  boundary : Values (FaceNodes mesh.cells q) mesh.outside

def midpointRule : Values (Float × Float) 1 := #v[(0, 1)]

def gaussRule : Values (Float × Float) 3 :=
  Vector.ofFn fun i : Fin 3 =>
    let p := (CaseFile.gaussRule 3)[i.val]!
    (p.1 / 2, p.2 / 2)

private def framePoint (frame : QuadFrame) (q : Area Float) : Area Float :=
  ((physicalFloat frame.origin.1 + physicalFloat frame.column.1*q.1) +
      physicalFloat frame.row.1*q.2,
    (physicalFloat frame.origin.2 + physicalFloat frame.column.2*q.1) +
      physicalFloat frame.row.2*q.2)

private def chartFace {n q : Nat} (chart : AffineChart) (rule : Values (Float × Float) q)
    (cell : Fin n) (axis : ChartAxis) (upper : Bool) (area : Area Float) (frame : Option QuadFrame) :
    Except String (FaceNodes n q) := do
  let locations ← rule.mapM fun node => do
    let some point := chart.facePoint physicalFloat cell.val axis upper node.1 | throw "missing-face-node"
    return frame.elim point (framePoint · point)
  unless locations.toArray.all (fun (x, y) => x.isFinite && y.isFinite) do throw "nonfinite-face-node"
  return ⟨⟨cell, axis, upper, none⟩, area, locations, rule.map Prod.snd⟩

def PhysicalSites.tensor {q : Nat} (mesh : PhysicalMesh) (chart : AffineChart)
    (rule : Values (Float × Float) q) : Except String (PhysicalSites mesh q) := do
  let layout := mesh.tensorGeometry.elim mesh.exact (·.mesh)
  let frame := mesh.tensorGeometry.bind (·.frame)
  let interior ← Vector.ofFnM fun f : Fin mesh.inside => do
    let edge := layout.interior[f]
    let some (axis, upper) := chart.interiorSide edge.owner.val edge.neighbor.val edge.area
      | throw "invalid-chart-interior"
    let nodes ← chartFace chart rule edge.owner axis upper mesh.native.interior[f].area frame
    return (nodes, nodes.owner.opposite edge.neighbor)
  let boundary ← Vector.ofFnM fun f : Fin mesh.outside => do
    let (owner, area) := layout.boundary[f]
    let some (axis, upper) := chart.boundarySide owner.val area | throw "invalid-chart-boundary"
    chartFace chart rule owner axis upper mesh.native.boundary[f].2 frame
  return ⟨interior, boundary⟩

def PhysicalSites.line (mesh : PhysicalMesh) : Except String (PhysicalSites mesh 1) := do
  let interior ← Vector.ofFnM fun f : Fin mesh.inside => do
    let edge := mesh.exact.interior[f]
    unless edge.area == (1, 0) && edge.owner.val == f.val && edge.neighbor.val == f.val+1 do
      throw "invalid-line-interior"
    let some x := mesh.lineFaces[f.val+1]? | throw "missing-line-face"
    let nodes : FaceNodes mesh.cells 1 :=
      ⟨⟨edge.owner, .alongColumns, true, none⟩, mesh.native.interior[f].area, #v[(x, 0)], #v[1]⟩
    return (nodes, nodes.owner.opposite edge.neighbor)
  let boundary ← Vector.ofFnM fun f : Fin mesh.outside => do
    let (owner, area) := mesh.exact.boundary[f]
    let upper := area == (1, 0)
    unless (upper && owner.val+1 == mesh.cells) || (area == (-1, 0) && owner.val == 0) do
      throw "invalid-line-boundary"
    return ⟨⟨owner, .alongColumns, upper, none⟩, mesh.native.boundary[f].2, #v[mesh.sampling[f]], #v[1]⟩
  return ⟨interior, boundary⟩

private def indexedPointSites (mesh : PhysicalMesh)
    (sides : Fin mesh.inside → Side mesh.cells × Side mesh.cells)
    (point : Fin mesh.inside → Point) (outer : Fin mesh.outside → Side mesh.cells) :
    PhysicalSites mesh 1 :=
  let interior := Vector.ofFn fun f : Fin mesh.inside =>
    let (owner, neighbor) := sides f
    let mid := point f
    let nodes : FaceNodes mesh.cells 1 :=
      ⟨owner, mesh.native.interior[f].area, #v[(physicalFloat mid.1, physicalFloat mid.2)], #v[1]⟩
    (nodes, neighbor)
  let boundary := Vector.ofFn fun f : Fin mesh.outside =>
    ⟨outer f, mesh.native.boundary[f].2, #v[mesh.sampling[f]], #v[1]⟩
  ⟨interior, boundary⟩

/-- Both checked indexed geometries use the same point integration. Only
the tensor route consults a chart side when choosing unequal samples. -/
def PhysicalSites.indexedMidpoint (mesh : PhysicalMesh) : Except String (PhysicalSites mesh 1) := do
  if let some polygons := mesh.polygonGeometry then
    let geometry := polygons.checked
    let asSide (cell : Fin mesh.cells) (edge : Nat) : Side mesh.cells :=
      ⟨cell, .alongColumns, false, some edge⟩
    return indexedPointSites mesh
      (fun f =>
        let record := mesh.exact.interior[f]
        (asSide record.owner (geometry.interior f).1.val, asSide record.neighbor (geometry.interior f).2.val))
      (fun f =>
        let owner := mesh.exact.interior[f].owner
        (polygonEdge polygons.vertices[owner] (geometry.interior f).1).midpoint)
      (fun f => asSide mesh.exact.boundary[f].1 (geometry.exterior f).val)
  if let some tensor := mesh.tensorGeometry then
    let geometry := tensor.quad.checked
    let side (cell : Fin mesh.cells) (index : Fin 4) : Side mesh.cells :=
      if index.val % 2 == 0 then ⟨cell, .alongRows, index.val == 2, none⟩
      else ⟨cell, .alongColumns, index.val == 1, none⟩
    return indexedPointSites mesh
      (fun f =>
        let edge := mesh.exact.interior[f]
        (side edge.owner (geometry.ownerSide f), side edge.neighbor (geometry.neighborSide f)))
      (fun f =>
        let owner := mesh.exact.interior[f].owner
        tensor.physicalPoint (edgeOf tensor.quad.vertices[owner].get (geometry.ownerSide f)).midpoint)
      (fun f => side mesh.exact.boundary[f].1 (geometry.outsideSide f))
  let some quad := mesh.quadGeometry | throw "missing-physical-vertices"
  let geometry := quad.checked
  let asSide (cell : Fin mesh.cells) (edge : Fin 4) : Side mesh.cells :=
    if edge.val % 2 == 0 then ⟨cell, .alongRows, edge.val == 2, none⟩
    else ⟨cell, .alongColumns, edge.val == 1, none⟩
  return indexedPointSites mesh
    (fun f =>
      let record := mesh.exact.interior[f]
      (asSide record.owner (geometry.ownerSide f), asSide record.neighbor (geometry.neighborSide f)))
    (fun f =>
      let owner := mesh.exact.interior[f].owner
      (edgeOf quad.vertices[owner].get (geometry.ownerSide f)).midpoint)
    (fun f => asSide mesh.exact.boundary[f].1 (geometry.outsideSide f))

structure PhysicalSamples (S : Type) (q : Nat) where
  columns : Array (Values (HighOrderNative.Samples S) q)
  rows : Array (Values (HighOrderNative.Samples S) q)

def PhysicalSamples.trace {S : Type} {q n : Nat} (samples : PhysicalSamples S q)
    (side : Side n) : Except String (Values S q) := do
  let groups := match side.axis with
    | .alongColumns => samples.columns
    | .alongRows => samples.rows
  let some group := groups[side.cell.val]? | throw "missing-owner-samples"
  return group.map fun s => if side.upper then s.right else s.left

/-- The selected trace is the requested endpoint of the stored quadrature group. -/
theorem selected_trace_refines {S : Type} {q n : Nat} (samples : PhysicalSamples S q)
    (side : Side n) (group : Values (HighOrderNative.Samples S) q)
    (bound : (match side.axis with
      | .alongColumns => samples.columns[side.cell.val]?
      | .alongRows => samples.rows[side.cell.val]?) = some group)
    (actual : Values S q) (success : samples.trace side = .ok actual) (j : Fin q) :
    actual[j] = if side.upper then group[j].right else group[j].left := by
  cases h : side.axis <;> simp [PhysicalSamples.trace, h] at bound success
  all_goals
    rw [bound] at success
    simp only [pure, Except.pure, Except.ok.injEq] at success
    rw [← success]
    simp only [Fin.getElem_fin, _root_.Vector.getElem_map]

/-- Use the same group guard as periodic preparation, including interior nodes. -/
def PhysicalSamples.check {S : Type} [Inhabited S] {q : Nat}
    (samples : PhysicalSamples S q) (dimension cellCount : Nat) (accept : S → Bool) :
    Except String Unit := do
  unless samples.columns.size == cellCount &&
      samples.rows.size == (if dimension == 2 then cellCount else 0) do
    throw "invalid-physical-sample-shape"
  for (groups, axis) in #[(samples.columns, "columns"), (samples.rows, "rows")] do
    for cell in [:groups.size] do
      let some group := groups[cell]? | throw "missing-physical-sample-group"
      HighOrderNative.checkedSamples accept cell group.toArray s!"inadmissible-{axis}-sample"

/-- At first order each sample in an admitted dimension is its cell mean. -/
def liftFirstSamples {n : Nat} (dimension : Nat) (u : Cells Float n) :
    PhysicalSamples (CartesianEuler.State Float) 1 :=
  let groups := u.toArray.map fun mean => #v[⟨mean, none, mean⟩]
  ⟨groups, if dimension == 2 then groups else #[]⟩

theorem first_order_face_trace_eq_mean {n : Nat} (u : Cells Float n) (side : Side n) :
    (liftFirstSamples 2 u).trace side = .ok #v[u[side.cell]] := by
  cases h : side.axis <;>
    (simp [PhysicalSamples.trace, liftFirstSamples, h, side.cell.isLt]; rfl)

def liftTensorSamples (lift : TensorLift) {q n : Nat}
    (rule : Values (Float × Float) q) (limit : Float → Float → Float) (epsilon : Float)
    (u : Cells Float n) : Except String (PhysicalSamples (CartesianEuler.State Float) q) :=
  let evaluate axis := lift.samples axis (CartesianEuler.components Float) physicalFloat limit epsilon
    (rule.map Prod.fst) u.toArray
  return ⟨← evaluate .alongColumns, ← evaluate .alongRows⟩

def liftLineSamples (line : NormalLine) (limit : Float → Float → Float)
    (epsilon : Float) {n : Nat} (u : Cells Float n) :
    Except String (PhysicalSamples (CartesianEuler.State Float) 1) := do
  let components := CartesianEuler.components Float
  let weno := match line with
    | .weno _ => true
    | .muscl _ => false
  let columns ← (Array.range n).mapM fun i => do
    let (left, right) ← line.endpoints components Float.isFinite physicalFloat limit epsilon u.toArray i
    let some center := u.toArray[i]? | throw "missing-line-mean"
    return #v[HighOrderNative.lineSamples components weno left right (fun () => center)]
  return ⟨columns, #[]⟩

def liftGeometricLineSamples (line : MUSCLLine) {n : Nat} (u : Cells Float n) :
    Except String (PhysicalSamples (CartesianEuler.State Float) 1) := do
  let coordinates := CartesianEuler.components Float
  let fields := Vector.ofFn fun k : Fin coordinates.count => u.toArray.map (fun x => coordinates.unpack x k)
  let groups ← (Array.range n).mapM fun cell => do
    let traces ← fields.mapM fun values => do
      let sample ← GeometricLineSample.read line.stencil Float.isFinite physicalFloat values cell
      let (left, right) := sample.endpoints
      unless left.isFinite && right.isFinite do throw "nonfinite-geometric-trace"
      return (left, right)
    return #v[⟨coordinates.pack (fun k => (traces.get k).1), none,
      coordinates.pack (fun k => (traces.get k).2)⟩]
  return ⟨groups, #[]⟩

def liftGeometricTensorSamples (lift : TensorLift) {n : Nat} (u : Cells Float n) :
    Except String (PhysicalSamples (CartesianEuler.State Float) 1) := do
  let points ← lift.geometricSamples (CartesianEuler.components Float) physicalFloat u.toArray
  return ⟨points.map (fun p => #v[⟨p[0], none, p[1]⟩]), points.map (fun p => #v[⟨p[2], none, p[3]⟩])⟩

end CFDLean.Exec.FV.Contracts.EulerHO

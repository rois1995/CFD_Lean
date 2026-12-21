import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalLift
import CFDLean.Exec.FV.Periodic2DCompatibility
import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.PeriodicMeshSeam

/-! The periodic providers expose the same oriented sample groups as physical charts. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Mesh2D (Area Values)
open EulerBoundary
open scoped E1

/-- The periodic line does not create an exterior incidence at its seam. -/
def periodicLineRecords {α : Type} [Zero α] [OfNat α 1] {n : Nat}
    (size : 2 ≤ n) (widths : Values α n) : Mesh2D.Mesh α n n 0 where
  volume := widths
  interior := Vector.ofFn fun owner =>
    ⟨owner, nextIdx owner, by
      intro same
      have value := congrArg Fin.val same
      change owner.val = (owner.val + 1) % n at value
      have bound := owner.isLt
      by_cases endCell : owner.val + 1 < n
      · rw [Nat.mod_eq_of_lt endCell] at value
        omega
      · have wrap : owner.val + 1 = n := by omega
        rw [wrap, Nat.mod_self] at value
        omega, (1, 0)⟩
  boundary := Vector.ofFn Fin.elim0

private def periodicGeometry (dimension : Nat) {n ni : Nat}
    (mesh : Mesh2D.Mesh Float n ni 0) (exact : Mesh2D.Mesh Rat n ni 0)
    (centres : Values (Area Float) n)
    (nativeVertices : Option (Values (Values (Area Float) 4) n))
    (exactVertices : Option (Values (Values (Area Rat) 4) n))
    (nativeEdges : Array Float := #[]) (exactEdges : Array Rat := #[]) :
    Except String PhysicalMesh := do
  let Decidable.isTrue positive := (inferInstance : Decidable (∀ i : Fin n, 0 < exact.volume[i]))
    | throw "invalid-periodic-volume"
  let Decidable.isTrue closure := (inferInstance : Decidable (∀ i : Fin n, incidenceAreaSum exact i = (0,0)))
    | throw "invalid-periodic-closure"
  return ⟨n, ni, 0, mesh, exact, positive, closure, nativeVertices, exactVertices,
    centres, Vector.ofFn Fin.elim0, Vector.ofFn Fin.elim0,
    if dimension == 1 then nativeEdges else #[], if dimension == 1 then exactEdges else #[], none, none, none⟩

def periodicLineGeometry {n : Nat} (size : 2 ≤ n) (widths : Values Float n)
    (centres : Values Float n) : Except String PhysicalMesh := do
  let exact ← widths.mapM fun w => (exactWord w).mapError (·.reason)
  let edges := (List.finRange n).foldl (fun (acc : Array Rat) i =>
    acc.push (acc.back! + exact[i])) #[0]
  periodicGeometry 1 (periodicLineRecords size widths) (periodicLineRecords size exact)
    (centres.map fun x => (x, 0)) none none (edges.map physicalFloat) edges

def periodicLineSites (mesh : PhysicalMesh) : Except String (PhysicalSites mesh 1) := do
  let Decidable.isTrue noBoundary := (inferInstance : Decidable (mesh.outside = 0))
    | throw "periodic-line-has-boundary"
  let inside ← Vector.ofFnM fun f : Fin mesh.inside => do
    let record := mesh.native.interior[f]
    let some x := mesh.lineFaces[record.owner.val+1]? | throw "missing-periodic-line-face"
    let owner : Side mesh.cells := ⟨record.owner, .alongColumns, true, none⟩
    return (⟨owner, record.area, #v[(x, 0)], #v[1]⟩, owner.opposite record.neighbor)
  return ⟨inside, Vector.ofFn fun f => Fin.elim0 (Fin.cast noBoundary f)⟩

def periodicLineSamples {n : Nat} (widths : Values Float n)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh widths.get (1 : Float))) (lobatto : Bool)
    (u : Cells Float n) : PhysicalSamples (CartesianEuler.State Float) 1 :=
  let coordinates := CartesianEuler.components Float
  let groups := Vector.ofFn fun cell : Fin n =>
    let trace upper := coordinates.materialize (coordinates.pack fun k =>
      reconstruct (fun j => coordinates.unpack u[j] k) cell (cell, upper))
    #v[HighOrderNative.lineSamples coordinates lobatto (trace false) (trace true) (fun () => u[cell])]
  ⟨groups.toArray, #[]⟩

def periodicTensorGeometry {n : Nat} (size : 2 ≤ n) (shear : Float)
    (native : Mesh2D.Periodic.Generated Float n) : Except String PhysicalMesh := do
  let exactShear ← (exactWord shear).mapError (·.reason)
  let exact := Mesh2D.Periodic.generate size (fun k => (k : Rat)) exactShear
  let vertices {α : Type} (topology : Indexed2D.Topology α (n*n) (2*(n*n)) 0) :
      Except String (Values (Values (Area α) 4) (n*n)) :=
    Vector.ofFnM fun i : Fin (n*n) => do
      let points := (topology.cellNodes i).map topology.nodePosition
      Multidimensional.NativeReplay.fitSize 4 points
  let f ← vertices (Periodic2D.generatedTopology n Nat.toFloat shear)
  let r ← vertices (Periodic2D.generatedTopology n (fun k => (k : Rat)) exactShear)
  periodicGeometry 2 native.mesh exact.mesh native.centers (some f) (some r)

/-- Each oriented periodic face uses the owner's chart; the neighbor uses the
same node index in the translated periodic chart. -/
def periodicTensorSites {n q : Nat} (mesh : PhysicalMesh)
    (native : Mesh2D.Periodic.Generated Float n) (rule : Values (Float × Float) q) :
    Except String (PhysicalSites mesh q) := do
  let Decidable.isTrue noBoundary := (inferInstance : Decidable (mesh.outside = 0))
    | throw "periodic-tensor-has-boundary"
  let Decidable.isTrue faceCount := (inferInstance : Decidable (mesh.inside = 2*(n*n)))
    | throw "wrong-periodic-face-count"
  let interior := Vector.ofFn fun f : Fin mesh.inside =>
    let j := Fin.cast faceCount f
    let along := ((PeriodicMesh2D.faceIndex n).symm j).1 == 0
    let axis := if along then ChartAxis.alongColumns else ChartAxis.alongRows
    let face := mesh.native.interior[f]
    let center := native.midpoints[j]
    let tangent := if along then (-face.area.2, face.area.1) else (face.area.2, -face.area.1)
    let locations := rule.map fun (x, _) => (center.1 + x*tangent.1, center.2 + x*tangent.2)
    let owner : Side mesh.cells := ⟨face.owner, axis, true, none⟩
    (⟨owner, face.area, locations, rule.map Prod.snd⟩, owner.opposite face.neighbor)
  return ⟨interior, Vector.ofFn fun f => Fin.elim0 (Fin.cast noBoundary f)⟩

def periodicTensorMusclSamples {n : Nat} (native : Mesh2D.Periodic.Generated Float n)
    (topology : Indexed2D.Topology Float (n*n) (2*(n*n)) 0)
    (reconstruct : ScalarReconstruction (Indexed2D.mesh native.mesh topology))
    (u : Cells Float (n*n)) : PhysicalSamples (CartesianEuler.State Float) 1 :=
  let coordinates := CartesianEuler.components Float
  let groups (direction : Fin 2) := Vector.ofFn fun cell : Fin (n*n) =>
    let index := PeriodicMesh2D.cellIndex n
    let (row, column) := index.symm cell
    let back := if direction == 0 then (row, prevIdx column) else (prevIdx row, column)
    let faces := PeriodicMesh2D.faceIndex n
    let left := (faces (direction, back), true)
    let right := (faces (direction, (row, column)), false)
    let trace side := coordinates.materialize (coordinates.pack fun k =>
      reconstruct (fun j => coordinates.unpack u[j] k) cell (.inl side))
    #v[⟨trace left, none, trace right⟩]
  ⟨(groups 0).toArray, (groups 1).toArray⟩

def periodicTensorWenoSamples {n : Nat} (native : Mesh2D.Periodic.Generated Float n)
    (epsilon : Float) (u : Cells Float (n*n)) : PhysicalSamples (CartesianEuler.State Float) 3 :=
  let coordinates := CartesianEuler.components Float
  let normal := CartesianWeno.normalTraces native.mesh coordinates epsilon u
  let groups (direction : Fin 2) := Vector.ofFn fun cell : Fin (n*n) =>
    let index := PeriodicMesh2D.cellIndex n
    let (row, column) := index.symm cell
    let back := if direction == 0 then (row, prevIdx column) else (prevIdx row, column)
    let faces := PeriodicMesh2D.faceIndex n
    let left := CartesianWeno.sideCandidates coordinates epsilon gaussRule (fun f => normal[f].2)
      (faces (direction, back))
    let right := CartesianWeno.sideCandidates coordinates epsilon gaussRule (fun f => normal[f].1)
      (faces (direction, (row, column)))
    let means := CartesianWeno.lineMeans coordinates epsilon gaussRule u (direction == 0) cell
    Vector.ofFn fun q : Fin 3 => HighOrderNative.lineSamples coordinates true left[q] right[q] (fun () => means[q])
  ⟨(groups 0).toArray, (groups 1).toArray⟩

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.FV.Periodic2DRates
import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FixedMeshFixtures
import CFDLean.Exec.PeriodicMesh2D

namespace CFDLean.ReviewCases.Indexed2D

open CFDLean.Exec CFDLean.Exec.FV

local instance : Scalar Rat where
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def triangleTopology : Indexed2D.Topology Rat 2 1 4 where
  Node := Fin 4
  Edge := Indexed2D.Face 1 4
  nodePosition := (#v[(0, 0), (2, 0), (2, 1), (0, 2)] : _root_.Vector (Rat × Rat) 4).get
  cellNodes := fun i => if i = 0 then #[0, 1, 2] else #[0, 2, 3]
  faceEdges := fun f => #[f]

private def triangleRecords : Option (Mesh2D.Mesh Rat 2 1 4) :=
  let fixture := Mesh2D.Fixtures.triangles (α := Rat)
  Mesh2D.decode? (fun v => decide (0 < v)) fixture.volumes fixture.faces fixture.boundaries

private def indexedTriangles : Bool := Id.run do
  let some records := triangleRecords
    | return false
  let m := Indexed2D.mesh records triangleTopology
  let cells := Indexed2D.cellIndex records triangleTopology
  let sides := Indexed2D.incidenceIndex records triangleTopology
  let state : m.Cell → Rat := (#v[2, 5] : _root_.Vector Rat 2).get
  let model : Model Rat m.Area Rat :=
    { Instances.advection 1 with
      flux := fun area u => (area.1 + 2 * area.2) * u
      speed := fun area _ _ => Scalar.abs (area.1 + 2 * area.2) }
  let traces := lift (m := m) model (scalarComponents Rat) firstOrder (fun c => #[c]) cells sides state
  let flux := upwind (fun (area : Rat × Rat) => area.1 + 2 * area.2)
  let boundary (_ : Unit) (_ : m.Face) (_ : m.BoundaryTag) (_ : Rat) := (1 : Rat)
  let saved := scatterSlots model cells (transfers flux boundary () traces)
  return saved.toArray == #[4, 17] && m.incidences 0 == #[.inl (0, false), .inr 0, .inr 1]

#guard indexedTriangles

private def periodicTopology : Indexed2D.Topology Rat 4 8 0 where
  Node := Fin 4
  Edge := Indexed2D.Face 8 0
  nodePosition i :=
    let x := ((i.val % 2 : Nat) : Rat) / 2
    let y := ((i.val / 2 : Nat) : Rat) / 2
    (x + y / 2, y)
  cellNodes i :=
    let east : Fin 4 := if i.val % 2 = 0 then i + 1 else i - 1
    let north := i + 2
    #[i, east, east + 2, north]
  faceEdges f := #[f]

private def coincidentSeams : Bool :=
  let records := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)).mesh
  let m := Indexed2D.mesh records periodicTopology
  let slots := Indexed2D.incidenceIndex records periodicTopology
  let own := m.owner (.inl 0)
  let other := (m.incidences 0).filter fun side => match side with
    | .inl (f, true) => records.interior[f].owner == records.interior[0].neighbor
    | _ => false
  match other[0]? with
  | none => false
  | some incoming =>
    m.incidentCell own == 0 && m.incidentCell incoming == 0 && own != incoming &&
      (slots.slot own).val != (slots.slot incoming).val

#guard coincidentSeams

private def burgersRatesAgree : Bool :=
  let grid := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)).mesh
  let m := Indexed2D.mesh grid periodicTopology
  let indices := Indexed2D.cellIndex grid periodicTopology
  let seam := Mesh2D.Periodic.generateSeam (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)
  let means : Mesh2D.Values Rat 4 := #v[1, 2, -1, 3]
  let pairs := Mesh2D.PeriodicMUSCL.traces .musclBJ 1 grid seam means
  let saved := Mesh2D.PeriodicBurgers.stageDissipations .musclBJ 1 grid seam means
  let coefficients : Mesh2D.Values Rat 8 := _root_.Vector.ofFn fun f => saved[f].2.2
  let legacy := Mesh2D.PeriodicBurgers.localRates grid coefficients
  let shared := cellRates (m := m) indices 2 (Indexed2D.faceValues coefficients.get Fin.elim0)
  let expected := Mesh2D.PeriodicBurgers.speed (1 / 2) legacy
  shared.toArray == legacy.toArray &&
    (match cellRateMaximum (m := m) indices 2 (fun _ => true)
      (Mesh2D.PeriodicBurgers.faceRate (fun _ => true)) (Indexed2D.faceValues pairs.get Fin.elim0) with
    | .ok (maximum, slot) => ((1 / 2) * maximum, slot) == expected
    | .error _ => false)

#guard burgersRatesAgree

private def shearedAdvectionRate : Rat × Nat :=
  let grid := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)).mesh
  let m := Indexed2D.mesh grid periodicTopology
  let indices := Indexed2D.cellIndex grid periodicTopology
  let coefficients (face : m.Face) :=
    let area := m.area face
    Scalar.abs (2 * area.1 - 3 * area.2)
  let maximum := maximumCellRate (cellRates (m := m) indices 2 coefficients)
  ((1 / 2) * maximum.1, maximum.2)

#guard shearedAdvectionRate == (13 / 2, 0)

end CFDLean.ReviewCases.Indexed2D

import CFDLean.Exec.FixedMeshFixtures
import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.FV.Instances.Advection

namespace CFDLean.ReviewCases.BlockFirstOrder

open CFDLean.Exec CFDLean.Exec.FV

private local instance : Scalar Rat where
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def topology : Indexed2D.Topology Rat 2 1 4 where
  Node := Empty
  Edge := Empty
  nodePosition := Empty.elim
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]

private def triangleProbe (reversed : Bool) (dt : Rat) :
    Option (Array Rat × Array Rat × Array Bool × Array Rat × Array Rat) := do
  let fixture := Mesh2D.Fixtures.triangles (α := Rat)
  let records ← if reversed then
    Mesh2D.decode? (0 < ·) fixture.volumes fixture.faces #[(0,0,-2),(0,-1,0),(1,1,2),(1,-2,0)]
    else Mesh2D.decode? (0 < ·) fixture.volumes fixture.faces fixture.boundaries
  let m := Indexed2D.mesh records topology
  let cells := Indexed2D.cellIndex records topology
  let state : Mesh2D.Values Rat 2 := if reversed then #v[1, 1] else #v[2, 5]
  let ext : Mesh2D.Values Rat 4 := #v[1, 1, 1, 1]
  let speed (area : Rat × Rat) := fixture.velocity.1 * area.1 + fixture.velocity.2 * area.2
  let model : Model Rat (Rat × Rat) Rat :=
    { Instances.advection 1 with
      flux := fun area u => speed area * u
      speed := fun area _ _ => Scalar.abs (speed area) }
  let step := Fixed2D.firstOrderStep records topology model (scalarComponents Rat)
    (Mesh2D.upwind fixture.velocity) 1 dt state ext
  let rates := cellRateSums (m := m) cells fun f => Scalar.abs (speed (m.area f))
  let cfl := m.cells.map fun c => decide (dt * rates.get (cells.slot c) ≤ m.measure c)
  let closureX := Mesh2D.scatter records (records.interior.map fun f => f.area.1) (records.boundary.map fun f => f.2.1)
  let closureY := Mesh2D.scatter records (records.interior.map fun f => f.area.2) (records.boundary.map fun f => f.2.2)
  return (step.1.toArray, rates.toArray, cfl, closureX.toArray, closureY.toArray)

-- Controls (a) and (b) exercise the production indexed step and occurrence-counted cell rates.
#guard triangleProbe false (1/8) == some (#[3/2, 63/16], #[8, 10], #[true, true], #[0, 0], #[0, 0])
#guard triangleProbe false (1/2) == some (#[0, 3/4], #[8, 10], #[false, false], #[0, 0], #[0, 0])
#guard triangleProbe true (1/8) == some (#[5/4, 1], #[8, 10], #[true, true], #[-2, 0], #[0, 0])

private abbrev repeatedFaces : Mesh Rat where
  Cell := Unit
  Face := Bool
  Edge := Empty
  Node := Empty
  Incidence := Bool
  Point := Rat
  Area := Rat
  BoundaryTag := Unit
  cells := #[()]
  orderedFaces := #[false, false, false, true, true, true]
  nodePosition := Empty.elim
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]
  measure := fun _ => 1
  area := fun inward => if inward then -1 else 1
  incidentCell := fun _ => ()
  incidences := fun _ => #[false, true]
  owner := id
  neighbor := fun _ => .inr ()

private def repeatedCells : CellIndex repeatedFaces where
  slot := fun _ => 0
  cell_at_slot := by rintro ⟨⟩; rfl
  slot_of_cell := by
    intro i
    apply Fin.ext
    change 0 = i.val
    have bound : i.val < 1 := i.isLt
    omega

private def repeatedSides : IncidenceIndex repeatedFaces where
  slot := fun i => if i then 1 else 0
  incidence_at_slot := by intro i; cases i <;> rfl

private def repeatProbe (dt : Rat) : Rat × Rat × Bool :=
  let model := Instances.advection (1 : Rat)
  let traces := lift (m := repeatedFaces) model (scalarComponents Rat) firstOrder
    (fun c => #[c]) repeatedCells repeatedSides
  let residual := fvResidual (m := repeatedFaces) model repeatedCells traces (upwind id)
    (fun (_ : Rat) _ _ _ => 0)
  let step := advanceFV model (fvOperator model 1 residual) 0 dt (fun _ => 1)
  let rate := (cellRateSums repeatedCells fun f => Scalar.abs (repeatedFaces.area f)).get 0
  (step (), rate, decide (dt * rate ≤ repeatedFaces.measure ()))

-- Control (f) compares a timestep that misses the repeated faces with its occurrence-counted limit.
#guard (repeatedFaces.incidences ()).size == 2
#guard decide ((1/2 : Rat) * (repeatedFaces.incidences ()).size ≤ repeatedFaces.measure ())
#guard repeatProbe (1/2) == (-1/2, 6, false)
#guard repeatProbe (1/6) == (1/2, 6, true)

end CFDLean.ReviewCases.BlockFirstOrder

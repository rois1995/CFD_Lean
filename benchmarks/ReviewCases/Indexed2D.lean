import CaseFile.Sha256
import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.FV.Periodic2DCompatibility
import CFDLean.Exec.FV.Reconstruction2D
import CFDLean.Exec.FV.Tableau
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

private def fixedStepAgrees : Bool := Id.run do
  let some records := triangleRecords
    | return false
  let velocity : Rat × Rat := (1, 2)
  let model := Periodic2D.advectionModel velocity
  let flux := upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)
  let u : Mesh2D.Values Rat 2 := #v[2, 5]
  let ext : Mesh2D.Values Rat 4 := #v[1, 1, 1, 1]
  let (next, inside, outside) := Fixed2D.firstOrderStep records triangleTopology model
    (scalarComponents Rat) flux 1 (1 / 8) u ext
  let (expectedInside, expectedOutside) := Mesh2D.transfers records (Mesh2D.upwind velocity) u ext
  return inside.toArray == expectedInside.toArray && outside.toArray == expectedOutside.toArray &&
    next.toArray == (Mesh2D.step records (· * ·) (Mesh2D.upwind velocity) (1 / 8) u ext).toArray

#guard fixedStepAgrees

private def periodicTopology (shear : Rat) : Indexed2D.Topology Rat 4 8 0 where
  Node := Fin 4
  Edge := Indexed2D.Face 8 0
  nodePosition i :=
    let x := ((i.val % 2 : Nat) : Rat) / 2
    let y := ((i.val / 2 : Nat) : Rat) / 2
    (x + shear * y, y)
  cellNodes i :=
    let east : Fin 4 := if i.val % 2 = 0 then i + 1 else i - 1
    let north := i + 2
    #[i, east, east + 2, north]
  faceEdges f := #[f]

private def coincidentSeams : Bool :=
  let records := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)).mesh
  let m := Indexed2D.mesh records (periodicTopology (1 / 2))
  let slots := Indexed2D.incidenceIndex records (periodicTopology (1 / 2))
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
  let topology := periodicTopology (1 / 2)
  let m := Indexed2D.mesh grid topology
  let indices := Indexed2D.cellIndex grid topology
  let seam := Mesh2D.Periodic.generateSeam (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)
  let means : Mesh2D.Values Rat 4 := #v[1, 2, -1, 3]
  let reconstruction := Reconstruction2D.reconstruct grid topology seam .musclBJ 1
  let traces := Periodic2D.stageTraces grid topology seam Periodic2D.burgersModel reconstruction means
  let pairs := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
  let coefficient (face : m.Face) :=
    let (left, right) := pairs face
    Mesh2D.PeriodicBurgers.dissipation (m.area face) left right
  let shared := cellRates (m := m) indices 2 coefficient
  shared.toArray == #[5, 8, 6, 9] &&
    (match cellRateMaximum (m := m) indices 2 (fun _ => true)
      (Mesh2D.PeriodicBurgers.faceRate (fun _ => true)) pairs with
    | .ok (maximum, slot) => ((1 / 2) * maximum, slot) == (9 / 2, 3)
    | .error _ => false)

#guard burgersRatesAgree

private def periodicStepAgrees : Bool :=
  let n := 2
  let shear : Rat := 1 / 2
  let grid := (Mesh2D.Periodic.generate (N := n) (by decide) (fun i => (i : Rat)) shear).mesh
  let topology := Periodic2D.generatedTopology n (fun i => (i : Rat)) shear
  let seam := Mesh2D.Periodic.generateSeam (N := n) (by decide) (fun i => (i : Rat)) shear
  let u : Mesh2D.Values Rat 4 := #v[1, 2, -1, 3]
  let q : Rat := 1 / 2
  let stepSize : Rat := 1 / 16
  -- SSPRK3 values from the independent md_burgers_2d_oracle.py with this field and timestep.
  let cases : List (Mesh2D.PeriodicMUSCL.Mode × (Rat × Nat) × Array Rat) :=
    [(.first, (9 / 2, 3),
        #[94631393 / 100663296, 416131193 / 201326592, -1116703 / 4194304, 151613575 / 67108864]),
      (.musclNone, (5, 3),
        #[39763218245 / 51539607552, 102772640591 / 51539607552, -6370940627 / 25769803776,
          21317343363 / 8589934592]),
      (.musclBJ, (9 / 2, 3),
        #[2788481574034517063 / 3245969431427284992, 2247305778451948357 / 1081989810475761664,
          -140237618655965145 / 540994905237880832, 29456538905007241 / 12679568091512832])]
  cases.all fun (mode, expectedRadius, expectedState) =>
    let reconstruction := Reconstruction2D.reconstruct grid topology seam mode 1
    let next := Periodic2D.run grid topology seam Periodic2D.burgersModel reconstruction
      Periodic2D.burgersTransfer .ssprk3 1 stepSize u
    match Periodic2D.burgersRadius grid topology seam (fun _ => true) mode 1 q u with
    | .error _ => false
    | .ok radius =>
      next.toArray == expectedState &&
        radius == expectedRadius

#guard periodicStepAgrees

private def shearedAdvectionRate : Rat × Nat :=
  let grid := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) (1 / 2)).mesh
  let m := Indexed2D.mesh grid (periodicTopology (1 / 2))
  let indices := Indexed2D.cellIndex grid (periodicTopology (1 / 2))
  let coefficients (face : m.Face) :=
    let area := m.area face
    Scalar.abs (2 * area.1 - 3 * area.2)
  let maximum := maximumCellRate (cellRates (m := m) indices 2 coefficients)
  ((1 / 2) * maximum.1, maximum.2)

#guard shearedAdvectionRate == (13 / 2, 0)

private def selectedViewTrace (accept : Bool) : Rat :=
  let width (_ : Fin 1) := (1 : Rat)
  let m := Periodic1D.mesh width 1
  let coordinates : Components Rat Rat :=
    { count := 2, pack := fun values => values 1, unpack := fun value _ => value }
  let model := { Instances.advection (1 : Rat) with
    variableMap := some (fun _ _ => coordinates)
    testAdmissible := fun _ => accept }
  let reconstruction : ComponentReconstruction m Rat :=
    fun view k values cell _ => values cell + view.count + k.val
  liftWithComponents model (scalarComponents Rat) reconstruction (fun c => #[c])
    (Periodic1D.cellIndex width 1) (Periodic1D.incidenceIndex width 1) (fun _ => 2) (0, false)

#guard selectedViewTrace true == 5
#guard selectedViewTrace false == 2

private inductive CoupledMode where
  | first
  | unlimited
  | bj
  | zero
  | supplied

private abbrev CoupledState := Fin 2 → Rat
private abbrev CoupledField := Fin 4 → CoupledState
private abbrev CoupledValues := _root_.Vector CoupledState 4

private def coupledModel : Model Rat (Rat × Rat) CoupledState where
  zero := fun _ => 0
  add := fun l r k => l k + r k
  sub := fun l r k => l k - r k
  scale := fun a v k => a * v k
  flux := fun area u k => (area.1 + 2 * area.2) * u (1 - k)
  speed := fun area _ _ => Scalar.abs (area.1 + 2 * area.2)
  admissible := fun _ => True
  testAdmissible := fun _ => true

private def initialCoupled : CoupledField :=
  fun i k =>
    let pair := (#v[(-2, -1), (0, 3), (-1, 7), (4, 0)] : _root_.Vector (Rat × Rat) 4)[i]
    if k = 0 then pair.1 else pair.2

private def suppliedFactor (component : Nat) (i : Fin 4) : Rat :=
  if component = 0 then (if i = 3 then 1 else 0) else (if i = 1 then 1 else 0)

private def coupledReconstruct (grid : Mesh2D.PeriodicMUSCL.Grid Rat 2)
    (topology : Indexed2D.Topology Rat 4 8 0)
    (seam : Mesh2D.Periodic.SeamData Rat 2) (mode : CoupledMode) :
    ComponentReconstruction (Indexed2D.mesh grid topology) CoupledState :=
  fun _ k => match mode with
    | .first => firstOrder
    | .unlimited => Reconstruction2D.reconstruct grid topology seam .musclNone 1
    | .bj => Reconstruction2D.reconstruct grid topology seam .musclBJ 1
    | .zero => Reconstruction2D.supplied grid topology seam (fun _ => 0)
    | .supplied => Reconstruction2D.supplied grid topology seam (suppliedFactor k.val)

-- Materialize both coordinates once so later stages read values without repeating the reconstruction.
private def storeCoupled (field : CoupledField) : CoupledValues :=
  let values := _root_.Vector.ofFn fun i =>
    let cell := field i
    (cell 0, cell 1)
  values.map fun point k => if k = 0 then point.1 else point.2

private def words (u : CoupledState) : List Rat := [u 0, u 1]

private def fieldWords (u : CoupledField) : List Rat :=
  (List.finRange 4).flatMap fun i => words (u i)

private def scalarWords (value : Rat) : String := s!"{value.num}/{value.den}"

private def initialFactors (seam : Mesh2D.Periodic.SeamData Rat 2) (mode : CoupledMode) : List Rat :=
  (List.finRange 2).flatMap fun k => (List.finRange 4).map fun i =>
    match mode with
    | .first | .zero => 0
    | .unlimited => 1
    | .supplied => suppliedFactor k.val i
    | .bj =>
      let values := fun j => initialCoupled j k
      Reconstruction2D.barthJespersen 1 seam values i (Reconstruction2D.rawGradient seam values i)

private def snapshotCoupled (shear : Rat) (mode : CoupledMode) : String × Bool := Id.run do
  let grid := (Mesh2D.Periodic.generate (N := 2) (by decide)
    (fun i => (i : Rat)) shear).mesh
  let seam := Mesh2D.Periodic.generateSeam (N := 2) (by decide) (fun i => (i : Rat)) shear
  let topology := periodicTopology shear
  let m := Indexed2D.mesh grid topology
  let cells := Indexed2D.cellIndex grid topology
  let sides := Indexed2D.incidenceIndex grid topology
  let traces := liftWithComponents (m := m) coupledModel (conservedComponents Rat 2)
    (coupledReconstruct grid topology seam mode) (Reconstruction2D.stencilCells seam) cells sides
  let exterior (_ : Rat) (_ : m.Face) (tag : m.BoundaryTag) (_ : CoupledState) := Fin.elim0 tag
  let numerical := rusanov coupledModel (1 / 2)
  let pairs := facePair exterior 0 (traces initialCoupled)
  let fluxes := transfers numerical exterior 0 (traces initialCoupled)
  let residual := fvResidual coupledModel cells traces numerical exterior
  let faces := m.orderedFaces.toList
  let spatial := (faces.flatMap fun f => words (pairs f).1 ++ words (pairs f).2) ++
    initialFactors seam mode ++ (faces.flatMap fun f => words (fluxes f)) ++ fieldWords (residual 0 initialCoupled)
  let run (tableau : ShuOsherTableau Rat) :=
    runTableau (M := StateM (Array CoupledValues)) tableau (T := Rat) (X := CoupledField) (fun offset time dt => time + offset * dt)
      (fun _ _ dt field => do
        let stored := liftCellsWithComponents (m := m) coupledModel (conservedComponents Rat 2)
          (coupledReconstruct grid topology seam mode) (Reconstruction2D.stencilCells seam) field
        let (inside, outside) := stored.use cells sides (fun lifted =>
          Fixed2D.faceArrays grid topology numerical lifted (Vector.ofFn Fin.elim0))
        let computed := Fixed2D.advanceFromTransfers grid topology coupledModel 1 dt
          (Vector.ofFn field) inside outside
        let next := storeCoupled computed.get
        modify (·.push next)
        pure (fun i => next[i]))
      (fun _ a l b r => do
        let mixed := storeCoupled (blend (m := m) coupledModel a l b r)
        modify (·.push mixed)
        pure (fun i => mixed[i])) 0 (1 / 32) initialCoupled
  let (ssp2, _) := (run (ssprk2Tableau 1)).run #[]
  let (_, ssp3) := (run (ssprk3Tableau 1)).run #[]
  let stages : Array CoupledValues := ssp3.extract 0 4 ++ #[storeCoupled ssp2] ++ ssp3.extract 4 5
  let amountOK := stages.all fun row =>
    ((List.finRange 4).map (fun i => grid.volume[i] * row[i] 0)).sum == 1 / 4 &&
      ((List.finRange 4).map (fun i => grid.volume[i] * row[i] 1)).sum == 9 / 4
  let allValues := spatial ++ stages.toList.flatMap (fun row => fieldWords (fun i => row[i]))
  return (CaseFile.Sha256.hash (String.intercalate "," (allValues.map scalarWords)).toUTF8, amountOK)

-- Full spatial and stage snapshots from md_unify_2d_oracle.py at 4c9db75.
-- The digest covers each rational numerator/denominator in face and cell order.
#guard snapshotCoupled (0) .first ==
  ("7e3ca3a3c515cc2f2e52441ba05caf0e00c3f692d84f24b949601c0cf98211fe", true)
#guard snapshotCoupled (0) .unlimited ==
  ("cf1f5f3bb3bab53dc0a4aa1aec2b1f754410711b78d8af8898069caa70e783bd", true)
#guard snapshotCoupled (0) .bj ==
  ("d774cb9c93d456bdaa5c538e6e42dc0bfb742355649b499e23dc965c34a316ef", true)
#guard snapshotCoupled (0) .zero ==
  ("7e3ca3a3c515cc2f2e52441ba05caf0e00c3f692d84f24b949601c0cf98211fe", true)
#guard snapshotCoupled (0) .supplied ==
  ("bcf8ad8b980d53e10d88e23adc2051a262a078b3fd762ace7b984cf859b8e06f", true)
#guard snapshotCoupled (1/2) .first ==
  ("1c47286ddcbdd9d3589f0c1d40a218654e388aa607f2021e3b2eb20c98e391f8", true)
#guard snapshotCoupled (1/2) .unlimited ==
  ("1270798a9ccb54f01d8052a67e1526e07c3d137bb2c20e0a06e94148b11af328", true)
#guard snapshotCoupled (1/2) .bj ==
  ("13a62ad068e0631bf973aee5a58752e58042ae9ebb2952556a740e6b8c99a1c8", true)
#guard snapshotCoupled (1/2) .zero ==
  ("1c47286ddcbdd9d3589f0c1d40a218654e388aa607f2021e3b2eb20c98e391f8", true)
#guard snapshotCoupled (1/2) .supplied ==
  ("d7cf9464b4495f8f5a42312247f00257df85dc255bacf5333374cba218db7612", true)

end CFDLean.ReviewCases.Indexed2D

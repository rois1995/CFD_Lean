import Std
import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.Instances.Burgers
import CFDLean.Exec.FV.Instances.Euler
import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.FV.Tableau
import CFDLean.Exec.LimiterKernel

namespace CFDLean.ReviewCases.UnifiedFV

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

local instance : ScalarSign Rat where
  isPos x := decide (0 < x)

private def widths : Vector Rat 3 := #v[1 / 4, 1 / 2, 1 / 4]
private def initial : Vector Rat 3 := #v[1, 2, -1]

private def advection {n : Nat} (widths u : Vector Rat n) (velocity : Rat)
    (scheme : ShuOsherTableau Rat) : Vector Rat n :=
  Periodic1D.advectionRun (fun i => widths[i]) velocity firstOrder scheme 0 (1 / 8) (fun i => u[i])

#guard advection widths initial 1 feTableau == #v[0, 7 / 4, 1 / 2]
#guard advection widths initial (-1) feTableau == #v[3 / 2, 5 / 4, 0]
#guard advection widths initial 0 feTableau == initial
#guard advection #v[1] #v[2] 1 feTableau == #v[2]
#guard advection widths initial 1 (ssprk2Tableau 1) == #v[5 / 8, 53 / 32, 1 / 16]
#guard advection widths initial (-1) (ssprk2Tableau 1) == #v[19 / 16, 47 / 32, -1 / 8]
#guard advection widths initial 1 (ssprk3Tableau 1) == #v[43 / 96, 659 / 384, 23 / 192]
#guard advection widths initial (-1) (ssprk3Tableau 1) == #v[245 / 192, 553 / 384, -5 / 32]
#guard advection widths initial 0 (ssprk3Tableau 1) == initial

private def advectionPreservesConstants (width : Fin 5 → Rat) : Bool :=
  let limiters : List Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
  let reconstructions : List (ScalarReconstruction (Periodic1D.mesh width 1)) :=
    firstOrder :: Periodic1D.wenoJS5 (width := width) (unitArea := 1) 1 :: limiters.map (fun limiter =>
      Periodic1D.muscl (width := width) (unitArea := 1) (limiterSlope limiter))
  let schedules := [feTableau (α := Rat), ssprk2Tableau 1, ssprk3Tableau 1]
  [-1, 0, 1].all fun velocity =>
    reconstructions.all fun reconstruct => schedules.all fun scheme =>
      Periodic1D.advectionRun width velocity reconstruct scheme 0 (1 / 16) (fun _ => 2) ==
        #v[2, 2, 2, 2, 2]

#guard advectionPreservesConstants (fun i => (#v[1 / 8, 1 / 4, 1 / 8, 1 / 4, 1 / 4] : Vector Rat 5)[i])
#guard advectionPreservesConstants (fun _ => 1 / 5)

#guard rusanov (Instances.burgers (α := Rat)) (1 / 2) 1 1 2 == Scalar.rusanov (1 : Rat) 2

private def eulerFallback : Rat × Rat :=
  let width (_ : Fin 1) := (1 : Rat)
  let mesh := Periodic1D.mesh width 1
  let cells := Periodic1D.cellIndex width 1
  let sides := Periodic1D.incidenceIndex width 1
  let model := Instances.euler (7 / 5 : Rat) id
  let mean (_ : mesh.Cell) := FV1D.triple (1 : Rat) 0 2
  let reconstruct : ScalarReconstruction mesh := fun values cell side =>
    if side.2 then 0 else values cell + 2
  let face := lift (m := mesh) model (conservedComponents Rat 3) reconstruct
    (fun c => #[c]) cells sides mean
  (face (0, false) 0, face (0, true) 0)

#guard eulerFallback == (1, 1)

private def speedMaximum (values : Vector Rat 3) (valid : Rat → Bool) : Except Nat (Rat × Nat) :=
  let width (i : Fin 3) := widths[i]
  let mesh := Periodic1D.mesh width (1 : Rat)
  let indices := Periodic1D.cellIndex width 1
  let traces (side : mesh.Incidence) := values.get side.1
  let pairs := facePair (m := mesh) (fun _ _ tag _ => nomatch tag) () traces
  faceSpeedMaximum (m := mesh) Instances.burgers indices valid pairs

#guard match speedMaximum #v[0, 2, -2] (fun _ => true) with
  | .ok (speed, owner) => speed == 2 && owner == 0
  | .error _ => false
#guard match speedMaximum #v[1, 2, 3] (fun speed => speed != 3) with
  | .error owner => owner == 1
  | .ok _ => false

#guard diagonalFaceRate (m := Periodic1D.mesh (fun (_ : Fin 1) => (1 : Rat)) 1)
  Instances.burgers (· != 3) 1 1 3 == none

private abbrev boundaryMesh (volumes : Vector Rat 2) : Mesh Rat where
  Cell := Fin 2
  Face := Bool
  Edge := Empty
  Node := Empty
  Incidence := Fin 3
  Point := Rat
  Area := Rat
  BoundaryTag := Unit
  cells := #[0, 1]
  orderedFaces := #[false, true]
  nodePosition := Empty.elim
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]
  measure := volumes.get
  area := fun face => if face then 3 else 1
  incidentCell := fun incidence => if incidence = 0 then 0 else 1
  incidences := fun cell => if cell = 0 then #[0] else #[1, 2]
  owner := fun face => if face then 2 else 0
  neighbor := fun face => if face then .inr () else .inl 1

private theorem boundarySlot (i : Fin 2) : (#[0, 1] : Array (Fin 2))[i.val]'i.isLt = i := by
  revert i
  decide

private def boundaryIndices (volumes : Vector Rat 2) : CellIndex (boundaryMesh volumes) where
  slot := id
  cell_at_slot := boundarySlot
  slot_of_cell := boundarySlot

private def boundaryRate (volumes : Vector Rat 2) (valid : Rat → Bool) : Except Nat (Rat × Nat) :=
  cellRateMaximum (m := boundaryMesh volumes) (boundaryIndices volumes) 2 valid
    (fun area (_ : Rat) _ => some area) (fun _ => (0, 0))

#guard match boundaryRate #v[1 / 2, 1 / 2] (fun _ => true) with
  | .ok (rate, cell) => rate == 4 && cell == 1
  | .error _ => false
#guard match boundaryRate #v[1 / 2, 2] (fun _ => true) with
  | .ok (rate, cell) => rate == 1 && cell == 0
  | .error _ => false
#guard match boundaryRate #v[0, 2] (· != 3) with
  | .error cell => cell == 1
  | .ok _ => false
#guard match boundaryRate #v[0, 2] (fun _ => true) with
  | .error cell => cell == 0
  | .ok _ => false

private def selfRate : Vector Rat 1 :=
  let width (_ : Fin 1) := (1 : Rat)
  cellRates (m := Periodic1D.mesh width 1) (Periodic1D.cellIndex width 1) 2 (fun _ => 3)

#guard selfRate == #v[3]

private inductive AuditFailure where
  | rejectedInput
  | unexpectedEvaluation

private def auditedSchedule (reject : Bool) : Except AuditFailure (Array (Nat × Rat)) :=
  runTableau (α := Rat) (ssprk3Tableau 1) (fun offset time dt => time + offset * dt)
    (fun label stageTime dt history =>
      if dt != 2 then .error .unexpectedEvaluation
      else if reject && label.val == 1 then .error .rejectedInput
      else .ok (history.push (label.val, stageTime)))
    (fun label _ _ _ right => .ok (right.push (label.val, 0)))
    (10 : Rat) 2 #[]

#guard match auditedSchedule false with
  | .ok history => history == #[(0, 10), (1, 12), (2, 0), (3, 11), (4, 0)]
  | .error _ => false
#guard match auditedSchedule true with
  | .error .rejectedInput => true
  | _ => false

end CFDLean.ReviewCases.UnifiedFV

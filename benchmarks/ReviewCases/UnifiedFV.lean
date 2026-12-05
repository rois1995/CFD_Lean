import Std
import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.Instances.Burgers
import CFDLean.Exec.FV.Instances.Euler
import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.FV.Tableau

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

private def widths : Vector Rat 3 := #v[1 / 4, 1 / 2, 1 / 4]
private def initial : Vector Rat 3 := #v[1, 2, -1]

private def advectionFE {n : Nat} (widths u : Vector Rat n) (velocity : Rat) : Vector Rat n :=
  let width (i : Fin n) := widths[i]
  let mesh := Periodic1D.mesh width (1 : Rat)
  let cells := Periodic1D.cellIndex width 1
  let sides := Periodic1D.incidenceIndex width 1
  let model := Instances.advection velocity
  let traces := lift (m := mesh) model (scalarComponents Rat) Periodic1D.firstOrder
    (fun c => #[c]) cells sides
  let residual := fvResidual (m := mesh) model cells traces (upwind (fun area : Rat => velocity * area))
    (fun _ _ tag _ => nomatch tag)
  let op := fvOperator (m := mesh) model 1 residual
  Vector.ofFn (advanceFV (m := mesh) model op 0 (1 / 8) (fun i => u.get i))

#guard advectionFE widths initial 1 == #v[0, 7 / 4, 1 / 2]
#guard advectionFE widths initial (-1) == #v[3 / 2, 5 / 4, 0]
#guard advectionFE widths initial 0 == initial
#guard advectionFE #v[1] #v[2] 1 == #v[2]

#guard rusanov (Instances.burgers (α := Rat)) (1 / 2) 1 1 2 == Scalar.rusanov (1 : Rat) 2

private def eulerFallback : Rat × Rat :=
  let width (_ : Fin 1) := (1 : Rat)
  let mesh := Periodic1D.mesh width 1
  let cells := Periodic1D.cellIndex width 1
  let sides := Periodic1D.incidenceIndex width 1
  let model := Instances.euler (7 / 5 : Rat) id (fun u => 0 < u 0) (fun u => decide (0 < u 0))
  let mean (_ : mesh.Cell) := FV1D.triple (1 : Rat) 0 2
  let reconstruct : ScalarReconstruction mesh := fun values cell side =>
    if side.2 then 0 else values cell + 2
  let face := lift (m := mesh) model (conservedComponents Rat 3) reconstruct
    (fun c => #[c]) cells sides mean
  (face (0, false) 0, face (0, true) 0)

#guard eulerFallback == (1, 1)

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

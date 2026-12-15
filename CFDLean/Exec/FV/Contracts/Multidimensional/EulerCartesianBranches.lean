import CFDLean.Exec.FV.CartesianEuler
import CFDLean.Exec.FV.Contracts.Multidimensional.DirectionalNeighbors
import Lean.Data.Json

/-! Inspect the raw Cartesian Euler choices consumed by the ordinary face pipeline. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Lean
open Mesh2D (Values Area)
open CartesianEuler (State Method)

variable {α : Type} {n : Nat} [Scalar α] [ScalarSign α] [∀ k, OfNat α k]

abbrev EulerFacePoints (α : Type) := Values (State α) 3 × Values (State α) 3

def eulerCartesianWenoCandidates (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values (State α) (n * n)) :
    Values (EulerFacePoints α) (2 * (n * n)) :=
  let coordinates := CartesianEuler.components α
  let normal := CartesianWeno.normalTraces grid coordinates epsilon u
  Vector.ofFn fun f =>
    (CartesianWeno.sideCandidates (n := n) coordinates epsilon rule (fun i => (normal.get i).1) f,
     CartesianWeno.sideCandidates (n := n) coordinates epsilon rule (fun i => (normal.get i).2) f)

def eulerCartesianMusclCandidates (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (m : Model α (Area α) (State α)) (u : Values (State α) (n * n)) :
    LiftedTraces (Indexed2D.mesh grid topology) (State α) :=
  liftCells (m := Indexed2D.mesh grid topology) { m with testAdmissible := fun _ => true }
    (CartesianEuler.components α) (Reconstruction2D.directional grid topology .vanLeer)
    (Reconstruction2D.stencilCells seam) u.get

def eulerCartesianSlopeProduct (u : Values (State α) (n * n)) (c : Fin (n * n)) (f : Fin (2 * (n * n)))
    (k : Fin 4) : α :=
  let (before, after) := Reconstruction2D.directionalNeighbors c f
  ((u.get c).get k - (u.get before).get k) * ((u.get after).get k - (u.get c).get k)

def eulerCartesianWenoBranchLog (valid : State α → Bool) (raw : Values (EulerFacePoints α) (2 * (n * n))) :
    Json :=
  let choose (states : Array (State α)) := states.findIdx? fun x => !valid x
  Json.mkObj [("face_side_first_rejected", toJson (raw.toArray.map fun (l, r) =>
    [choose l.toArray, choose r.toArray]))]

/-- Each entry records the first rejected point in the native short-circuit scan. -/
def eulerCartesianBranches (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (method : Method) (m : Model α (Area α) (State α))
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values (State α) (n * n)) : Json :=
  let choose (raw : Array (State α)) := raw.findIdx? fun x => !m.testAdmissible x
  match method with
  | .firstOrder => .null
  | .vanLeer =>
    let raw := eulerCartesianMusclCandidates grid topology seam m u
    let signs := Array.ofFn fun f : Fin (2 * (n * n)) =>
      let c := PeriodicMesh2D.cellIndex n ((PeriodicMesh2D.faceIndex n).symm f).2
      Array.ofFn fun k => ScalarSign.isPos (eulerCartesianSlopeProduct u c f k)
    Json.mkObj [("owner_first_rejected", toJson (raw.columns.toArray.map choose)),
      ("limiter_signs", toJson signs)]
  | .weno =>
    let raw := eulerCartesianWenoCandidates grid epsilon rule u
    eulerCartesianWenoBranchLog m.testAdmissible raw

end CFDLean.Exec.FV.Contracts.Multidimensional

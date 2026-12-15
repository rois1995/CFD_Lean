import CFDLean.Exec.FV.Contracts.Multidimensional.MaterializedTraces
import CFDLean.Exec.FV.CartesianWeno
import CFDLean.Exec.FV.Periodic2DCompatibility

/-! Select the shared periodic Cartesian Burgers face reconstruction and transfer. -/

namespace CFDLean.Exec.FV.CartesianBurgers

open Mesh2D (Values)

inductive Reconstruction where
  | firstOrder
  | vanLeer
  | weno
  deriving DecidableEq, Repr

variable {α : Type} {n : Nat} [Scalar α] [ScalarSign α] [∀ k, OfNat α k]

/-- The selected Burgers face transfers, kept in mesh order for the CFL, advance and evidence. -/
def faceTransfers (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (method : Reconstruction) (valid : α → Bool)
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values α (n * n)) :
    Values α (2 * (n * n)) :=
  match method with
  | .firstOrder =>
    Periodic2D.withStageTraces grid topology seam Periodic2D.burgersModel firstOrder u fun traces =>
      (Fixed2D.faceArrays grid topology Periodic2D.burgersTransfer traces (Vector.ofFn Fin.elim0)).1
  | .vanLeer =>
    Periodic2D.withStageTraces grid topology seam Periodic2D.burgersModel
      (Reconstruction2D.directional grid topology .vanLeer) u fun traces =>
      (Fixed2D.faceArrays grid topology Periodic2D.burgersTransfer traces (Vector.ofFn Fin.elim0)).1
  | .weno =>
    CartesianWeno.integratedTransfers grid Periodic2D.burgersModel Periodic2D.burgersTransfer rule
      (CartesianWeno.faceSamples grid (scalarComponents α) valid epsilon rule u)

def advance (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0) (dt : α) (u : Values α (n * n))
    (faces : Values α (2 * (n * n))) : Values α (n * n) :=
  Fixed2D.advanceFromTransfers grid topology Periodic2D.burgersModel 1 dt u faces (Vector.ofFn Fin.elim0)

def forward (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (method : Reconstruction) (valid : α → Bool)
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (dt : α) (u : Values α (n * n)) :
    Values α (n * n) :=
  advance grid topology dt u (faceTransfers grid topology seam method valid epsilon rule u)

/-- The reference FE operator is the ordinary Cartesian Burgers FE operator in each branch. -/
theorem forward_eq_shared (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (method : Reconstruction) (valid : α → Bool)
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (dt : α) (u : Values α (n * n)) :
    forward grid topology seam method valid epsilon rule dt u =
      match method with
      | .firstOrder => Periodic2D.step grid topology seam Periodic2D.burgersModel firstOrder
          Periodic2D.burgersTransfer 1 dt u
      | .vanLeer => Periodic2D.step grid topology seam Periodic2D.burgersModel
          (Reconstruction2D.directional grid topology .vanLeer) Periodic2D.burgersTransfer 1 dt u
      | .weno => CartesianWeno.advanceFromSamples grid topology Periodic2D.burgersModel
          Periodic2D.burgersTransfer rule dt u
          (CartesianWeno.faceSamples grid (scalarComponents α) valid epsilon rule u) := by
  cases method
  · rfl
  · rfl
  · rfl

end CFDLean.Exec.FV.CartesianBurgers

import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.Euler2DRefinement
import CFDLean.Exec.RealScalar
import CFDLean.Exec.FV.Periodic2DCompatibility
import CFDLean.Exec.PeriodicBurgersRefinement

noncomputable section
namespace CFDLean.Exec.FV.Fixed2D

open scoped BigOperators
open Mesh2D (Area Values)

variable {S : Type} {n ni nb : Nat}
variable [AddCommGroup S] [Module ℝ S]

theorem advance_refines (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (model : Model ℝ (Area ℝ) S) (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
    (dt : ℝ) (u : Values S n) (inside : Values S ni) (outside : Values S nb) (i : Fin n) :
    (advanceFromTransfers records topology model 1 dt u inside outside)[i] =
      FixedMesh.step (Mesh2D.geometry records).volume dt u.get
        (FixedMesh.residual (Mesh2D.geometry records).interfaces inside.get outside.get) i := by
  rw [advance_eqGeneric records topology model hZero hAdd hSub, hScale]
  change (Vector.ofFn fun c : Fin n => u[c] -
    (dt / records.volume[c]) • (Mesh2D.scatter records inside outside)[c])[i.val] = _
  rw [Vector.getElem_ofFn]
  unfold FixedMesh.step
  rw [Mesh2D.scatter_refines records inside outside i]
  rfl

theorem advance_amount_balance (records : Mesh2D.Mesh ℝ n ni nb)
    (topology : Indexed2D.Topology ℝ n ni nb)
    (model : Model ℝ (Area ℝ) S) (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
    (positive : ∀ i : Fin n, 0 < records.volume[i])
    (dt : ℝ) (u : Values S n) (inside : Values S ni) (outside : Values S nb) :
    (∑ i : Fin n, records.volume[i] • (advanceFromTransfers records topology model 1 dt u inside outside)[i]) =
      (∑ i : Fin n, records.volume[i] • u[i]) - dt • ∑ b : Fin nb, outside[b] := by
  simp only [advance_refines records topology model hZero hAdd hSub hScale]
  exact FixedMesh.step_balance (Mesh2D.geometry records).interfaces (Mesh2D.geometry records).volume
    positive dt u.get inside.get outside.get

omit [AddCommGroup S] [Module ℝ S] in
theorem eulerStep_refines (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (γ dt : ℝ) (u : Values (Mesh2D.Euler.State ℝ) n) (ext : Values (Mesh2D.Euler.State ℝ) nb)
    (admissible : Mesh2D.Euler.State ℝ → Prop) (test : Mesh2D.Euler.State ℝ → Bool) (i : Fin n) :
    (firstOrderStep records topology (eulerModel γ abs Real.sqrt max admissible test)
      (conservedComponents ℝ 4) (eulerTransfer γ abs Real.sqrt max admissible test) 1 dt u ext).1[i] =
      FixedEuler.step γ (Mesh2D.geometry records) dt u.get ext.get i := by
  rw [eulerTransfer_eq_legacy, step_eqGeneric records topology _ rfl rfl rfl _ _ 1 dt u ext rfl (fun _ => rfl)]
  exact Mesh2D.Euler.euler_step_refines records γ dt u ext i

omit [AddCommGroup S] [Module ℝ S] in
theorem scalarStep_refines (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
    (positive : ∀ i : Fin n, 0 < records.volume[i])
    (velocity : Area ℝ) (dt : ℝ) (u : Values ℝ n) (ext : Values ℝ nb) (i : Fin n) :
    (firstOrderStep records topology (Periodic2D.advectionModel velocity)
      (scalarComponents ℝ) (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) 1 dt u ext).1[i] =
      ScalarAdvection.geometryStep (Mesh2D.areaVector velocity) (Mesh2D.geometry records) dt u.get ext.get i := by
  rw [step_eqGeneric records topology _ rfl rfl rfl _ _ 1 dt u ext rfl (fun _ => rfl)]
  exact Mesh2D.scalar_step_refines records positive velocity dt u ext i

end CFDLean.Exec.FV.Fixed2D

namespace CFDLean.Exec.FV.Periodic2D

open Mesh2D (Area Values areaVector)
open Mesh2D.PeriodicMUSCL (Mode realMesh realSeam read)
open PeriodicMesh2D (Cell cellIndex)
open Reconstruction2D (reconstruct supplied)

variable {N : Nat}

theorem generatedVertices_refine (s : ℝ) (cell : Cell N) (corner : Fin 4) :
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    ((topology.cellNodes (cellIndex N cell))[corner.val]?).map (areaVector ∘ topology.nodePosition) =
      some (PeriodicMesh2D.vertices s cell corner) := by
  fin_cases corner <;>
    simp [generatedTopology, PeriodicMesh2D.vertices, PeriodicMesh2D.vertex,
      PeriodicMesh2D.shear, PeriodicMesh2D.spacing, areaVector]

theorem advectionForwardEuler_refines (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (dt : ℝ) (u : Values ℝ (N * N)) (k : Cell N) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    read (step grid topology seam (advectionModel v) (reconstruct grid topology seam mode 1)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair v)) 1 dt u) k =
      Mesh2D.PeriodicMUSCL.refStep mode h s (areaVector v) dt (read u) k := by
  dsimp only
  rw [advectionForwardEuler_eqGeneric]
  exact Mesh2D.PeriodicMUSCL.forwardEuler_refine mode h s v dt u k

theorem burgersForwardEuler_refines (mode : Mode) (h : 2 ≤ N) (s dt : ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    read (step grid topology seam burgersModel (reconstruct grid topology seam mode 1)
      burgersTransfer 1 dt u) k =
      Mesh2D.PeriodicBurgers.refStep mode h s dt (read u) k := by
  dsimp only
  rw [burgersForwardEuler_eqGeneric]
  exact Mesh2D.PeriodicBurgers.forwardEuler_refine mode h s dt u k

theorem advectionSSP_refines (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let execute method := run grid topology seam (advectionModel v)
      (reconstruct grid topology seam mode 1) (upwind (Mesh2D.PeriodicMUSCL.dotPair v)) method 1 dt u
    let exactFE := Mesh2D.PeriodicMUSCL.refStep mode h s (areaVector v) dt
    read (execute .ssprk2) = Time.SSP.ssprk2 exactFE (read u) ∧
      read (execute .ssprk3) = Time.SSP.ssprk3 exactFE (read u) := by
  dsimp only
  constructor
  · rw [advectionSSPRK2_eqGeneric]
    exact Mesh2D.PeriodicMUSCL.ssprk2_refine mode h s v dt u
  · rw [advectionSSPRK3_eqGeneric]
    exact Mesh2D.PeriodicMUSCL.ssprk3_refine mode h s v dt u

theorem burgersSSP_refines (mode : Mode) (h : 2 ≤ N) (s dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let execute method := run grid topology seam burgersModel
      (reconstruct grid topology seam mode 1) burgersTransfer method 1 dt u
    let exactFE := Mesh2D.PeriodicBurgers.refStep mode h s dt
    read (execute .ssprk2) = Time.SSP.ssprk2 exactFE (read u) ∧
      read (execute .ssprk3) = Time.SSP.ssprk3 exactFE (read u) := by
  dsimp only
  constructor
  · rw [burgersSSPRK2_eqGeneric]
    exact Mesh2D.PeriodicBurgers.ssprk2_refine mode h s dt u
  · rw [burgersSSPRK3_eqGeneric]
    exact Mesh2D.PeriodicBurgers.ssprk3_refine mode h s dt u

theorem burgersForwardEulerWith_zero (h : 2 ≤ N) (s dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let zero := Vector.replicate (N * N) (0 : ℝ)
    step grid topology seam burgersModel (supplied grid topology seam zero.get) burgersTransfer 1 dt u =
      step grid topology seam burgersModel (reconstruct grid topology seam .first 1) burgersTransfer 1 dt u := by
  dsimp only
  rw [burgersForwardEulerWith_eqGeneric, burgersForwardEuler_eqGeneric,
    Mesh2D.PeriodicBurgers.forwardEulerWith_zero]

end CFDLean.Exec.FV.Periodic2D

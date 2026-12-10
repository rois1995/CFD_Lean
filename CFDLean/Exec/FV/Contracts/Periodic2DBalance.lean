import CFDLean.Exec.FV.Indexed2DRefinement

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Mesh2D (Area Values)
open Mesh2D.PeriodicMUSCL (Grid Mode realMesh realSeam)
open Periodic2D
open scoped BigOperators

variable {N : ℕ}

theorem periodic2d_step_balance (grid : Grid ℝ N)
    (topology : Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData ℝ N) (model : Model ℝ (Area ℝ) ℝ)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (hScale : model.scale = (· * ·)) (positive : ∀ i : Fin (N * N), 0 < grid.volume[i])
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area ℝ) ℝ) (dt : ℝ) (u : Values ℝ (N * N)) :
    let next := step grid topology seam model reconstruction transfer 1 dt u
    ∑ i : Fin (N * N), grid.volume[i] * next[i] = ∑ i : Fin (N * N), grid.volume[i] * u[i] := by
  let faces := Fixed2D.faceArrays grid topology transfer (stageTraces grid topology seam model reconstruction u)
    (Vector.ofFn Fin.elim0)
  change ∑ i : Fin (N * N), grid.volume[i] *
    (Fixed2D.advanceFromTransfers grid topology model 1 dt u faces.1 faces.2)[i] = _
  simpa only [smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero] using
    Fixed2D.advance_amount_balance grid topology model hZero hAdd hSub hScale positive dt u faces.1 faces.2

theorem generated_volume_positive (h : 2 ≤ N) (s : ℝ) (i : Fin (N * N)) :
    0 < (realMesh h s).volume[i] := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp [realMesh, Mesh2D.Periodic.generate, hn]

theorem generated_metric_closed (h : 2 ≤ N) (s : ℝ) (i : Fin (N * N)) :
    let actual := Mesh2D.geometry (realMesh h s)
    FixedMesh.residual actual.interfaces actual.interiorArea actual.boundaryArea i = 0 := by
  let c := PeriodicMesh2D.cellIndex N
  let e := PeriodicMesh2D.faceIndex N
  let g := PeriodicMesh2D.geometry h s
  let moved := g.reindex c e (Equiv.refl _)
  let actual := Mesh2D.geometry (realMesh h s)
  have face := (Mesh2D.Periodic.geometry_refines h s).2
  have tail (j) : actual.interfaces.tail j = moved.interfaces.tail j := (face j).1
  have head (j) : actual.interfaces.head j = moved.interfaces.head j := (face j).2.1
  have area (j) : actual.interiorArea j = moved.interiorArea j := (face j).2.2
  obtain ⟨k, rfl⟩ := c.surjective i
  have closure := FixedMesh.Geometry.closure_reindex g c e (Equiv.refl _) k (PeriodicMesh2D.closure h s k)
  change FixedMesh.residual actual.interfaces actual.interiorArea actual.boundaryArea (c k) = 0
  change FixedMesh.residual moved.interfaces moved.interiorArea moved.boundaryArea (c k) = 0 at closure
  simpa only [FixedMesh.residual, FixedMesh.interior, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, tail, head, area] using closure

theorem periodic2d_advection_balance (mode : Mode) (h : 2 ≤ N) (s : ℝ) (velocity : Area ℝ)
    (dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let next := step grid topology seam (advectionModel velocity) (Reconstruction2D.reconstruct grid topology seam mode 1)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) 1 dt u
    ∑ i : Fin (N * N), grid.volume[i] * next[i] = ∑ i : Fin (N * N), grid.volume[i] * u[i] :=
  periodic2d_step_balance _ _ _ _ rfl rfl rfl rfl (generated_volume_positive h s) _ _ dt u

theorem burgersTransfer_eq_dispatch {α : Type} [Scalar α] :
    burgersTransfer (α := α) = Internal.rusanovScalar2DProfile .periodicBurgers2D burgersModel
      Scalar.burgersFlux (fun area value => (area.1 + area.2) * value) := rfl

theorem periodic2d_burgers_balance (mode : Mode) (h : 2 ≤ N) (s dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let next := step grid topology seam burgersModel (Reconstruction2D.reconstruct grid topology seam mode 1)
      burgersTransfer 1 dt u
    ∑ i : Fin (N * N), grid.volume[i] * next[i] = ∑ i : Fin (N * N), grid.volume[i] * u[i] :=
  periodic2d_step_balance _ _ _ _ rfl rfl rfl rfl (generated_volume_positive h s) _ _ dt u

end CFDLean.Exec.FV.Contracts

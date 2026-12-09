import CFDLean.Exec.FV.Indexed2DRefinement

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Mesh2D (Area Values)
open Fixed2D
open Mesh2D.PeriodicMUSCL (dotPair)

variable {n ni nb : ℕ} (records : Mesh2D.Mesh ℝ n ni nb)
variable (topology : Indexed2D.Topology ℝ n ni nb) (velocity : Area ℝ) (dt : ℝ)

theorem indexed_advection_boundary (u : Values ℝ n) (ext : Values ℝ nb) (b : Fin nb) :
    let out := firstOrderStep records topology (Periodic2D.advectionModel velocity) (scalarComponents ℝ)
      (upwind (dotPair velocity)) 1 dt u ext
    let speed := dotPair velocity records.boundary[b].2
    out.2.2[b] = speed * (if 0 ≤ speed then u[records.boundary[b].1] else ext[b]) := by
  dsimp only
  rw [step_eqGeneric records topology _ rfl rfl rfl _ _ 1 dt u ext rfl (fun _ => rfl)]
  simp [Mesh2D.transfers, Fin.getElem_fin, upwind]

theorem indexed_advection_constant (k : ℝ) (i : Fin n)
    (closed : let g := Mesh2D.geometry records
              FixedMesh.residual g.interfaces g.interiorArea g.boundaryArea i = 0) :
    (firstOrderStep records topology (Periodic2D.advectionModel velocity) (scalarComponents ℝ)
      (upwind (dotPair velocity)) 1 dt (Vector.replicate n k) (Vector.replicate nb k)).1[i] = k := by
  rw [step_eqGeneric records topology _ rfl rfl rfl _ _ 1 dt _ _ rfl (fun _ => rfl)]
  change (Mesh2D.step records (· * ·) (Mesh2D.upwind velocity) dt (Vector.replicate n k)
    (Vector.replicate nb k))[i] = k
  apply (Mesh2D.step_refines records (Mesh2D.upwind velocity) dt (Vector.replicate n k) (Vector.replicate nb k) i).trans
  simp only [Mesh2D.interior_refines, Mesh2D.boundary_refines]
  simp only [Fin.getElem_fin, Vector.getElem_replicate]
  exact ScalarAdvection.constant_step
    (Mesh2D.areaVector velocity) (Mesh2D.geometry records).interfaces (Mesh2D.geometry records).interiorArea
    (Mesh2D.geometry records).boundaryArea k dt (Mesh2D.geometry records).volume i closed

end CFDLean.Exec.FV.Contracts

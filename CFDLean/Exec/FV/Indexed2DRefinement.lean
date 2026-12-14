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
  let grid := realMesh h s
  let topology := generatedTopology N (fun n => (n : ℝ)) s
  let seam := realSeam h s
  let model := advectionModel v
  let reconstruction := reconstruct grid topology seam mode 1
  let faces := Fixed2D.faceArrays grid topology (upwind (Mesh2D.PeriodicMUSCL.dotPair v))
    (stageTraces grid topology seam model reconstruction u) (Vector.ofFn Fin.elim0)
  let i := cellIndex N k
  have volume : grid.volume[i] = (PeriodicMesh2D.geometry h s).volume k := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, i] using
      (Mesh2D.Periodic.geometry_refines h s).1 (cellIndex N k)
  have noExterior : faces.2.get = (Fin.elim0 : Fin 0 → ℝ) :=
    funext fun f => f.elim0
  have residual := Mesh2D.PeriodicMUSCL.residual_refine mode h s v u k
  change FV.scatter (m := Indexed2D.mesh grid topology) model (Indexed2D.cellIndex grid topology)
    (Indexed2D.faceValues faces.1.get (Fin.elim0 : Fin 0 → ℝ)) i = _ at residual
  change (Fixed2D.advanceFromTransfers grid topology model 1 dt u faces.1 faces.2)[i] =
    Mesh2D.PeriodicMUSCL.refStep mode h s (areaVector v) dt (read u) k
  simp only [Fixed2D.advanceFromTransfers, Fin.getElem_fin, Vector.getElem_ofFn, advanceFV, fvOperator]
  change u[i] - (dt / grid.volume[i]) *
    FV.scatter (m := Indexed2D.mesh grid topology) model (Indexed2D.cellIndex grid topology)
      (Indexed2D.faceValues faces.1.get faces.2.get) i = _
  rw [noExterior, residual, volume]
  rfl

theorem burgersForwardEuler_refines (mode : Mode) (h : 2 ≤ N) (s dt : ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    read (step grid topology seam burgersModel (reconstruct grid topology seam mode 1)
      burgersTransfer 1 dt u) k =
      Mesh2D.PeriodicBurgers.refStep mode h s dt (read u) k := by
  let grid := realMesh h s
  let topology := generatedTopology N (fun n => (n : ℝ)) s
  let seam := realSeam h s
  let model := burgersModel (α := ℝ)
  let reconstruction := reconstruct grid topology seam mode 1
  let faces := Fixed2D.faceArrays grid topology burgersTransfer
    (stageTraces grid topology seam model reconstruction u) (Vector.ofFn Fin.elim0)
  let i := cellIndex N k
  have volume : grid.volume[i] = (PeriodicMesh2D.geometry h s).volume k := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, i] using
      (Mesh2D.Periodic.geometry_refines h s).1 (cellIndex N k)
  have noExterior : faces.2.get = (Fin.elim0 : Fin 0 → ℝ) :=
    funext fun f => f.elim0
  have residual := Mesh2D.PeriodicBurgers.residual_refine mode h s u k
  change FV.scatter (m := Indexed2D.mesh grid topology) model (Indexed2D.cellIndex grid topology)
    (Indexed2D.faceValues faces.1.get (Fin.elim0 : Fin 0 → ℝ)) i = _ at residual
  change (Fixed2D.advanceFromTransfers grid topology model 1 dt u faces.1 faces.2)[i] =
    Mesh2D.PeriodicBurgers.refStep mode h s dt (read u) k
  simp only [Fixed2D.advanceFromTransfers, Fin.getElem_fin, Vector.getElem_ofFn, advanceFV, fvOperator]
  change u[i] - (dt / grid.volume[i]) *
    FV.scatter (m := Indexed2D.mesh grid topology) model (Indexed2D.cellIndex grid topology)
      (Indexed2D.faceValues faces.1.get faces.2.get) i = _
  rw [noExterior, residual, volume]
  rfl

private theorem read_autonomous_ssp (grid : Mesh2D.PeriodicMUSCL.Grid ℝ N)
    (topology : Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (model : Model ℝ (Area ℝ) ℝ) (add : model.add = (· + ·)) (scale : model.scale = (· * ·))
    (step : Values ℝ (N * N) → Values ℝ (N * N)) (reference : (Cell N → ℝ) → Cell N → ℝ)
    (refines : ∀ w, read (step w) = reference (read w)) (u : Values ℝ (N * N)) :
    let mix := fun a (l : Values ℝ (N * N)) b (r : Values ℝ (N * N)) =>
      Vector.ofFn (FV.blend (m := Indexed2D.mesh grid topology) model a l.get b r.get)
    read (FV1D.Compatibility.runLegacySchedule .ssprk2 step mix u) = Time.SSP.ssprk2 reference (read u) ∧
      read (FV1D.Compatibility.runLegacySchedule .ssprk3 step mix u) = Time.SSP.ssprk3 reference (read u) := by
  intro mix
  have mixReading (a b : ℝ) (p q : Values ℝ (N * N)) :
      read (mix a p b q) = a • read p + b • read q := by
    funext k
    let i := cellIndex N k
    change (mix a p b q)[i.val] = a * p[i.val] + b * q[i.val]
    simp only [mix, Vector.getElem_ofFn, FV.blend, add, scale]
    rfl
  constructor
  · change read (mix Scalar.half u Scalar.half (step (step u))) = _
    simp only [mixReading, refines, Time.SSP.ssprk2, Scalar.half]
  · change read (mix Scalar.third u Scalar.twoThirds
      (step (mix Scalar.threeQuarters u Scalar.quarter (step (step u))))) = _
    simp only [mixReading, refines, Time.SSP.ssprk3, Scalar.third, Scalar.twoThirds, Scalar.threeQuarters, Scalar.quarter]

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
  exact read_autonomous_ssp _ _ (advectionModel v) rfl rfl _ _
    (fun w => funext (advectionForwardEuler_refines mode h s v dt w)) u

theorem advectionSSP_invariants (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (dt K : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let execute method := run grid topology seam (advectionModel v)
      (reconstruct grid topology seam mode 1) (upwind (Mesh2D.PeriodicMUSCL.dotPair v)) method 1 dt
    let constant := Vector.replicate (N * N) K
    let integral := Mesh2D.PeriodicMUSCL.amount h s
    (read (execute .ssprk2 constant) = (fun _ => K) ∧
      integral (read (execute .ssprk2 u)) = integral (read u)) ∧
    (read (execute .ssprk3 constant) = (fun _ => K) ∧
      integral (read (execute .ssprk3 u)) = integral (read u)) := by
  dsimp only
  have hconstant : read (Vector.replicate (N * N) K) = fun _ => K := by
    funext k
    change (Vector.replicate (N * N) K)[(cellIndex N k).val] = K
    exact Vector.getElem_replicate (cellIndex N k).isLt
  have constantStages := advectionSSP_refines mode h s v dt (Vector.replicate (N * N) K)
  have fieldStages := advectionSSP_refines mode h s v dt u
  rw [constantStages.1, constantStages.2, fieldStages.1, fieldStages.2, hconstant]
  exact Mesh2D.PeriodicMUSCL.refStep_ssp_invariants mode h s (areaVector v) dt K (read u)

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
  exact read_autonomous_ssp _ _ burgersModel rfl rfl _ _
    (fun w => funext (burgersForwardEuler_refines mode h s dt w)) u

/-- A supplied reconstruction factor is used at every Forward Euler stage of either tableau. -/
theorem burgersSSPWith_refines (h : 2 ≤ N) (s dt : ℝ)
    (factors u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let reconstruction := supplied grid topology seam factors.get
    let spatial := step grid topology seam burgersModel reconstruction burgersTransfer 1 dt
    let execute method := run grid topology seam burgersModel reconstruction burgersTransfer method 1 dt u
    let spatialOnCells (field : Cell N → ℝ) :=
      read (spatial (Vector.ofFn (field ∘ (cellIndex N).symm)))
    read (execute .ssprk2) = Time.SSP.ssprk2 spatialOnCells (read u) ∧
      read (execute .ssprk3) = Time.SSP.ssprk3 spatialOnCells (read u) := by
  dsimp only
  apply read_autonomous_ssp _ _ burgersModel rfl rfl
  intro field
  have indexed : Vector.ofFn (read field ∘ (cellIndex N).symm) = field := by
    apply Vector.ext
    intro i hi
    let j : Fin (N * N) := ⟨i, hi⟩
    change (Vector.ofFn (read field ∘ (cellIndex N).symm))[j.val] = field[j.val]
    rw [Vector.getElem_ofFn]
    change field.get (cellIndex N ((cellIndex N).symm j)) = field.get j
    exact congrArg field.get ((cellIndex N).apply_symm_apply j)
  rw [indexed]

theorem burgersForwardEulerWith_zero (h : 2 ≤ N) (s dt : ℝ) (u : Values ℝ (N * N)) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let zero := Vector.replicate (N * N) (0 : ℝ)
    step grid topology seam burgersModel (supplied grid topology seam zero.get) burgersTransfer 1 dt u =
      step grid topology seam burgersModel (reconstruct grid topology seam .first 1) burgersTransfer 1 dt u := by
  dsimp only
  have factors : (Vector.replicate (N * N) (0 : ℝ)).get = fun _ => 0 := by
    funext k
    change (Vector.replicate (N * N) (0 : ℝ))[k.val] = 0
    exact Vector.getElem_replicate k.isLt
  rw [factors, Reconstruction2D.supplied_zero _ _ _ (1 : ℝ) zero_mul add_zero]

theorem burgersSSPWith_zero (h : 2 ≤ N) (s dt : ℝ) (u : Values ℝ (N * N))
    (method : FV1D.TimeIntegrator) :
    let grid := realMesh h s
    let topology := generatedTopology N (fun n => (n : ℝ)) s
    let seam := realSeam h s
    let zero := Vector.replicate (N * N) (0 : ℝ)
    run grid topology seam burgersModel (supplied grid topology seam zero.get) burgersTransfer method 1 dt u =
      run grid topology seam burgersModel (reconstruct grid topology seam .first 1) burgersTransfer method 1 dt u := by
  dsimp only
  unfold run
  rw [funext (burgersForwardEulerWith_zero h s dt)]

end CFDLean.Exec.FV.Periodic2D

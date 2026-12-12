import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import CFDLean.Exec.FV.Indexed2DRefinement

/-! Compile these transports at the exact pre-retirement tree.
All hypotheses and independent real references are inherited from the archived theorems.
The shared-side types are compared with the separately compiled active library. -/

noncomputable section

open Lean Elab Command

namespace CFDLean.Exec.Mesh2D

private theorem readValues_eq_get {α : Type} {n : Nat} (u : Values α n) :
    (fun j : Fin n => u[j]) = u.get := by
  funext j
  rfl

private theorem stageTraces_eq_lift {α : Type} [Scalar α] {N : Nat}
    (g : PeriodicMUSCL.Grid α N) (t : FV.Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData α N) (model : FV.Model α (Area α) α)
    (reconstruct : FV.ScalarReconstruction (FV.Indexed2D.mesh g t)) (u : Values α (N * N)) :
    FV.Periodic2D.stageTraces g t z model reconstruct u =
      FV.lift (m := FV.Indexed2D.mesh g t) model (FV.scalarComponents α) reconstruct
        (FV.Reconstruction2D.stencilCells z) (FV.Indexed2D.cellIndex g t)
        (FV.Indexed2D.incidenceIndex g t) (fun j => u[j]) := by
  simp only [FV.Periodic2D.stageTraces, FV.lift, FV.liftWithComponents,
    FV.liftCells_eq_withComponents_const, readValues_eq_get]

private theorem sharedScatter_eq_archive {N : Nat} (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (model : FV.Model ℝ (Area ℝ) ℝ)
    (zero : model.zero = 0) (add : model.add = (· + ·)) (sub : model.sub = (· - ·))
    (inside : Values ℝ (2 * (N * N))) (cell : Fin (N * N)) :
    FV.scatter (m := FV.Indexed2D.mesh g t) model (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → ℝ)) cell =
        (Mesh2D.scatter g inside (Vector.ofFn Fin.elim0))[cell] := by
  let m := FV.Indexed2D.mesh g t
  let index := FV.Indexed2D.cellIndex g t
  let exterior : Values ℝ 0 := Vector.ofFn Fin.elim0
  let flux := FV.Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → ℝ)
  have arrays :
      (FV.scatterSlots (m := m) model index flux).toArray =
        (Mesh2D.scatter g inside exterior).toArray := by
    refine Eq.trans ?_ (FV.Indexed2D.scatter_eqGeneric g t model zero add sub inside exterior)
    congr 2
    funext face
    cases face with
    | inl f => rfl
    | inr f => exact f.elim0
  change FV.scatter (m := m) model index flux cell = (Mesh2D.scatter g inside exterior)[cell]
  change (FV.scatterSlots (m := m) model index flux).toArray[cell.val]'(by simp [m]) = _
  exact getElem_congr_coll arrays

namespace PeriodicMUSCL

variable {N : Nat}

private theorem sharedInside_eq_archive (g : Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (mode : Mode) (v : Area ℝ) (u : Values ℝ (N * N)) :
    (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1 =
      transfers mode 1 g z v u := by
  rw [show (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1 =
      Vector.ofFn (fun f =>
        let pair := (traces mode 1 g z u)[f]
        FV.upwind (dotPair v) g.interior[f].area pair.1 pair.2)
    from FV.Periodic2D.transfers_eqGeneric g t z (FV.Periodic2D.advectionModel v)
      rfl rfl (FV.upwind (dotPair v)) mode 1 u]
  cases mode
  case first =>
    simp only [transfers, Mesh2D.transfers, Vector.eq_empty]
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, traces, Fin.getElem_fin]
    rfl
  case musclNone => rfl
  case musclBJ => rfl

theorem rawGradients_refine_archiveTransport (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    areaVector (FV.Reconstruction2D.rawGradient (realSeam h s) u.get (PeriodicMesh2D.cellIndex N k)) =
      PeriodicScalarMUSCL.rawGradient h s (read u) k := by
  simpa only [FV.Reconstruction2D.rawGradients_eqGeneric, readValues_eq_get] using rawGradients_refine h s u k

theorem factors_refine_archiveTransport (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    let i := PeriodicMesh2D.cellIndex N k
    FV.Reconstruction2D.barthJespersen 1 (realSeam h s) u.get i
      (FV.Reconstruction2D.rawGradient (realSeam h s) u.get i) =
      PeriodicScalarMUSCL.factor h s (read u) k := by
  simpa only [FV.Reconstruction2D.factors_eqGeneric, readValues_eq_get] using factors_refine h s u k

theorem traces_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : PeriodicMesh2D.Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (.inl (PeriodicMesh2D.faceIndex N f)) =
      refTraces mode h s (read u) f := by
  dsimp only
  rw [stageTraces_eq_lift, FV.Reconstruction2D.traces_eqGeneric (realMesh h s)
    (FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s) (realSeam h s) mode 1
    (FV.Periodic2D.advectionModel v) rfl rfl u (PeriodicMesh2D.faceIndex N f)]
  exact traces_refine mode h s u f

theorem transfers_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : PeriodicMesh2D.Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let fs := (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1
    fs[PeriodicMesh2D.faceIndex N f] = refFlux mode h s (areaVector v) (read u) f := by
  dsimp only
  rw [sharedInside_eq_archive]
  exact transfers_refine mode h s v u f

theorem residual_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let M := FV.Periodic2D.advectionModel v
    let fs := (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z mode 1) u)
      (Vector.ofFn Fin.elim0)).1
    FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)) (PeriodicMesh2D.cellIndex N k) =
        refResidual mode h s (areaVector v) (read u) k := by
  dsimp only
  rw [sharedScatter_eq_archive _ _ _ rfl rfl rfl, sharedInside_eq_archive]
  exact residual_refine mode h s v u k

end PeriodicMUSCL

namespace PeriodicBurgers

open PeriodicMUSCL (Mode realMesh realSeam refTraces)
open PeriodicMesh2D (Cell Face cellIndex faceIndex)

variable {N : Nat}

private theorem sharedInside_eq_archive (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (mode : Mode) (u : Values ℝ (N * N)) :
    (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1 =
      transfers mode 1 g z u := by
  rw [show (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1 =
      Vector.ofFn (fun f =>
        let pair := (PeriodicMUSCL.traces mode 1 g z u)[f]
        FV.Periodic2D.burgersTransfer g.interior[f].area pair.1 pair.2)
    from FV.Periodic2D.transfers_eqGeneric g t z FV.Periodic2D.burgersModel
      rfl rfl FV.Periodic2D.burgersTransfer mode 1 u]
  rfl

private theorem sharedInside_zero_eq_archive (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u) (Vector.ofFn Fin.elim0)).1 =
      transfersWith g z (Vector.replicate (N * N) 0) u := by
  let factors := Vector.replicate (N * N) (0 : ℝ)
  have readFactors : (fun _ : Fin (N * N) => (0 : ℝ)) = factors.get := by
    funext j
    simp [factors, Vector.get]
  rw [readFactors]
  exact FV.Periodic2D.burgersTransfersWith_eqGeneric g t z factors u

theorem flux_refines_archiveTransport (a : Area ℝ) (l r : ℝ) :
    FV.Instances.burgersDiagonalTransfer a l r = realFlux (areaVector a) l r := by
  exact flux_refines a l r

theorem traces_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (f : Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (.inl (faceIndex N f)) =
      refTraces mode h s (PeriodicMUSCL.read u) f := by
  dsimp only
  rw [stageTraces_eq_lift, FV.Reconstruction2D.traces_eqGeneric (realMesh h s)
    (FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s) (realSeam h s) mode 1
    FV.Periodic2D.burgersModel rfl rfl u (faceIndex N f)]
  exact traces_refine mode h s u f

theorem transfers_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let fs := (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1
    fs[faceIndex N f] = refTransfer mode h s (PeriodicMUSCL.read u) f := by
  dsimp only
  rw [sharedInside_eq_archive]
  exact transfers_refine mode h s u f

theorem residual_refine_archiveTransport (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let fs := (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u)
      (Vector.ofFn Fin.elim0)).1
    FV.scatter (m := FV.Indexed2D.mesh g t) FV.Periodic2D.burgersModel
      (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)) (cellIndex N k) =
        refResidual mode h s (PeriodicMUSCL.read u) k := by
  dsimp only
  rw [sharedScatter_eq_archive _ _ _ rfl rfl rfl, sharedInside_eq_archive]
  exact residual_refine mode h s u k

theorem tracesWith_zero_archiveTransport (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    (Vector.ofFn fun f =>
      FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
        (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
          (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u) (.inl f)) =
      Vector.ofFn fun f =>
        FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
          (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
            (FV.Reconstruction2D.reconstruct g t z .first 1) u) (.inl f) := by
  apply Vector.ext
  intro i hi
  let f : Fin (2 * (N * N)) := ⟨i, hi⟩
  let factors := Vector.replicate (N * N) (0 : ℝ)
  have readFactors : (fun _ : Fin (N * N) => (0 : ℝ)) = factors.get := by
    funext j
    simp [factors, Vector.get]
  simp only [Vector.getElem_ofFn]
  rw [readFactors, FV.Periodic2D.tracesWith_eqGeneric g t z FV.Periodic2D.burgersModel
    rfl rfl factors u f, stageTraces_eq_lift, FV.Reconstruction2D.traces_eqGeneric g t z .first 1
      FV.Periodic2D.burgersModel rfl rfl u f]
  exact congrArg (fun (traces : Values (ℝ × ℝ) (2 * (N * N))) => traces[f])
    (tracesWith_zero g z u)

theorem transfersWith_zero_archiveTransport (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u) (Vector.ofFn Fin.elim0)).1 =
      (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
        (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
          (FV.Reconstruction2D.reconstruct g t z .first 1) u) (Vector.ofFn Fin.elim0)).1 := by
  rw [sharedInside_zero_eq_archive, sharedInside_eq_archive]
  exact transfersWith_zero g z u

theorem residualWith_zero_archiveTransport (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    FV.scatter (m := FV.Indexed2D.mesh g t) FV.Periodic2D.burgersModel (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues
        ((FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
          (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
            (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u) (Vector.ofFn Fin.elim0)).1.get)
        (Fin.elim0 : Fin 0 → ℝ)) =
      FV.scatter (m := FV.Indexed2D.mesh g t) FV.Periodic2D.burgersModel (FV.Indexed2D.cellIndex g t)
        (FV.Indexed2D.faceValues
          ((FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
            (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
              (FV.Reconstruction2D.reconstruct g t z .first 1) u) (Vector.ofFn Fin.elim0)).1.get)
          (Fin.elim0 : Fin 0 → ℝ)) := by
  funext cell
  rw [sharedScatter_eq_archive _ _ _ rfl rfl rfl, sharedScatter_eq_archive _ _ _ rfl rfl rfl,
    sharedInside_zero_eq_archive, sharedInside_eq_archive]
  exact congrArg (fun (sums : Values ℝ (N * N)) => sums[cell]) (residualWith_zero g z u)

end PeriodicBurgers
end CFDLean.Exec.Mesh2D

private def printType (type : Expr) (explicitArgs : Bool) : CommandElabM String :=
  liftTermElabM <| withOptions (fun opts =>
    let opts := (opts.setBool `pp.notation false).setBool `pp.coercions false
    if explicitArgs then (opts.setBool `pp.explicit true).setBool `pp.fullNames true else opts) do
    return toString (← PrettyPrinter.ppExpr type)

run_cmd do
  let env ← getEnv
  for archived in [
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.tracesWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero] do
    let bridge := archived.getPrefix.str (archived.getString! ++ "_archiveTransport")
    let some (.thmInfo info) := env.find? bridge
      | throwError "Missing kernel-checked periodic reconstruction transport {bridge}"
    unless info.value.getUsedConstants.contains archived do
      throwError "Periodic reconstruction transport does not use archived theorem {archived}"
    let axioms ← collectAxioms bridge
    let record := Json.mkObj [
      ("name", toJson archived.toString),
      ("transport", toJson bridge.toString),
      ("raw_type", toJson (← printType info.type false)),
      ("instance_type", toJson (← printType info.type true)),
      ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString))]
    logInfo ("C3_PERIODIC_RECONSTRUCTION " ++ record.compress)

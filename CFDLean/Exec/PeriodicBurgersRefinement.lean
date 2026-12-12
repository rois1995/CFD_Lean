import CFDLean.Exec.PeriodicBurgers
import CFDLean.Exec.PeriodicMUSCLRefinement
import CFDLean.Physics.Burgers.Flux

/-! Exact-real conservation, constants and refinement on the generated periodic mesh. -/
noncomputable section
namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open PeriodicMUSCL (Mode realMesh realSeam refTraces amount)
open PeriodicMesh2D (Cell Face cellIndex faceIndex)
open CFDLean.FixedMesh.Reconstruction
open scoped BigOperators

variable {N : ℕ}

def realFlux (S : CFDLean.Vector 2) (l r : ℝ) : ℝ :=
  let σ := S 0 + S 1
  σ * ((Burgers.physicalFlux l + Burgers.physicalFlux r) / 2) -
    (|σ| * max |l| |r| / 2) * (r - l)

def refTransfer (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) (f : Face N) : ℝ :=
  let (l, r) := refTraces mode h s u f
  realFlux ((PeriodicMesh2D.geometry h s).interiorArea f) l r

def refResidual (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) : Cell N → ℝ :=
  FixedMesh.residual (PeriodicMesh2D.geometry h s).interfaces (refTransfer mode h s u) Fin.elim0

def refStep (mode : Mode) (h : 2 ≤ N) (s dt : ℝ) (u : Cell N → ℝ) : Cell N → ℝ :=
  FixedMesh.step (PeriodicMesh2D.geometry h s).volume dt u (refResidual mode h s u)

theorem flux_refines (a : Area ℝ) (l r : ℝ) :
    FV.Instances.burgersDiagonalTransfer a l r = realFlux (areaVector a) l r := by
  rw [FV.Instances.burgersDiagonalTransfer_apply]
  simp [realFlux, Scalar.burgersFlux, Scalar.two, Scalar.abs, Scalar.max,
    Burgers.physicalFlux, areaVector, pow_two]

theorem traces_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (f : Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (.inl (faceIndex N f)) =
      refTraces mode h s (PeriodicMUSCL.read u) f := by
  let g := realMesh h s
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let z := realSeam h s
  let m := FV.Indexed2D.mesh g t
  let r := FV.Reconstruction2D.reconstruct g t z mode 1
  let M := FV.Periodic2D.burgersModel (α := ℝ)
  let A := FV.Periodic2D.advectionModel (0, 0)
  have readTrace (model : FV.Model ℝ (Area ℝ) ℝ) (hMap : model.variableMap = none)
      (hValid : model.testAdmissible = fun _ => true) (i : m.Incidence) :
      FV.Periodic2D.stageTraces g t z model r u i = r u.get (m.incidentCell i) i :=
    FV.lift_scalar (m := m) model r (FV.Reconstruction2D.stencilCells z)
      (FV.Indexed2D.cellIndex g t) (FV.Indexed2D.incidenceIndex g t) u.get i hMap hValid
  have traces :
      FV.Periodic2D.stageTraces g t z M r u = FV.Periodic2D.stageTraces g t z A r u :=
    funext fun i => (readTrace M rfl rfl i).trans (readTrace A rfl rfl i).symm
  dsimp only
  rw [traces]
  exact PeriodicMUSCL.traces_refine mode h s (0, 0) u f

theorem transfers_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (f : Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let fs := (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1
    fs[faceIndex N f] = refTransfer mode h s (PeriodicMUSCL.read u) f := by
  let g := realMesh h s
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let z := realSeam h s
  let j := faceIndex N f
  let selected := FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
    (FV.Reconstruction2D.reconstruct g t z mode 1) u
  let pair := FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag)
    () selected (.inl j)
  have both : pair = _ := traces_refine mode h s u f
  have areaEq : areaVector g.interior[j].area = (PeriodicMesh2D.geometry h s).interiorArea f := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, j] using
      ((Periodic.geometry_refines h s).2 j).2.2
  simp only [FV.Fixed2D.faceArrays, Fin.getElem_fin, Vector.getElem_ofFn]
  change FV.Instances.burgersDiagonalTransfer g.interior[j].area pair.1 pair.2 = _
  rw [both, flux_refines, areaEq] <;> rfl

private theorem interfaces_refine (h : 2 ≤ N) (s : ℝ) :
    (Mesh2D.geometry (realMesh h s)).interfaces =
      (PeriodicMesh2D.geometry h s).interfaces.reindex (cellIndex N) (faceIndex N) (Equiv.refl _) := by
  have geo := (Periodic.geometry_refines h s).2
  let G := (Mesh2D.geometry (realMesh h s)).interfaces
  let H := (PeriodicMesh2D.geometry h s).interfaces.reindex (cellIndex N) (faceIndex N) (Equiv.refl _)
  have tail : G.tail = H.tail := funext fun f => (geo f).1
  have head : G.head = H.head := funext fun f => (geo f).2.1
  have owner : G.owner = H.owner := funext fun f => f.elim0
  change G = H
  cases hg : G
  cases hh : H
  rw [hg, hh] at tail head owner
  simpa only [Assembly.Interfaces.mk.injEq] using And.intro tail (And.intro head owner)

theorem residual_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (u : Values ℝ (N * N)) (k : Cell N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let M := FV.Periodic2D.burgersModel
    let fs := (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z mode 1) u)
      (Vector.ofFn Fin.elim0)).1
    FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)) (cellIndex N k) =
        refResidual mode h s (PeriodicMUSCL.read u) k := by
  let g := realMesh h s
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let z := realSeam h s
  let M := FV.Periodic2D.burgersModel
  let fs := (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
    (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z mode 1) u)
    (Vector.ofFn Fin.elim0)).1
  let boundary : Values ℝ 0 := Vector.ofFn Fin.elim0
  let c := cellIndex N
  let e := faceIndex N
  let i := c k
  let value := FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)
  have byFace : value = (fun | Sum.inl f => fs[f] | Sum.inr f => boundary[f]) := by
    funext f
    cases f with
    | inl f => rfl
    | inr f => exact f.elim0
  have indexed :
      FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t) value i =
        (Mesh2D.scatter g fs boundary)[i] := by
    rw [byFace]
    change (FV.scatterSlots (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (fun | Sum.inl f => fs[f] | Sum.inr f => boundary[f])).toArray[i.val]'(by simp [FV.Indexed2D.mesh]) = _
    apply getElem_congr_coll
    exact FV.Indexed2D.scatter_eqGeneric g t M rfl rfl rfl fs boundary
  change FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t) value i = _
  rw [indexed, Mesh2D.scatter_refines, interfaces_refine h s]
  have interior : (fun j => fs[j]) = refTransfer mode h s (PeriodicMUSCL.read u) ∘ e.symm := by
    funext j
    obtain ⟨f, rfl⟩ := e.surjective j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      transfers_refine mode h s u f
  rw [interior]
  have empty : (fun j => boundary[j]) =
      (Fin.elim0 : Fin 0 → ℝ) ∘ (Equiv.refl (Fin 0)).symm := funext fun j => j.elim0
  rw [empty]
  exact FixedMesh.residual_reindex c e (Equiv.refl _) (PeriodicMesh2D.geometry h s).interfaces
    (refTransfer mode h s (PeriodicMUSCL.read u)) Fin.elim0 k

theorem residual_balance (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) :
    ∑ k, refResidual mode h s u k = 0 :=
  FixedMesh.closed_balance _ _ _

theorem step_balance (mode : Mode) (h : 2 ≤ N) (s dt : ℝ) (u : Cell N → ℝ) :
    amount h s (refStep mode h s dt u) = amount h s u :=
  FixedMesh.step_closed _ _ (fun k => (PeriodicMesh2D.volume_geometry h s k).2.2.2) dt u _ Fin.elim0

theorem ssp_balance (mode : Mode) (h : 2 ≤ N) (s dt : ℝ) (u : Cell N → ℝ) :
    amount h s (Time.SSP.ssprk2 (refStep mode h s dt) u) = amount h s u ∧
    amount h s (Time.SSP.ssprk3 (refStep mode h s dt) u) = amount h s u :=
  ⟨Time.SSP.ssprk2_linear _ _ (step_balance mode h s dt) u,
   Time.SSP.ssprk3_linear _ _ (step_balance mode h s dt) u⟩

theorem traces_constant (mode : Mode) (h : 2 ≤ N) (s K : ℝ) (f : Face N) :
    refTraces mode h s (fun _ => K) f = (K, K) := by
  unfold refTraces ScalarMUSCL.tracesWithFactor
  rw [PeriodicScalarMUSCL.rawGradient_constant]
  exact interiorTracesAt_zero _ _ _ _ _ (smul_zero ..) (smul_zero ..)

theorem residual_constant (mode : Mode) (h : 2 ≤ N) (s K : ℝ) (k : Cell N) :
    refResidual mode h s (fun _ => K) k = 0 := by
  let G := PeriodicMesh2D.geometry h s
  let L : CFDLean.Vector 2 →ₗ[ℝ] ℝ :=
    { toFun := fun S => (S 0 + S 1) * Burgers.physicalFlux K
      map_add' := by intro x y; simp [Pi.add_apply]; ring
      map_smul' := by intro x y; simp [Pi.smul_apply, smul_eq_mul]; ring }
  apply FixedMesh.constant_residual G.interfaces L G.interiorArea G.boundaryArea
    (refTransfer mode h s (fun _ => K)) Fin.elim0
  · intro f
    simp [refTransfer, traces_constant, realFlux, L, G]
  · intro b
    exact b.elim0
  · exact PeriodicMesh2D.closure h s k

theorem step_constant (mode : Mode) (h : 2 ≤ N) (s dt K : ℝ) :
    refStep mode h s dt (fun _ => K) = (fun _ => K) := by
  funext k
  exact FixedMesh.step_zero_residual _ _ _ _ _ (residual_constant mode h s K k)

theorem ssp_constant (mode : Mode) (h : 2 ≤ N) (s dt K : ℝ) :
    Time.SSP.ssprk2 (refStep mode h s dt) (fun _ => K) = (fun _ => K) ∧
    Time.SSP.ssprk3 (refStep mode h s dt) (fun _ => K) = (fun _ => K) :=
  ⟨Time.SSP.ssprk2_fixed _ _ (step_constant mode h s dt K),
   Time.SSP.ssprk3_fixed _ _ (step_constant mode h s dt K)⟩

theorem tracesWith_zero (g : PeriodicMUSCL.Grid ℝ N)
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
  rw [FV.Reconstruction2D.supplied_zero g t z 1 zero_mul add_zero]

theorem transfersWith_zero (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
      (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
        (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u) (Vector.ofFn Fin.elim0)).1 =
      (FV.Fixed2D.faceArrays g t FV.Periodic2D.burgersTransfer
        (FV.Periodic2D.stageTraces g t z FV.Periodic2D.burgersModel
          (FV.Reconstruction2D.reconstruct g t z .first 1) u) (Vector.ofFn Fin.elim0)).1 := by
  rw [FV.Reconstruction2D.supplied_zero g t z 1 zero_mul add_zero]

theorem residualWith_zero (g : PeriodicMUSCL.Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (z : Periodic.SeamData ℝ N) (u : Values ℝ (N * N)) :
    let M := FV.Periodic2D.burgersModel
    let F := FV.Periodic2D.burgersTransfer
    let before := (FV.Fixed2D.faceArrays g t F
      (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.supplied g t z (fun _ => 0)) u)
      (Vector.ofFn Fin.elim0)).1
    let first := (FV.Fixed2D.faceArrays g t F
      (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z .first 1) u)
      (Vector.ofFn Fin.elim0)).1
    FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues before.get (Fin.elim0 : Fin 0 → ℝ)) =
    FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues first.get (Fin.elim0 : Fin 0 → ℝ)) := by
  dsimp only
  rw [FV.Reconstruction2D.supplied_zero g t z 1 zero_mul add_zero]

section Relabel

variable {C I : Type*}

def movedTraces (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (v : C → ℝ) : I → ℝ × ℝ :=
  let G := (PeriodicMesh2D.geometry h s).reindex c e (Equiv.refl _)
  let g := fun k => gradientAt (reindexStencil PeriodicMesh2D.sampleLabels c)
    (PeriodicMesh2D.displacements s ∘ c.symm) v k (PeriodicMesh2D.displacement_det_ne h s (c.symm k))
  let φ := match mode with
    | .first => fun _ => 0
    | .musclNone => fun _ => 1
    | .musclBJ => ScalarMUSCL.factorAt v g (ScalarMUSCL.reindexInc (PeriodicScalarMUSCL.incidences s) c)
  ScalarMUSCL.tracesWithFactor G v g φ (PeriodicMesh2D.faceOffsets s ∘ e.symm)

def movedTransfer (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (v : C → ℝ) (f : I) : ℝ :=
  let (l, r) := movedTraces mode h s c e v f
  realFlux ((PeriodicMesh2D.geometry h s).interiorArea (e.symm f)) l r

theorem traces_reindex (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (u : Cell N → ℝ) (f : Face N) :
    movedTraces mode h s c e (u ∘ c.symm) (e f) = refTraces mode h s u f := by
  let g := PeriodicScalarMUSCL.rawGradient h s u
  let g' := fun k => gradientAt (reindexStencil PeriodicMesh2D.sampleLabels c)
    (PeriodicMesh2D.displacements s ∘ c.symm) (u ∘ c.symm) k
      (PeriodicMesh2D.displacement_det_ne h s (c.symm k))
  have hg (k : Cell N) : g' (c k) = g k :=
    gradientAt_reindex _ _ u c k (PeriodicMesh2D.displacement_det_ne h s k)
  have hg' : g' = g ∘ c.symm := by
    funext j
    obtain ⟨k, rfl⟩ := c.surjective j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hg k
  let fs := match mode with
    | .first => fun _ : C => (0 : ℝ)
    | .musclNone => fun _ => 1
    | .musclBJ => ScalarMUSCL.factorAt (u ∘ c.symm) g'
        (ScalarMUSCL.reindexInc (PeriodicScalarMUSCL.incidences s) c)
  have hf (k : Cell N) : fs (c k) = PeriodicMUSCL.refFactor mode h s u k := by
    cases mode
    · rfl
    · rfl
    · change ScalarMUSCL.factorAt (u ∘ c.symm) g' _ (c k) =
        ScalarMUSCL.factorAt u g (PeriodicScalarMUSCL.incidences s) k
      rw [hg']
      exact ScalarMUSCL.factorAt_reindex u g (PeriodicScalarMUSCL.incidences s) c k
  have scaled : (fun j => fs j • g' j) =
      (fun k => PeriodicMUSCL.refFactor mode h s u k • g k) ∘ c.symm := by
    funext j
    obtain ⟨k, rfl⟩ := c.surjective j
    simp [hf k, hg k]
  unfold movedTraces refTraces ScalarMUSCL.tracesWithFactor
  change interiorTracesAt _ _ (fun j => fs j • g' j) _ _ = _
  rw [scaled]
  exact interiorTracesAt_reindex _ _ _ _ c e (Equiv.refl _) f

theorem transfers_reindex (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (u : Cell N → ℝ) (f : Face N) :
    movedTransfer mode h s c e (u ∘ c.symm) (e f) = refTransfer mode h s u f := by
  simp [movedTransfer, refTransfer, traces_reindex]

variable [DecidableEq C] [Fintype I]

def movedResidual (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (v : C → ℝ) : C → ℝ :=
  FixedMesh.residual ((PeriodicMesh2D.geometry h s).reindex c e (Equiv.refl _)).interfaces
    (movedTransfer mode h s c e v) Fin.elim0

def movedStep (mode : Mode) (h : 2 ≤ N) (s dt : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (v : C → ℝ) : C → ℝ :=
  FixedMesh.step ((PeriodicMesh2D.geometry h s).reindex c e (Equiv.refl _)).volume dt v
    (movedResidual mode h s c e v)

theorem residual_reindex (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (u : Cell N → ℝ) (k : Cell N) :
    movedResidual mode h s c e (u ∘ c.symm) (c k) = refResidual mode h s u k := by
  have hf : movedTransfer mode h s c e (u ∘ c.symm) = refTransfer mode h s u ∘ e.symm := by
    funext f
    obtain ⟨j, rfl⟩ := e.surjective f
    simpa using transfers_reindex mode h s c e u j
  unfold movedResidual
  rw [hf]
  exact FixedMesh.residual_reindex c e (Equiv.refl _) (PeriodicMesh2D.geometry h s).interfaces
    (refTransfer mode h s u) Fin.elim0 k

theorem step_reindex (mode : Mode) (h : 2 ≤ N) (s dt : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (u : Cell N → ℝ) :
    movedStep mode h s dt c e (u ∘ c.symm) = refStep mode h s dt u ∘ c.symm := by
  funext j
  obtain ⟨k, rfl⟩ := c.surjective j
  simp [movedStep, refStep, FixedMesh.step, FixedMesh.Geometry.reindex, residual_reindex]

theorem ssp_reindex (mode : Mode) (h : 2 ≤ N) (s dt : ℝ)
    (c : Cell N ≃ C) (e : Face N ≃ I) (u : Cell N → ℝ) :
    Time.SSP.ssprk2 (movedStep mode h s dt c e) (u ∘ c.symm) =
      Time.SSP.ssprk2 (refStep mode h s dt) u ∘ c.symm ∧
    Time.SSP.ssprk3 (movedStep mode h s dt c e) (u ∘ c.symm) =
      Time.SSP.ssprk3 (refStep mode h s dt) u ∘ c.symm := by
  have blend (a b : ℝ) (x y : Cell N → ℝ) :
      a • (x ∘ c.symm) + b • (y ∘ c.symm) = (a • x + b • y) ∘ c.symm := rfl
  simp only [Time.SSP.ssprk2, Time.SSP.ssprk3, step_reindex, blend, and_self]

end Relabel

end CFDLean.Exec.Mesh2D.PeriodicBurgers

import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.FV.Reconstruction2D
import CFDLean.Exec.FV.TimeCompatibility

namespace CFDLean.Exec.FV.Periodic2D

open Mesh2D (Area Values)
open Mesh2D.PeriodicMUSCL (Grid Mode)
open Reconstruction2D (reconstruct stencilCells supplied)

variable {α : Type} [Scalar α] {N : Nat}

def advectionModel (velocity : Area α) : Model α (Area α) α where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux area value := Mesh2D.PeriodicMUSCL.dotPair velocity area * value
  speed area _ _ := Scalar.abs (Mesh2D.PeriodicMUSCL.dotPair velocity area)
  admissible := fun _ => True
  testAdmissible := fun _ => true

def burgersModel : Model α (Area α) α where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux area value := (area.1 + area.2) * Scalar.burgersFlux value
  speed := Mesh2D.PeriodicBurgers.dissipation
  admissible := fun _ => True
  testAdmissible := fun _ => true

def burgersTransfer : NumericalTransfer (Area α) α :=
  Internal.rusanovScalar2DProfile .periodicBurgers2D burgersModel Scalar.burgersFlux (fun area value => (area.1 + area.2) * value)

theorem flux_eqGeneric : Mesh2D.PeriodicBurgers.flux = (burgersTransfer (α := α)) := rfl

/-- The nonwrapped vertex coordinates of the indexed periodic cells and owner faces. -/
def generatedTopology (N : Nat) (embed : Nat → α) (shear : α) :
    Indexed2D.Topology α (N * N) (2 * (N * N)) 0 :=
  let q := embed 1 / embed N
  let corners (k : PeriodicMesh2D.Cell N) :
      (Fin (N + 1) × Fin (N + 1)) × (Fin (N + 1) × Fin (N + 1)) ×
        (Fin (N + 1) × Fin (N + 1)) × (Fin (N + 1) × Fin (N + 1)) :=
    ((k.2.castSucc, k.1.castSucc), (k.2.succ, k.1.castSucc), (k.2.succ, k.1.succ), (k.2.castSucc, k.1.succ))
  { Node := Fin (N + 1) × Fin (N + 1)
    Edge := (Fin (N + 1) × Fin (N + 1)) × (Fin (N + 1) × Fin (N + 1))
    nodePosition := fun (x, y) => (embed x.val * q + shear * (embed y.val * q), embed y.val * q)
    cellNodes := fun i =>
      let (a, b, c, d) := corners ((PeriodicMesh2D.cellIndex N).symm i)
      #[a, b, c, d]
    faceEdges := fun
      | .inl face =>
        let (axis, k) := (PeriodicMesh2D.faceIndex N).symm face
        let (_, b, c, d) := corners k
        if axis = 0 then #[(b, c)] else #[(d, c)]
      | .inr noFace => Fin.elim0 noFace }

def advectionLogicalSpeed (shear : Float) (velocity : Area Float) : Float :=
  Float.abs (velocity.1 - shear * velocity.2) + Float.abs velocity.2

variable (grid : Grid α N)
variable (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
variable (seam : Mesh2D.Periodic.SeamData α N)

def stageTraces (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (u : Values α (N * N)) :
    Fixed2D.Trace grid topology α :=
  lift (m := Indexed2D.mesh grid topology) model (scalarComponents α) reconstruction (stencilCells seam)
    (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology) u.get

def advectionRadius (speed : Float) : Except Nat (Float × Nat) :=
  constantCellRateMaximum Float.isFinite speed

theorem advectionRadius_eq_ok (speed : Float) (finite : speed.isFinite = true) :
    advectionRadius speed = .ok (speed, 0) := by
  simp [advectionRadius, constantCellRateMaximum, finite]

def burgersRadius [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N)) :
    Except Nat (α × Nat) := do
  let m := Indexed2D.mesh grid topology
  let traces := stageTraces grid topology seam burgersModel (reconstruct grid topology seam mode one) u
  let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
  let (rate, slot) ← cellRateMaximum (m := m) (Indexed2D.cellIndex grid topology) Scalar.two valid
    (Mesh2D.PeriodicBurgers.faceRate valid) pair
  let speed := q * rate
  if valid speed then return (speed, slot) else throw slot

private def noBoundary : Values α 0 := Vector.ofFn Fin.elim0

def step (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (one dt : α) (u : Values α (N * N)) :
    Values α (N * N) :=
  let (inside, outside) := Fixed2D.faceArrays grid topology transfer
    (stageTraces grid topology seam model reconstruction u) noBoundary
  Fixed2D.advanceFromTransfers grid topology model one dt u inside outside

variable [LT α] [DecidableLT α]

theorem transfers_eqGeneric (model : Model α (Area α) α) (hMap : model.variableMap = none)
    (hValid : model.testAdmissible = fun _ => true) (transfer : NumericalTransfer (Area α) α)
    (mode : Mode) (one : α) (u : Values α (N * N)) :
    (Fixed2D.faceArrays grid topology transfer
      (stageTraces grid topology seam model (reconstruct grid topology seam mode one) u) noBoundary).1 =
      Vector.ofFn (fun f =>
        let pair := (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f]
        transfer grid.interior[f].area pair.1 pair.2) := by
  apply Vector.ext
  intro i hi
  let f : Fin (2 * (N * N)) := ⟨i, hi⟩
  let m := Indexed2D.mesh grid topology
  let traces := stageTraces grid topology seam model (reconstruct grid topology seam mode one) u
  let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces (.inl f)
  let legacy := (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f]
  simp only [Fixed2D.faceArrays, Vector.getElem_ofFn]
  change transfer grid.interior[f].area pair.1 pair.2 = transfer grid.interior[f].area legacy.1 legacy.2
  have same : pair = legacy := Reconstruction2D.traces_eqGeneric grid topology seam mode one
    model hMap hValid u f
  rw [same]

omit [LT α] [DecidableLT α] in
theorem tracesWith_eqGeneric (model : Model α (Area α) α) (hMap : model.variableMap = none)
    (hValid : model.testAdmissible = fun _ => true) (factors u : Values α (N * N))
    (f : Fin (2 * (N * N))) :
    let m := Indexed2D.mesh grid topology
    let traces := stageTraces grid topology seam model (supplied grid topology seam factors.get) u
    facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces (.inl f) =
      (Mesh2D.PeriodicBurgers.tracesWith grid seam factors u)[f] := by
  let m := Indexed2D.mesh grid topology
  let r := supplied grid topology seam factors.get
  let traces := stageTraces grid topology seam model r u
  let legacy := (Mesh2D.PeriodicBurgers.tracesWith grid seam factors u)[f]
  have side (s : Bool) : traces (.inl (f, s)) = if s then legacy.2 else legacy.1 := by
    exact (lift_scalar (m := m) model r (stencilCells seam) (Indexed2D.cellIndex grid topology)
      (Indexed2D.incidenceIndex grid topology) u.get (.inl (f, s)) hMap hValid).trans
      (Reconstruction2D.supplied_eq_legacy grid topology seam factors u f s)
  change (traces (.inl (f, false)), traces (.inl (f, true))) = legacy
  rw [side false, side true]
  rfl


omit [Scalar α] [LT α] [DecidableLT α] in
private theorem emptyBoundary (u : Values α 0) : u = noBoundary := by
  apply Vector.ext
  intro i hi
  omega

omit [LT α] [DecidableLT α] in
theorem advance_eqGeneric (model : Model α (Area α) α)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (one dt : α) (u : Values α (N * N)) :
    step grid topology seam model reconstruction transfer one dt u =
      Mesh2D.advance grid model.scale dt u
        (Mesh2D.PeriodicBurgers.scatterInterior grid
          (Fixed2D.faceArrays grid topology transfer
            (stageTraces grid topology seam model reconstruction u) noBoundary).1) := by
  unfold step
  cases h : Fixed2D.faceArrays grid topology transfer
    (stageTraces grid topology seam model reconstruction u) noBoundary with
  | mk inside outside =>
    change Fixed2D.advanceFromTransfers grid topology model one dt u inside outside = _
    rw [Fixed2D.advance_eqGeneric grid topology model hZero hAdd hSub, emptyBoundary outside]
    rfl

variable [LE α] [DecidableLE α]

theorem advectionForwardEuler_eqGeneric (mode : Mode) (one : α) (velocity : Area α)
    (dt : α) (u : Values α (N * N)) :
    step grid topology seam (advectionModel velocity) (reconstruct grid topology seam mode one)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) one dt u =
      Mesh2D.PeriodicMUSCL.forwardEuler mode one grid seam velocity dt u := by
  rw [advance_eqGeneric grid topology seam _ rfl rfl rfl,
    transfers_eqGeneric grid topology seam _ rfl rfl]
  cases mode
  case first =>
    simp only [Mesh2D.PeriodicMUSCL.forwardEuler, Mesh2D.step, Mesh2D.transfers,
      Mesh2D.PeriodicBurgers.scatterInterior]
    congr 2
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, Mesh2D.PeriodicMUSCL.traces, Fin.getElem_fin]
    rfl
  case musclNone => rfl
  case musclBJ => rfl

omit [LE α] [DecidableLE α] in
theorem burgersForwardEuler_eqGeneric (mode : Mode) (one dt : α) (u : Values α (N * N)) :
    step grid topology seam burgersModel (reconstruct grid topology seam mode one)
      burgersTransfer one dt u =
      Mesh2D.PeriodicBurgers.forwardEuler mode one grid seam dt u := by
  rw [advance_eqGeneric grid topology seam _ rfl rfl rfl,
    transfers_eqGeneric grid topology seam _ rfl rfl]
  rfl

omit [LT α] [DecidableLT α] [LE α] [DecidableLE α] in
theorem burgersTransfersWith_eqGeneric (factors u : Values α (N * N)) :
    (Fixed2D.faceArrays grid topology burgersTransfer
      (stageTraces grid topology seam burgersModel (supplied grid topology seam factors.get) u)
      noBoundary).1 = Mesh2D.PeriodicBurgers.transfersWith grid seam factors u := by
  apply Vector.ext
  intro i hi
  let f : Fin (2 * (N * N)) := ⟨i, hi⟩
  let m := Indexed2D.mesh grid topology
  let traces := stageTraces grid topology seam burgersModel (supplied grid topology seam factors.get) u
  let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces (.inl f)
  let legacy := (Mesh2D.PeriodicBurgers.tracesWith grid seam factors u)[f]
  simp only [Fixed2D.faceArrays, Mesh2D.PeriodicBurgers.transfersWith,
    Mesh2D.PeriodicBurgers.transfersFrom, Vector.getElem_ofFn]
  change burgersTransfer grid.interior[f].area pair.1 pair.2 =
    Mesh2D.PeriodicBurgers.flux grid.interior[f].area legacy.1 legacy.2
  rw [show pair = legacy from tracesWith_eqGeneric grid topology seam burgersModel rfl rfl factors u f]
  rfl

omit [LT α] [DecidableLT α] [LE α] [DecidableLE α] in
theorem burgersForwardEulerWith_eqGeneric (one dt : α) (factors u : Values α (N * N)) :
    step grid topology seam burgersModel (supplied grid topology seam factors.get)
      burgersTransfer one dt u =
      Mesh2D.PeriodicBurgers.forwardEulerWith grid seam factors dt u := by
  rw [advance_eqGeneric grid topology seam _ rfl rfl rfl,
    burgersTransfersWith_eqGeneric grid topology seam]
  rfl

omit [LT α] [DecidableLT α] [LE α] [DecidableLE α] in
theorem blend_eqGeneric (model : Model α (Area α) α)
    (hAdd : model.add = (· + ·)) (hScale : model.scale = (· * ·))
    (a : α) (u : Values α (N * N)) (b : α) (v : Values α (N * N)) :
    Vector.ofFn (FV.blend (m := Indexed2D.mesh grid topology) model a u.get b v.get) =
      Mesh2D.PeriodicMUSCL.blend a u b v := by
  apply Vector.ext
  intro i hi
  simp only [Mesh2D.PeriodicMUSCL.blend, Vector.getElem_ofFn, FV.blend, hAdd, hScale]
  rfl

def run (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (method : FV1D.TimeIntegrator)
    (one dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  FV1D.Compatibility.runLegacySchedule method (step grid topology seam model reconstruction transfer one dt)
    (fun a l b r => Vector.ofFn (FV.blend (m := Indexed2D.mesh grid topology) model a l.get b r.get)) u

theorem advectionSSPRK2_eqGeneric (mode : Mode) (one : α) (velocity : Area α)
    (dt : α) (u : Values α (N * N)) :
    run grid topology seam (advectionModel velocity) (reconstruct grid topology seam mode one)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) .ssprk2 one dt u =
      Mesh2D.PeriodicMUSCL.ssprk2 mode one grid seam velocity dt u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk2Tableau_autonomous, advectionForwardEuler_eqGeneric, blend_eqGeneric grid topology (advectionModel velocity) rfl rfl]
  rfl

theorem advectionSSPRK3_eqGeneric (mode : Mode) (one : α) (velocity : Area α)
    (dt : α) (u : Values α (N * N)) :
    run grid topology seam (advectionModel velocity) (reconstruct grid topology seam mode one)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) .ssprk3 one dt u =
      Mesh2D.PeriodicMUSCL.ssprk3 mode one grid seam velocity dt u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk3Tableau_autonomous, advectionForwardEuler_eqGeneric, blend_eqGeneric grid topology (advectionModel velocity) rfl rfl]
  rfl

omit [LE α] [DecidableLE α] in
theorem burgersSSPRK2_eqGeneric (mode : Mode) (one dt : α) (u : Values α (N * N)) :
    run grid topology seam burgersModel (reconstruct grid topology seam mode one)
      burgersTransfer .ssprk2 one dt u =
      Mesh2D.PeriodicBurgers.ssprk2 mode one grid seam dt u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk2Tableau_autonomous, burgersForwardEuler_eqGeneric, blend_eqGeneric grid topology burgersModel rfl rfl]
  rfl

omit [LE α] [DecidableLE α] in
theorem burgersSSPRK3_eqGeneric (mode : Mode) (one dt : α) (u : Values α (N * N)) :
    run grid topology seam burgersModel (reconstruct grid topology seam mode one)
      burgersTransfer .ssprk3 one dt u =
      Mesh2D.PeriodicBurgers.ssprk3 mode one grid seam dt u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk3Tableau_autonomous, burgersForwardEuler_eqGeneric, blend_eqGeneric grid topology burgersModel rfl rfl]
  rfl

omit [LT α] [DecidableLT α] [LE α] [DecidableLE α] in
theorem burgersSSPRK2With_eqGeneric (one dt : α) (factors u : Values α (N * N)) :
    run grid topology seam burgersModel (supplied grid topology seam factors.get)
      burgersTransfer .ssprk2 one dt u =
      Mesh2D.PeriodicBurgers.ssprk2With (Mesh2D.PeriodicBurgers.forwardEulerWith grid seam factors dt) u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk2Tableau_autonomous, burgersForwardEulerWith_eqGeneric, blend_eqGeneric grid topology burgersModel rfl rfl]
  rfl

omit [LT α] [DecidableLT α] [LE α] [DecidableLE α] in
theorem burgersSSPRK3With_eqGeneric (one dt : α) (factors u : Values α (N * N)) :
    run grid topology seam burgersModel (supplied grid topology seam factors.get)
      burgersTransfer .ssprk3 one dt u =
      Mesh2D.PeriodicBurgers.ssprk3With (Mesh2D.PeriodicBurgers.forwardEulerWith grid seam factors dt) u := by
  simp only [run, FV1D.Compatibility.runLegacySchedule, FV1D.Compatibility.runAutonomous,
    ssprk3Tableau_autonomous, burgersForwardEulerWith_eqGeneric, blend_eqGeneric grid topology burgersModel rfl rfl]
  rfl

end CFDLean.Exec.FV.Periodic2D

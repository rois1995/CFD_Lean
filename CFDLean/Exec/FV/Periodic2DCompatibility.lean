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

def burgersModel : Model α (Area α) α := Instances.burgersDiagonal

def burgersTransfer : NumericalTransfer (Area α) α :=
  Instances.burgersDiagonalTransfer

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
  let m := Indexed2D.mesh grid topology
  let stored := liftCells (m := m) model (scalarComponents α) reconstruction (stencilCells seam) u.get
  let cells := Indexed2D.cellIndex grid topology
  let incidences := Indexed2D.incidenceIndex grid topology
  fun i => stored.get cells incidences i

def advectionRadius (speed : Float) : Except Nat (Float × Nat) :=
  constantCellRateMaximum Float.isFinite speed

theorem advectionRadius_eq_ok (speed : Float) (finite : speed.isFinite = true) :
    advectionRadius speed = .ok (speed, 0) := by
  simp [advectionRadius, constantCellRateMaximum, finite]

def burgersRadius [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N)) :
    Except Nat (α × Nat) := do
  let m := Indexed2D.mesh grid topology
  let index := Indexed2D.cellIndex grid topology
  let stored := liftCells (m := m) burgersModel (scalarComponents α)
    (reconstruct grid topology seam mode one) (stencilCells seam) u.get
  let (rate, slot) ← stored.use index (Indexed2D.incidenceIndex grid topology) fun traces =>
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
    cellRateMaximum (m := m) index Scalar.two valid (Mesh2D.PeriodicBurgers.faceRate valid) pair
  let speed := q * rate
  if valid speed then return (speed, slot) else throw slot

/-- With valid face coefficients and cell rates, the shared CFL readout equals the saved
Burgers speed, including the final finite check and earliest maximizing slot. -/
theorem burgersRadius_eq_legacy [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N))
    (traceValid : ∀ f : Fin (2 * (N * N)),
      let pair := (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f]
      valid pair.1 = true ∧ valid pair.2 = true)
    (rateValid : ∀ f : Fin (2 * (N * N)),
      let stage := (Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u)[f]
      valid stage.2.2 = true ∧ ¬ stage.2.2 < 0)
    (volumeValid : ∀ c : Fin (N * N), valid grid.volume[c] = true ∧ 0 < grid.volume[c])
    (cellValid : ∀ c : Fin (N * N),
      let stages := Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u
      let rates := Mesh2D.PeriodicBurgers.localRates grid (Vector.ofFn fun f => stages[f].2.2)
      valid rates[c] = true ∧ ¬ rates[c] < 0) :
    let stages := Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u
    let rates := Mesh2D.PeriodicBurgers.localRates grid (Vector.ofFn fun f => stages[f].2.2)
    let speed := Mesh2D.PeriodicBurgers.speed q rates
    burgersRadius grid topology seam valid mode one q u =
      if valid speed.1 then .ok speed else .error speed.2 := by
  let m := Indexed2D.mesh grid topology
  let index := Indexed2D.cellIndex grid topology
  let stages := Mesh2D.PeriodicBurgers.stageDissipations mode one grid seam u
  let coefficients : Values α (2 * (N * N)) := Vector.ofFn fun f => stages[f].2.2
  let legacy := Mesh2D.PeriodicBurgers.localRates grid coefficients
  let coefficient := Indexed2D.faceValues coefficients.get Fin.elim0
  let shared := cellRates (m := m) index Scalar.two coefficient
  have ratesEq : shared.toArray = legacy.toArray :=
    Mesh2D.PeriodicBurgers.localRates_eqGeneric grid topology coefficients
  have slotEq (c : Fin m.cells.size) : c.val < N * N := by simpa [m] using c.isLt
  have rateAt (c : Fin m.cells.size) : shared[c.val] = legacy[c.val]'(slotEq c) := by
    change shared.toArray[c.val]'(by simp) = legacy.toArray[c.val]'(by simpa using slotEq c)
    exact getElem_congr_coll ratesEq
  have faceEq (f : Fin (2 * (N * N))) : coefficients.get f = (stages.get f).2.2 := by
    change coefficients[f.val]'f.isLt = (stages.get f).2.2
    exact Vector.getElem_ofFn f.isLt
  change _ = if valid (Mesh2D.PeriodicBurgers.speed q legacy).1 then
    Except.ok (Mesh2D.PeriodicBurgers.speed q legacy) else Except.error (Mesh2D.PeriodicBurgers.speed q legacy).2
  dsimp only [burgersRadius, LiftedTraces.use]
  rw [cellRateMaximum_eq_ok (coefficient := coefficient)]
  · have sizeEq : m.cells.size = N * N := by simp [m]
    have sameRates : shared.cast sizeEq = legacy := by
      exact Vector.toArray_inj.mp ratesEq
    have castMax {k l : Nat} (h : k = l) (v : _root_.Vector α k) :
        maximumCellRate (v.cast h) = maximumCellRate v := by
      cases h
      rfl
    have sameMax : maximumCellRate shared = maximumCellRate legacy :=
      (castMax sizeEq shared).symm.trans (congrArg maximumCellRate sameRates)
    change (do
      let (rate, slot) ← Except.ok (maximumCellRate shared)
      let speed := q * rate
      if valid speed then Except.ok (speed, slot) else Except.error slot) = _
    rw [sameMax]
    rfl

  · intro face _
    cases face with
    | inr tag => exact Fin.elim0 tag
    | inl f =>
      have facts := rateValid f
      simp only [coefficient, Indexed2D.faceValues, faceEq]
      have finite := traceValid f
      have matched := Reconstruction2D.stageDissipations_eqGeneric grid topology seam mode one
        burgersModel rfl rfl valid u f
      have stagesTraces : stages[f].1 = (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f].1 ∧
          stages[f].2.1 = (Mesh2D.PeriodicMUSCL.traces mode one grid seam u)[f].2 := by
        simp [Mesh2D.PeriodicBurgers.stageDissipations, stages, Fin.getElem_fin]
      have leftOk : valid stages[f].1 = true := by rw [stagesTraces.1]; exact finite.1
      have rightOk : valid stages[f].2.1 = true := by rw [stagesTraces.2]; exact finite.2
      refine ⟨?_, facts⟩
      change _ = some stages[f].2.2
      change _ = (if valid stages[f].1 && valid stages[f].2.1 && valid stages[f].2.2
        then some stages[f].2.2 else none) at matched
      rw [leftOk, rightOk, facts.1] at matched
      exact matched
  · intro c
    let j : Fin (N * N) := ⟨c.val, slotEq c⟩
    have sameCell : m.cells[c] = j := by simp [m, j]
    change valid (m.measure m.cells[c]) = true ∧ 0 < m.measure m.cells[c]
    rw [sameCell]
    exact volumeValid j
  · intro c
    change valid shared[c.val] = true ∧ ¬ shared[c.val] < 0
    rw [rateAt]
    exact cellValid ⟨c.val, slotEq c⟩

private def noBoundary : Values α 0 := Vector.ofFn Fin.elim0

def step (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (one dt : α) (u : Values α (N * N)) :
    Values α (N * N) :=
  let m := Indexed2D.mesh grid topology
  let stored := liftCells (m := m) model (scalarComponents α) reconstruction (stencilCells seam) u.get
  let (inside, outside) := stored.use (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology)
    (fun traces => Fixed2D.faceArrays grid topology transfer traces noBoundary)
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
  change (let (inside, outside) :=
      Fixed2D.faceArrays grid topology transfer (stageTraces grid topology seam model reconstruction u) noBoundary
    Fixed2D.advanceFromTransfers grid topology model one dt u inside outside) = _
  cases h : Fixed2D.faceArrays grid topology transfer
    (stageTraces grid topology seam model reconstruction u) noBoundary with
  | mk inside outside =>
    change Fixed2D.advanceFromTransfers grid topology model one dt u inside outside = _
    rw [Fixed2D.advance_eqGeneric grid topology model hZero hAdd hSub, emptyBoundary outside]
    rfl

variable [LE α] [DecidableLE α]

/-- The selected transfer assembly supplies the same ordered residual to the shared update. -/
theorem advectionAdvance_eqGeneric (mode : Mode) (one : α) (velocity : Area α)
    (dt : α) (u : Values α (N * N)) :
    step grid topology seam (advectionModel velocity) (reconstruct grid topology seam mode one)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) one dt u =
      Mesh2D.advance grid (· * ·) dt u (Mesh2D.PeriodicMUSCL.residual mode one grid seam velocity u) := by
  rw [advance_eqGeneric grid topology seam _ rfl rfl rfl,
    transfers_eqGeneric grid topology seam _ rfl rfl]
  cases mode
  case first =>
    simp only [Mesh2D.PeriodicMUSCL.residual, Mesh2D.PeriodicMUSCL.transfers, Mesh2D.transfers,
      Mesh2D.PeriodicBurgers.scatterInterior, Vector.eq_empty]
    congr 2
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, Mesh2D.PeriodicMUSCL.traces, Fin.getElem_fin]
    rfl
  case musclNone => rfl
  case musclBJ => rfl

theorem advectionForwardEuler_eqGeneric (mode : Mode) (one : α) (velocity : Area α)
    (dt : α) (u : Values α (N * N)) :
    step grid topology seam (advectionModel velocity) (reconstruct grid topology seam mode one)
      (upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)) one dt u =
      Mesh2D.PeriodicMUSCL.forwardEuler mode one grid seam velocity dt u := by
  rw [advectionAdvance_eqGeneric]
  cases mode
  · simp only [Mesh2D.PeriodicMUSCL.forwardEuler, Mesh2D.step, Mesh2D.PeriodicMUSCL.residual,
      Mesh2D.PeriodicMUSCL.transfers, Vector.eq_empty]
  · rfl
  · rfl

omit [LE α] [DecidableLE α] in
theorem burgersAdvance_eqGeneric (mode : Mode) (one dt : α) (u : Values α (N * N)) :
    step grid topology seam burgersModel (reconstruct grid topology seam mode one)
      burgersTransfer one dt u =
      Mesh2D.advance grid (· * ·) dt u (Mesh2D.PeriodicBurgers.residual mode one grid seam u) := by
  rw [advance_eqGeneric grid topology seam _ rfl rfl rfl,
    transfers_eqGeneric grid topology seam _ rfl rfl]
  rfl

omit [LE α] [DecidableLE α] in
theorem burgersForwardEuler_eqGeneric (mode : Mode) (one dt : α) (u : Values α (N * N)) :
    step grid topology seam burgersModel (reconstruct grid topology seam mode one)
      burgersTransfer one dt u =
      Mesh2D.PeriodicBurgers.forwardEuler mode one grid seam dt u :=
  burgersAdvance_eqGeneric grid topology seam mode one dt u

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

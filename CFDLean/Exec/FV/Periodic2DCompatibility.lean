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

/-- Give a stage consumer the materialized traces used by the ordinary prepared paths. -/
@[inline] def withStageTraces {X : Type} (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (u : Values α (N * N))
    (consume : Fixed2D.Trace grid topology α → X) : X :=
  let m := Indexed2D.mesh grid topology
  let stored := liftCells (m := m) model (scalarComponents α) reconstruction (stencilCells seam) u.get
  stored.use (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology) consume

omit [Scalar α] in
theorem withStageTraces_eq {X : Type} (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (u : Values α (N * N))
    (consume : Fixed2D.Trace grid topology α → X) :
    withStageTraces grid topology seam model reconstruction u consume =
      consume (stageTraces grid topology seam model reconstruction u) := rfl

def advectionRadius (speed : Float) : Except Nat (Float × Nat) :=
  constantCellRateMaximum Float.isFinite speed

theorem advectionRadius_eq_ok (speed : Float) (finite : speed.isFinite = true) :
    advectionRadius speed = .ok (speed, 0) := by
  simp [advectionRadius, constantCellRateMaximum, finite]

def burgersRadiusWith [LT α] [DecidableLT α] (valid : α → Bool)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology)) (q : α) (u : Values α (N * N)) :
    Except Nat (α × Nat) := do
  let m := Indexed2D.mesh grid topology
  let index := Indexed2D.cellIndex grid topology
  let stored := liftCells (m := m) burgersModel (scalarComponents α)
    reconstruction (stencilCells seam) u.get
  let (rate, slot) ← stored.use index (Indexed2D.incidenceIndex grid topology) fun traces =>
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
    cellRateMaximum (m := m) index Scalar.two valid (Mesh2D.PeriodicBurgers.faceRate valid) pair
  let speed := q * rate
  if valid speed then return (speed, slot) else throw slot

def burgersRadius [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N)) : Except Nat (α × Nat) :=
  burgersRadiusWith grid topology seam valid (reconstruct grid topology seam mode one) q u

/-- The periodic Burgers driver reads its CFL radius from the shared ordered cell rates. -/
theorem burgersRadius_eq_cellRates [LT α] [DecidableLT α]
    (valid : α → Bool) (mode : Mode) (one q : α) (u : Values α (N * N)) :
    let m := Indexed2D.mesh grid topology
    let index := Indexed2D.cellIndex grid topology
    let traces := stageTraces grid topology seam burgersModel
      (reconstruct grid topology seam mode one) u
    let pair := facePair (m := m) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () traces
    let coefficient : m.Face → α := fun f =>
      let (left, right) := pair f
      Mesh2D.PeriodicBurgers.dissipation (m.area f) left right
    let rates := cellRates (m := m) index Scalar.two coefficient
    (∀ f : Fin (2 * (N * N)),
      let p := pair (.inl f)
      valid p.1 = true ∧ valid p.2 = true) →
    (∀ f : Fin (2 * (N * N)),
      valid (coefficient (.inl f)) = true ∧ ¬ coefficient (.inl f) < 0) →
    (∀ c : Fin (N * N), valid grid.volume[c] = true ∧ 0 < grid.volume[c]) →
    (∀ i : Fin m.cells.size, valid rates[i] = true ∧ ¬ rates[i] < 0) →
    let maximum := maximumCellRate rates
    let speed := q * maximum.1
    burgersRadius grid topology seam valid mode one q u =
      if valid speed then Except.ok (speed, maximum.2) else Except.error maximum.2 := by
  intro m index traces pair coefficient rates traceValid rateValid volumeValid cellValid maximum speed
  have facesOk : ∀ f ∈ m.orderedFaces,
      Mesh2D.PeriodicBurgers.faceRate valid (m.area f) (pair f).1 (pair f).2 = some (coefficient f) ∧
        valid (coefficient f) = true ∧ ¬ coefficient f < 0 := by
    intro f _
    cases f with
    | inr tag => exact Fin.elim0 tag
    | inl f =>
      obtain ⟨leftValid, rightValid⟩ := traceValid f
      obtain ⟨coefficientValid, coefficientNonnegative⟩ := rateValid f
      refine ⟨?_, coefficientValid, coefficientNonnegative⟩
      change (if valid (pair (.inl f)).1 && valid (pair (.inl f)).2 &&
          valid (coefficient (.inl f)) then some (coefficient (.inl f)) else none) = _
      simp [leftValid, rightValid, coefficientValid]
  have volumesOk : ∀ i : Fin m.cells.size, valid (m.measure m.cells[i]) = true ∧ 0 < m.measure m.cells[i] := by
    intro i
    let j : Fin (N * N) := ⟨i.val, by simpa [m] using i.isLt⟩
    have sameCell : m.cells[i] = j := by simp [m, j]
    rw [sameCell]
    exact volumeValid j
  have checked := cellRateMaximum_eq_ok index Scalar.two valid
    (Mesh2D.PeriodicBurgers.faceRate valid) pair coefficient facesOk volumesOk cellValid
  exact congrArg (fun result : Except Nat (α × Nat) => do
    let (rate, slot) ← result
    let scaled := q * rate
    if valid scaled then return (scaled, slot) else throw slot) checked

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

omit [Scalar α] in
private theorem emptyBoundary (u : Values α 0) : u = noBoundary := by
  apply Vector.ext
  intro i hi
  omega

theorem advance_eqGeneric (model : Model α (Area α) α)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (one dt : α) (u : Values α (N * N)) :
    step grid topology seam model reconstruction transfer one dt u =
      Mesh2D.advance grid model.scale dt u
        (@Mesh2D.scatter α α _ _ 0 grid Scalar.toZero Scalar.toAdd Scalar.toSub
          (Fixed2D.faceArrays grid topology transfer
            (stageTraces grid topology seam model reconstruction u) noBoundary).1 (Vector.ofFn Fin.elim0)) := by
  change (let (inside, outside) :=
      Fixed2D.faceArrays grid topology transfer (stageTraces grid topology seam model reconstruction u) noBoundary
    Fixed2D.advanceFromTransfers grid topology model one dt u inside outside) = _
  cases h : Fixed2D.faceArrays grid topology transfer
    (stageTraces grid topology seam model reconstruction u) noBoundary with
  | mk inside outside =>
    change Fixed2D.advanceFromTransfers grid topology model one dt u inside outside = _
    rw [Fixed2D.advance_eqGeneric grid topology model hZero hAdd hSub, emptyBoundary outside]
    rfl

/-- Materialize the shared linear combination at the indexed cells. -/
def blendVectors (model : Model α (Area α) α) (a : α) (u : Values α (N * N))
    (b : α) (v : Values α (N * N)) : Values α (N * N) :=
  Vector.ofFn (FV.blend (m := Indexed2D.mesh grid topology) model a u.get b v.get)

theorem blendVectors_get (model : Model α (Area α) α)
    (hAdd : model.add = (· + ·)) (hScale : model.scale = (· * ·)) (a : α) (u : Values α (N * N))
    (b : α) (v : Values α (N * N)) (i : Fin (N * N)) :
    (blendVectors grid topology model a u b v)[i] = a * u[i] + b * v[i] := by
  simp only [blendVectors, Fin.getElem_fin, Vector.getElem_ofFn, FV.blend, hAdd, hScale]
  rfl

def run (model : Model α (Area α) α)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh grid topology))
    (transfer : NumericalTransfer (Area α) α) (method : FV1D.TimeIntegrator)
    (one dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  FV1D.Compatibility.runLegacySchedule method (step grid topology seam model reconstruction transfer one dt)
    (blendVectors grid topology model) u

end CFDLean.Exec.FV.Periodic2D

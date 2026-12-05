import CFDLean.Exec.FV.Mesh
import CFDLean.Exec.Kernel

/-! Cell-centered finite-volume trace lift, transfers and ordered residual assembly. -/

namespace CFDLean.Exec.FV

structure Components (α S : Type) where
  count : Nat
  pack : (Fin count → α) → S
  unpack : S → Fin count → α

def scalarComponents (α : Type) : Components α α where
  count := 1
  pack values := values 0
  unpack value _ := value

def conservedComponents (α : Type) (count : Nat) : Components α (Fin count → α) where
  count := count
  pack := id
  unpack := id

abbrev VariableMap (α S : Type) := Components α S

structure Model (α Area S : Type) where
  zero : S
  add : S → S → S
  sub : S → S → S
  scale : α → S → S
  flux : Area → S → S
  speed : Area → S → S → α
  admissible : S → Prop
  testAdmissible : S → Bool
  variableMap : Option (Array S → S → VariableMap α S) := none

variable {α S T : Type} {m : Mesh α}

abbrev ScalarReconstruction (m : Mesh α) :=
  CellField m α → m.Cell → m.Incidence → α

/-- Each face-side incidence is indexed within its owner's stencil. -/
structure IncidenceIndex (m : Mesh α) where
  slot : (i : m.Incidence) → Fin (m.incidences (m.incidentCell i)).size
  incidence_at_slot : ∀ i, (m.incidences (m.incidentCell i))[slot i] = i

/-- Apply the selected coordinate map to a whole scalar stencil, then select all cell traces together. -/
def lift (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m)
    (u : CellField m S) : m.Incidence → S :=
  let cellTraces (c : m.Cell) : Vector S (m.incidences c).size :=
    let coordinate := match model.variableMap with
      | none => components
      | some atCell => atCell ((stencilCells c).map u) (u c)
    let raw : Vector S (m.incidences c).size := Vector.ofFn fun j : Fin (m.incidences c).size =>
      coordinate.pack fun k => reconstruct (fun i => coordinate.unpack (u i) k) c (m.incidences c)[j.val]
    if raw.toArray.all model.testAdmissible then raw else Vector.replicate _ (u c)
  let columns := Vector.ofFn fun j : Fin m.cells.size => (cellTraces m.cells[j]).toArray
  fun i =>
    let owner := m.incidentCell i
    let j := indices.slot owner
    let size_eq : columns[j.val].size = (m.incidences owner).size := by
      simp only [columns, Vector.getElem_ofFn, Vector.size_toArray]
      change (m.incidences m.cells[indices.slot owner]).size = (m.incidences owner).size
      rw [indices.cell_at_slot]
    columns[j.val][(incidenceIndex.slot i).val]'(by rw [size_eq]; exact (incidenceIndex.slot i).isLt)

abbrev NumericalTransfer (Area S : Type) := Area → S → S → S

def rusanov {Area : Type} [Mul α] (model : Model α Area S) (half : α) : NumericalTransfer Area S :=
  fun area left right =>
    model.sub (model.scale half (model.add (model.flux area left) (model.flux area right)))
      (model.scale (model.speed area left right * half) (model.sub right left))

def upwind {Area : Type} [Zero α] [LE α] [DecidableLE α] [Mul α]
    (normalVelocity : Area → α) : NumericalTransfer Area α :=
  fun area left right =>
    let speed := normalVelocity area
    speed * (if 0 ≤ speed then left else right)

abbrev ExteriorTrace (T : Type) (m : Mesh α) (S : Type) :=
  T → m.Face → m.BoundaryTag → S → S

def facePair (exterior : ExteriorTrace T m S) (time : T) (traces : m.Incidence → S)
    (f : m.Face) : S × S :=
  let left := traces (m.owner f)
  let right := match m.neighbor f with
    | .inl i => traces i
    | .inr tag => exterior time f tag left
  (left, right)

def transfers (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace T m S)
    (time : T) (traces : m.Incidence → S) (f : m.Face) : S :=
  let (left, right) := facePair exterior time traces f
  flux (m.area f) left right

/-- Validate each endpoint before reducing its speed. A tie keeps the first owner. -/
def faceSpeedMaximum [Zero α] [Max α] [LT α] [DecidableLT α]
    (model : Model α m.Area S) (indices : CellIndex m) (validSpeed : α → Bool)
    (pair : m.Face → S × S) : Except Nat (α × Nat) := do
  let mut result := (0, 0)
  for face in m.orderedFaces do
    let (left, right) := pair face
    let area := m.area face
    let leftSpeed := model.speed area left left
    let rightSpeed := model.speed area right right
    let owner := (indices.slot (m.incidentCell (m.owner face))).val
    if !validSpeed leftSpeed || !validSpeed rightSpeed || leftSpeed < 0 || rightSpeed < 0 then
      throw owner
    let speed := max leftSpeed rightSpeed
    if result.1 < speed then
      result := (speed, owner)
  return result

/-- Use one transfer per ordered face. For a self-face, subtract from the updated owner slot. -/
def scatter (model : Model α m.Area S) (indices : CellIndex m) (flux : m.Face → S) : CellField m S :=
  let sums := m.orderedFaces.foldl (fun (acc : Vector S m.cells.size) f =>
    let owner := indices.slot (m.incidentCell (m.owner f))
    let value := flux f
    let updated := acc.set owner (model.add acc[owner] value)
    match m.neighbor f with
    | .inl incidence =>
      let neighbor := indices.slot (m.incidentCell incidence)
      updated.set neighbor (model.sub updated[neighbor] value)
    | .inr _ => updated) (Vector.replicate _ model.zero)
  fun c => sums[indices.slot c]

def fvResidual (model : Model α m.Area S) (indices : CellIndex m)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (u : CellField m S) : CellField m S :=
  scatter model indices (transfers flux exterior time (traces u))

structure SemiDiscrete (T X : Type) where
  residual : T → X → X
  solveMass : T → X → X

def fvOperator [Div α] (model : Model α m.Area S) (one : α)
    (residual : T → CellField m S → CellField m S) : SemiDiscrete T (CellField m S) where
  residual := residual
  solveMass := fun _ amount c => model.scale (one / m.measure c) (amount c)

def advanceFE (op : SemiDiscrete T S) (scale : T → S → S) (sub : S → S → S)
    (time dt : T) (u : S) : S :=
  sub u (scale dt (op.solveMass time (op.residual time u)))

/-- The canonical FV update divides the timestep by each volume before scaling the residual. -/
def advanceFV [Div α] (model : Model α m.Area S)
    (op : SemiDiscrete α (CellField m S)) (time dt : α) (u : CellField m S) : CellField m S :=
  let residual := op.residual time u
  fun c => model.sub (u c) (model.scale (dt / m.measure c) (residual c))

def blend (model : Model α m.Area S) (a : α) (left : CellField m S) (b : α)
    (right : CellField m S) : CellField m S :=
  fun c => model.add (model.scale a (left c)) (model.scale b (right c))

end CFDLean.Exec.FV

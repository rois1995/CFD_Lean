import CFDLean.Exec.FV.Mesh
import CFDLean.Exec.Arithmetic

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

/-- Evaluate each coordinate once before a downstream operator reads the state. -/
def Components.materialize {α S : Type} (components : Components α S) (state : S) : S :=
  let values := Vector.ofFn (components.unpack state)
  components.pack values.get

theorem Components.materialize_eq {α S : Type} (components : Components α S)
    (roundTrip : ∀ state, components.pack (components.unpack state) = state) (state : S) :
    components.materialize state = state := by
  have readBack : (Vector.ofFn (components.unpack state)).get = components.unpack state := by
    funext c
    change (Vector.ofFn (components.unpack state))[c.val] = components.unpack state c
    rw [Vector.getElem_ofFn]
  change components.pack (Vector.ofFn (components.unpack state)).get = state
  rw [readBack, roundTrip]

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

namespace Internal

/-- Executable arithmetic orders covered by the U1 and U2 compatibility contracts. -/
inductive ArithmeticProfile where
  | canonical
  | uniformBurgers
  | gradedBurgersMUSCL
  | fv1d
  | periodicBurgers2D
  | fixedEuler2D
  | periodicAdvection2D
  deriving DecidableEq

def ArithmeticProfile.divideCentral : ArithmeticProfile → Bool
  | .uniformBurgers | .gradedBurgersMUSCL => true
  | .canonical | .fv1d | .periodicBurgers2D | .fixedEuler2D | .periodicAdvection2D => false

def ArithmeticProfile.unscaledDifferences : ArithmeticProfile → Bool
  | .uniformBurgers => true
  | .canonical | .gradedBurgersMUSCL | .fv1d | .periodicBurgers2D | .fixedEuler2D | .periodicAdvection2D => false

end Internal

variable {α S T : Type} {m : Mesh α}

abbrev ScalarReconstruction (m : Mesh α) :=
  CellField m α → m.Cell → m.Incidence → α

/-- Select a scalar reconstruction in the coordinate view actually used for the cell. -/
abbrev ComponentReconstruction (m : Mesh α) (S : Type) :=
  (coordinates : Components α S) → Fin coordinates.count → ScalarReconstruction m

def firstOrder : ScalarReconstruction m := fun values cell _ => values cell

/-- Each face-side incidence is indexed within its owner's stencil. -/
structure IncidenceIndex (m : Mesh α) where
  slot : (i : m.Incidence) → Fin (m.incidences (m.incidentCell i)).size
  incidence_at_slot : ∀ i, (m.incidences (m.incidentCell i))[slot i] = i

def Internal.cellTracesWithComponents (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ComponentReconstruction m S) (stencilCells : m.Cell → Array m.Cell)
    (u : CellField m S) (c : m.Cell) : Vector S (m.incidences c).size :=
  let coordinate := match model.variableMap with
    | none => components
    | some atCell => atCell ((stencilCells c).map u) (u c)
  let raw : Vector S (m.incidences c).size := Vector.ofFn fun j : Fin (m.incidences c).size =>
    coordinate.pack fun k =>
      reconstruct coordinate k (fun i => coordinate.unpack (u i) k) c (m.incidences c)[j.val]
  if raw.toArray.all model.testAdmissible then raw else Vector.replicate _ (u c)

def Internal.cellTraces (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (u : CellField m S) (c : m.Cell) : Vector S (m.incidences c).size :=
  Internal.cellTracesWithComponents model components (fun _ _ => reconstruct) stencilCells u c

structure LiftedTraces (m : Mesh α) (S : Type) where
  columns : Vector (Array S) m.cells.size
  size_eq : ∀ j : Fin m.cells.size, columns[j.val].size = (m.incidences m.cells[j]).size

def liftCellsWithComponents (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ComponentReconstruction m S) (stencilCells : m.Cell → Array m.Cell)
    (u : CellField m S) : LiftedTraces m S where
  columns := Vector.ofFn fun j : Fin m.cells.size =>
    (Internal.cellTracesWithComponents model components reconstruct stencilCells u m.cells[j]).toArray
  size_eq j := by simp only [Vector.getElem_ofFn, Vector.size_toArray]

def liftCells (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (u : CellField m S) : LiftedTraces m S :=
  liftCellsWithComponents model components (fun _ _ => reconstruct) stencilCells u

theorem liftCells_eq_withComponents_const (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (u : CellField m S) :
    liftCells model components reconstruct stencilCells u =
      liftCellsWithComponents model components (fun _ _ => reconstruct) stencilCells u := rfl

def LiftedTraces.get (traces : LiftedTraces m S) (indices : CellIndex m)
    (incidenceIndex : IncidenceIndex m) (i : m.Incidence) : S :=
  let owner := m.incidentCell i
  let j := indices.slot owner
  let size_eq : traces.columns[j.val].size = (m.incidences owner).size := by
    rw [traces.size_eq j, indices.cell_at_slot]
  traces.columns[j.val][(incidenceIndex.slot i).val]'(by rw [size_eq]; exact (incidenceIndex.slot i).isLt)

/-- Pass evaluated traces to a whole consumer so each face reads from the same materialized stage. -/
@[noinline] def LiftedTraces.use {X : Type} (traces : LiftedTraces m S) (indices : CellIndex m)
    (incidenceIndex : IncidenceIndex m) (consume : (m.Incidence → S) → X) : X :=
  consume (traces.get indices incidenceIndex)

def liftWithComponents (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ComponentReconstruction m S) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m)
    (u : CellField m S) : m.Incidence → S :=
  (liftCellsWithComponents model components reconstruct stencilCells u).get indices incidenceIndex

/-- Apply the selected coordinate map to a whole scalar stencil, then select all cell traces together. -/
def lift (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m)
    (u : CellField m S) : m.Incidence → S :=
  liftWithComponents model components (fun _ _ => reconstruct) stencilCells indices incidenceIndex u

theorem lift_eq_withComponents_const (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m) (u : CellField m S) :
    lift model components reconstruct stencilCells indices incidenceIndex u =
      liftWithComponents model components (fun _ _ => reconstruct) stencilCells indices incidenceIndex u := rfl

theorem liftCells_get_eq_withComponents_const (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m) (u : CellField m S) (i : m.Incidence) :
    (liftCells model components reconstruct stencilCells u).get indices incidenceIndex i =
      (liftCellsWithComponents model components (fun _ _ => reconstruct) stencilCells u).get indices incidenceIndex i := rfl

theorem lift_apply (model : Model α m.Area S) (components : Components α S)
    (reconstruct : ScalarReconstruction m) (stencilCells : m.Cell → Array m.Cell)
    (indices : CellIndex m) (incidenceIndex : IncidenceIndex m) (u : CellField m S) (i : m.Incidence) :
    lift model components reconstruct stencilCells indices incidenceIndex u i =
      (Internal.cellTraces model components reconstruct stencilCells u (m.incidentCell i)).get (incidenceIndex.slot i) := by
  unfold lift liftWithComponents LiftedTraces.get liftCellsWithComponents
  simp only [Vector.getElem_ofFn]
  have same : (Internal.cellTraces model components reconstruct stencilCells u
    (m.cells[indices.slot (m.incidentCell i)])).toArray =
      (Internal.cellTraces model components reconstruct stencilCells u (m.incidentCell i)).toArray := by
    rw [indices.cell_at_slot]
  exact getElem_congr_coll same

theorem lift_scalar (model : Model α m.Area α) (reconstruct : ScalarReconstruction m)
    (stencilCells : m.Cell → Array m.Cell) (indices : CellIndex m) (incidenceIndex : IncidenceIndex m)
    (u : CellField m α) (i : m.Incidence) (hMap : model.variableMap = none)
    (hValid : model.testAdmissible = fun _ => true) :
    lift model (scalarComponents α) reconstruct stencilCells indices incidenceIndex u i =
      reconstruct u (m.incidentCell i) i := by
  rw [lift_apply]
  unfold Internal.cellTraces Internal.cellTracesWithComponents
  rw [hMap, hValid]
  simp [Array.all_iff_forall, scalarComponents, Vector.get]
  exact congrArg (reconstruct u (m.incidentCell i)) (incidenceIndex.incidence_at_slot i)

abbrev NumericalTransfer (Area S : Type) := Area → S → S → S

private def rusanovFromCenter {Area : Type} (model : Model α Area S)
    (center : NumericalTransfer Area S) (halfSpeed : α → α) : NumericalTransfer Area S :=
  fun area left right =>
    model.sub (center area left right)
      (model.scale (halfSpeed (model.speed area left right)) (model.sub right left))

private def rusanovWith {Area : Type} [Mul α] (model : Model α Area S)
    (average : S → S) (halfSpeed : α → α) : NumericalTransfer Area S :=
  rusanovFromCenter model (fun area left right =>
    average (model.add (model.flux area left) (model.flux area right))) halfSpeed

def rusanov {Area : Type} [Mul α] (model : Model α Area S) (half : α) : NumericalTransfer Area S :=
  rusanovWith model (model.scale half) (· * half)

def Internal.rusanovProfile {Area : Type} [Scalar α] (profile : ArithmeticProfile)
    (model : Model α Area S) (coordinates : Components α S) (half : α) : NumericalTransfer Area S :=
  if profile.divideCentral then
    let divide u := coordinates.pack fun k => coordinates.unpack u k / Scalar.two
    rusanovWith model divide (· / Scalar.two)
  else
    rusanov model half

/-- The periodic 2D Burgers profile averages before projecting the central flux. -/
def Internal.rusanovScalar2DProfile {Area : Type} [Scalar α] (profile : ArithmeticProfile)
    (model : Model α Area α) (physical : α → α) (project : Area → α → α) : NumericalTransfer Area α :=
  match profile with
  | .periodicBurgers2D =>
    rusanovFromCenter model
      (fun area left right => project area ((physical left + physical right) / Scalar.two))
      (· / Scalar.two)
  | other => rusanovProfile other model (scalarComponents α) Scalar.half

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

def Internal.updateIncidentCells (ownerOp neighborOp : S → S → S) (indices : CellIndex m)
    (acc : Vector S m.cells.size) (f : m.Face) (value : S) : Vector S m.cells.size :=
  let owner := indices.slot (m.incidentCell (m.owner f))
  let updated := acc.set owner.val (ownerOp acc[owner.val] value)
  match m.neighbor f with
  | .inl incidence =>
    let neighbor := indices.slot (m.incidentCell incidence)
    updated.set neighbor.val (neighborOp updated[neighbor.val] value)
  | .inr _ => updated

def Internal.addFace (model : Model α m.Area S) (indices : CellIndex m)
    (acc : Vector S m.cells.size) (f : m.Face) (value : S) : Vector S m.cells.size :=
  Internal.updateIncidentCells model.add model.sub indices acc f value

/-- Use one transfer per ordered face. For a self-face, subtract from the updated owner slot. -/
def scatterSlots (model : Model α m.Area S) (indices : CellIndex m) (flux : m.Face → S) :
    Vector S m.cells.size :=
  m.orderedFaces.foldl (fun acc f => Internal.addFace model indices acc f (flux f))
    (Vector.replicate _ model.zero)

def scatter (model : Model α m.Area S) (indices : CellIndex m) (flux : m.Face → S) : CellField m S :=
  let sums := scatterSlots model indices flux
  fun c => sums[indices.slot c]

def Internal.assemble (reduce : (m.Face → S) → CellField m S)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (u : CellField m S) : CellField m S :=
  reduce (transfers flux exterior time (traces u))

def fvResidual (model : Model α m.Area S) (indices : CellIndex m)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (u : CellField m S) : CellField m S :=
  Internal.assemble (scatter model indices) traces flux exterior time u

def Internal.fvResidualProfile (profile : ArithmeticProfile) (model : Model α m.Area S) (indices : CellIndex m)
    (periodicGather : (m.Face → S) → CellField m S)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (u : CellField m S) : CellField m S :=
  match profile with
  | .canonical | .periodicBurgers2D | .fixedEuler2D | .periodicAdvection2D =>
    fvResidual model indices traces flux exterior time u
  | .uniformBurgers | .gradedBurgersMUSCL | .fv1d =>
    assemble periodicGather traces flux exterior time u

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

def Internal.advanceProfile [Scalar α] (profile : ArithmeticProfile)
    (model : Model α m.Area S) (coordinates : Components α S)
    (op : SemiDiscrete α (CellField m S)) (time dt : α) (u : CellField m S) : CellField m S :=
  match profile with
  | .uniformBurgers =>
    let residual := op.residual time u
    fun c => coordinates.pack fun k =>
      coordinates.unpack (u c) k + dt * (-coordinates.unpack (residual c) k / m.measure c)
  | .canonical | .gradedBurgersMUSCL | .fv1d | .periodicBurgers2D | .fixedEuler2D
  | .periodicAdvection2D => advanceFV model op time dt u

def blend (model : Model α m.Area S) (a : α) (left : CellField m S) (b : α)
    (right : CellField m S) : CellField m S :=
  fun c => model.add (model.scale a (left c)) (model.scale b (right c))

end CFDLean.Exec.FV

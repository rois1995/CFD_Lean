import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.FV.Tableau
import CFDLean.Exec.MusclKernel

/-! The periodic line as a runtime mesh with separate left and right incidence slots. -/

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} {n : Nat} [Add α] [Zero α]

abbrev mesh (width : Fin n → α) (unitArea : α) : Mesh α where
  Cell := Fin n
  Face := Fin n
  Edge := Empty
  Node := Fin n
  Incidence := Fin n × Bool
  Point := α
  Area := α
  BoundaryTag := Empty
  cells := Array.ofFn id
  orderedFaces := Array.ofFn id
  nodePosition := fun i =>
    (List.ofFn width |>.take i.val).foldl (· + ·) 0
  cellNodes := fun i => #[i, nextIdx i]
  faceEdges := fun _ => #[]
  measure := width
  area := fun _ => unitArea
  incidentCell := Prod.fst
  incidences := fun i => #[(i, false), (i, true)]
  owner := fun i => (i, true)
  neighbor := fun i => .inl (nextIdx i, false)

def cellIndex (width : Fin n → α) (unitArea : α) : CellIndex (mesh width unitArea) where
  slot := fun i => ⟨i.val, by simp⟩
  cell_at_slot := by
    intro i
    change (Array.ofFn (id : Fin n → Fin n))[i.val]'(by simp) = i
    rw [Array.getElem_ofFn]
    exact Fin.ext rfl
  slot_of_cell := by
    intro i
    apply Fin.ext
    have inRange : i.val < (Array.ofFn (id : Fin n → Fin n)).size := i.isLt
    change ((Array.ofFn (id : Fin n → Fin n))[i.val]'inRange).val = i.val
    rw [Array.getElem_ofFn]
    rfl

def incidenceIndex (width : Fin n → α) (unitArea : α) : IncidenceIndex (mesh width unitArea) where
  slot := fun i => ⟨if i.2 then 1 else 0, by cases i.2 <;> simp [mesh]⟩
  incidence_at_slot := by
    rintro ⟨cell, side⟩
    cases side <;> rfl

/-- The legacy periodic reduction reads outgoing and incoming transfers without an initial zero. -/
def gather {S : Type} (sub : S → S → S) (transfer : Fin n → S) : Fin n → S :=
  let values := Vector.ofFn transfer
  fun i => sub (values.get i) (values.get (prevIdx i))

@[simp] theorem gather_apply {S : Type} (sub : S → S → S) (transfer : Fin n → S) (i : Fin n) :
    gather sub transfer i = sub (transfer i) (transfer (prevIdx i)) := by
  simp [gather, Vector.get]
  rfl

def _root_.CFDLean.Exec.FV.Internal.periodicOperator [Div α] {S : Type}
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) : SemiDiscrete α (Fin n → S) :=
  let m := mesh width one
  let indices := cellIndex width one
  let traces := lift (m := m) model coordinates reconstruct stencilCells indices (incidenceIndex width one)
  let residual := Internal.fvResidualProfile (m := m) profile model indices (gather model.sub) traces flux
    (fun _ _ tag _ => nomatch tag)
  fvOperator (m := m) model one residual

/-- Assemble the canonical periodic FV operator with the caller's numerical transfer. -/
def periodicOperator [Div α] {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) : SemiDiscrete α (Fin n → S) :=
  Internal.periodicOperator .canonical width one model coordinates reconstruct stencilCells flux

/-- Use one indexed residual for all cell updates in the stage. -/
def _root_.CFDLean.Exec.FV.Internal.advancePeriodicWith [Div α] {S : Type}
    (width : Fin n → α) (one : α) (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (reduce : (Fin n → S) → Vector S n)
    (update : SemiDiscrete α (Fin n → S) → α → α → (Fin n → S) → Fin n → S)
    (time dt : α) (u : Fin n → S) : Vector S n :=
  let m := mesh width one
  let indices := cellIndex width one
  let sides := incidenceIndex width one
  let traces := liftCells (m := m) model coordinates reconstruct stencilCells u
  let faceFlux := transfers (m := m) flux (fun _ _ tag _ => nomatch tag) time (traces.get indices sides)
  let distributed := reduce faceFlux
  let op : SemiDiscrete α (CellField m S) := fvOperator (m := m) model one (fun _ _ => distributed.get)
  Vector.ofFn (update op time dt u)

def _root_.CFDLean.Exec.FV.Internal.periodicScatter {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (flux : Fin n → S) : Vector S n :=
  let indices := cellIndex width one
  let distributed := scatterSlots model indices flux
  Vector.ofFn fun c => distributed[indices.slot c]

/-- Evaluate the canonical residual into indexed storage before carrying out the FE update. -/
def advancePeriodic [Div α] {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (time dt : α) (u : Fin n → S) : Vector S n :=
  Internal.advancePeriodicWith width one model coordinates reconstruct stencilCells flux
    (Internal.periodicScatter width one model) (advanceFV (m := mesh width one) model) time dt u

theorem advancePeriodic_get [Div α] {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (time dt : α) (u : Fin n → S) :
    (advancePeriodic width one model coordinates reconstruct stencilCells flux time dt u).get =
      advanceFV (m := mesh width one) model
        (periodicOperator width one model coordinates reconstruct stencilCells flux) time dt u := by
  have lookup (f : Fin n → S) (c : Fin n) : (Vector.ofFn f).get c = f c := by
    change (Vector.ofFn f)[c.val] = f c
    rw [Vector.getElem_ofFn]
  funext c
  simp only [advancePeriodic, Internal.advancePeriodicWith, Internal.periodicScatter, lookup, periodicOperator,
    Internal.periodicOperator, Internal.fvResidualProfile, fvResidual, Internal.assemble, scatter, lift, liftWithComponents, liftCells, advanceFV, fvOperator]

/-- Store the evaluated cell values so the next stencil reads each stage by index. -/
def periodicRun [Div α] {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → S) : Vector S n :=
  runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ v => advancePeriodic width one model coordinates reconstruct stencilCells flux time dt v.get)
    (fun _ a l b r => Vector.ofFn (blend (m := mesh width one) model a l.get b r.get))
    () () (Vector.ofFn u)

theorem periodicRun_get [Div α] {S : Type} (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → S) :
    (periodicRun width one model coordinates reconstruct stencilCells flux scheme time dt u).get =
      runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
        (fun _ _ _ v => (advancePeriodic width one model coordinates reconstruct stencilCells flux time dt v).get)
        (fun _ => blend (m := mesh width one) model) () () u := by
  have readBack (field : Fin n → S) : (Vector.ofFn field).get = field := by
    funext c
    change (Vector.ofFn field)[c.val] = field c
    rw [Vector.getElem_ofFn]
  unfold periodicRun
  simpa only [readBack] using runTableau_id_map scheme (T := Unit) (fun _ _ _ => ())
    (fun values : Vector S n => values.get) _ _
    (fun _ _ _ v => (advancePeriodic width one model coordinates reconstruct stencilCells flux time dt v).get)
    (fun _ => blend (m := mesh width one) model)
    (fun _ _ _ _ => rfl) (fun _ a l b r => readBack (blend (m := mesh width one) model a l.get b r.get))
    () () (Vector.ofFn u)

def _root_.CFDLean.Exec.FV.Internal.periodicStep [Scalar α] {S : Type} (profile : Internal.ArithmeticProfile)
    (width : Fin n → α) (one : α) (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one))
    (stencilCells : Fin n → Array (Fin n)) (half time dt : α) (u : Fin n → S) : Fin n → S :=
  let flux := Internal.rusanovProfile profile model coordinates half
  let op := Internal.periodicOperator profile width one model coordinates reconstruct stencilCells flux
  Internal.advanceProfile (m := mesh width one) profile model coordinates op time dt u

def _root_.CFDLean.Exec.FV.Internal.advanceIndexedProfile [Scalar α] {S : Type}
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (time dt : α) (u : Fin n → S) : Vector S n :=
  let reduce (transfers : Fin n → S) := match profile with
    | .canonical =>
      Internal.periodicScatter width one model transfers
    | .uniformBurgers | .gradedBurgersMUSCL | .fv1d =>
      let values := Vector.ofFn transfers
      Vector.ofFn fun c => model.sub (values.get c) (values.get (prevIdx c))
  Internal.advancePeriodicWith width one model coordinates reconstruct stencilCells flux reduce
    (Internal.advanceProfile (m := mesh width one) profile model coordinates) time dt u

theorem advanceIndexedProfile_get_with [Scalar α] {S : Type} (profile : Internal.ArithmeticProfile)
    (width : Fin n → α) (one : α) (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (flux : NumericalTransfer α S) (time dt : α) (u : Fin n → S) :
    (Internal.advanceIndexedProfile profile width one model coordinates reconstruct stencilCells flux time dt u).get =
      Internal.advanceProfile (m := mesh width one) profile model coordinates
        (Internal.periodicOperator profile width one model coordinates reconstruct stencilCells flux) time dt u := by
  have lookup (f : Fin n → S) (c : Fin n) : (Vector.ofFn f).get c = f c := by
    change (Vector.ofFn f)[c.val] = f c
    rw [Vector.getElem_ofFn]
  funext c
  cases profile <;> simp only [Internal.advanceIndexedProfile, Internal.advancePeriodicWith, Internal.periodicScatter,
    lookup, Internal.periodicOperator, Internal.fvResidualProfile, fvResidual, Internal.assemble,
    scatter, lift, Internal.advanceProfile, advanceFV, fvOperator, gather_apply] <;> rfl

theorem advanceIndexedProfile_get [Scalar α] {S : Type} (profile : Internal.ArithmeticProfile)
    (width : Fin n → α) (one : α) (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencilCells : Fin n → Array (Fin n))
    (half time dt : α) (u : Fin n → S) :
    (Internal.advanceIndexedProfile profile width one model coordinates reconstruct stencilCells
      (Internal.rusanovProfile profile model coordinates half) time dt u).get =
      Internal.periodicStep profile width one model coordinates reconstruct stencilCells half time dt u :=
  advanceIndexedProfile_get_with _ _ _ _ _ _ _ _ _ _ _

theorem lift_pair {S : Type} (width : Fin n → α) (one : α) (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one)) (stencil : Fin n → Array (Fin n))
    (u : Fin n → S) (cell : Fin n) (side : Bool) (hMap : model.variableMap = none) :
    let raw (b : Bool) := coordinates.pack fun k =>
      reconstruct (fun j => coordinates.unpack (u j) k) cell (cell, b)
    lift (m := mesh width one) model coordinates reconstruct stencil
      (cellIndex width one) (incidenceIndex width one) u (cell, side) =
      if model.testAdmissible (raw false) && model.testAdmissible (raw true)
        then raw side else u cell := by
  rw [lift_apply]
  unfold Internal.cellTraces Internal.cellTracesWithComponents
  rw [hMap]
  let raw (b : Bool) := coordinates.pack fun k =>
    reconstruct (fun j => coordinates.unpack (u j) k) cell (cell, b)
  have both : (#[raw false, raw true] : Array S).all model.testAdmissible =
      (model.testAdmissible (raw false) && model.testAdmissible (raw true)) := by
    change ([raw false, raw true].toArray).all model.testAdmissible = _
    simp
  change (if (#[raw false, raw true] : Array S).all model.testAdmissible then
      #v[raw false, raw true] else Vector.replicate 2 (u cell)).get
      ⟨if side then 1 else 0, by cases side <;> decide⟩ =
    if model.testAdmissible (raw false) && model.testAdmissible (raw true) then raw side else u cell
  rw [both]
  cases side <;> split <;> rfl

theorem next_previous (i : Fin n) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have positive : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have within : 1 ≤ i.val + n := Nat.le_trans (Nat.succ_le_of_lt positive) (Nat.le_add_left _ _)
  simp only [nextIdx, prevIdx]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel within, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Advance stored periodic cells using ordered transfers and the supplied width at each cell. -/
def advanceArray {S : Type} [Div α] (sub : S → S → S) (scale : α → S → S)
    (dt : α) (width : Fin n → α) (transfer : Fin n → S) (state : Fin n → S) : Array S :=
  let transfers := Vector.ofFn transfer
  let residual := gather sub transfers.get
  Array.ofFn fun i => sub (state i) (scale (dt / width i) (residual i))

omit [Add α] [Zero α] in
theorem advanceArray_eq {S : Type} [Div α] (sub : S → S → S) (scale : α → S → S)
    (dt : α) (width : Fin n → α) (transfer : Fin n → S) (state : Fin n → S) :
    advanceArray sub scale dt width transfer state =
      Array.ofFn (fun i => sub (state i) (scale (dt / width i) (gather sub transfer i))) := by
  have transfers : (Vector.ofFn transfer).get = transfer := by
    funext i
    change (Vector.ofFn transfer)[i.val] = transfer i
    rw [Vector.getElem_ofFn]
  change (Array.ofFn fun i => sub (state i) (scale (dt / width i) (gather sub (Vector.ofFn transfer).get i))) = _
  rw [transfers]

/-- Advance periodic cells whose two traces are their stored state. -/
@[inline] def advanceFirstOrderArray {S : Type} [Div α] (sub : S → S → S) (scale : α → S → S)
    (transfer : S → S → S) (dt : α) (old : Array S) (width : Fin old.size → α) : Array S :=
  advanceArray sub scale dt width (fun i => transfer old[i] old[nextIdx i]) (fun i => old[i])

omit [Add α] [Zero α] in
@[simp] theorem size_advanceFirstOrderArray {S : Type} [Div α]
    (sub : S → S → S) (scale : α → S → S) (transfer : S → S → S)
    (dt : α) (old : Array S) (width : Fin old.size → α) :
    (advanceFirstOrderArray sub scale transfer dt old width).size = old.size :=
  Array.size_ofFn

omit [Add α] [Zero α] in
theorem advanceFirstOrderArray_eq {S : Type} [Div α]
    (sub : S → S → S) (scale : α → S → S) (transfer : S → S → S)
    (dt : α) (old : Array S) (width : Fin old.size → α) :
    advanceFirstOrderArray sub scale transfer dt old width =
      Array.ofFn (fun i : Fin old.size =>
        sub old[i] (scale (dt / width i) (sub (transfer old[i] old[nextIdx i])
          (transfer old[prevIdx i] old[i])))) := by
  unfold advanceFirstOrderArray
  rw [advanceArray_eq]
  apply congrArg Array.ofFn
  funext i
  rw [gather_apply]
  have previousRight : old[nextIdx (prevIdx i)] = old[i] :=
    congrArg (fun j : Fin old.size => old[j]) (next_previous i)
  rw [previousRight]

/-- Advance periodic cells from their reconstructed left and right traces. -/
@[inline] def advanceReconstructedArray {S : Type} [Div α] (sub : S → S → S) (scale : α → S → S)
    (transfer : S → S → S) (dt : α) (old : Array S) (width : Fin old.size → α)
    (traces : Fin old.size → S × S) : Array S :=
  let pairs := Vector.ofFn traces
  advanceArray sub scale dt width
    (fun i => transfer (pairs.get i).2 (pairs.get (nextIdx i)).1) (fun i => old[i])

omit [Add α] [Zero α] in
theorem advanceFirstOrderArray_eq_reconstructed {S : Type} [Div α]
    (sub : S → S → S) (scale : α → S → S) (transfer : S → S → S)
    (dt : α) (old : Array S) (width : Fin old.size → α) :
    advanceFirstOrderArray sub scale transfer dt old width =
      advanceReconstructedArray sub scale transfer dt old width (fun i => (old[i], old[i])) := by
  unfold advanceFirstOrderArray advanceReconstructedArray
  congr 1
  funext i
  simp [Vector.get]
  rfl

end CFDLean.Exec.FV.Periodic1D

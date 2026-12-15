import CFDLean.Exec.FixedMesh
import CFDLean.Exec.FV.Kernel

/-! A shared FV view of ordered interior and boundary records. -/

namespace CFDLean.Exec.FV.Indexed2D

abbrev Face (ni nb : Nat) := Fin ni ⊕ Fin nb

/-- Each interior face has two incidences and each exterior face has one. -/
abbrev Incidence (ni nb : Nat) := (Fin ni × Bool) ⊕ Fin nb

/-- The caller provides topology consistent with the accepted face areas and volumes.
Geometric refinement and mesh readers establish that correspondence. -/
structure Topology (α : Type) (n ni nb : Nat) where
  Node : Type
  Edge : Type
  nodePosition : Node → Mesh2D.Area α
  cellNodes : Fin n → Array Node
  faceEdges : Face ni nb → Array Edge

variable {α : Type} {n ni nb : Nat}

def incidentCell (records : Mesh2D.Mesh α n ni nb) : Incidence ni nb → Fin n
  | .inl (f, false) => records.interior[f].owner
  | .inl (f, true) => records.interior[f].neighbor
  | .inr f => records.boundary[f].1

private def allIncidences (ni nb : Nat) : Array (Incidence ni nb) :=
  (Array.ofFn fun f : Fin ni => Sum.inl (f, false)) ++
    (Array.ofFn fun f : Fin ni => Sum.inl (f, true)) ++
    (Array.ofFn fun f : Fin nb => Sum.inr f)

private theorem mem_allIncidences (i : Incidence ni nb) : i ∈ allIncidences ni nb := by
  simp only [allIncidences, Array.mem_append, Array.mem_ofFn]
  rcases i with ⟨f, side⟩ | f
  · cases side
    · exact .inl (.inl ⟨f, rfl⟩)
    · exact .inl (.inr ⟨f, rfl⟩)
  · exact .inr ⟨f, rfl⟩

private def pushIncidence (records : Mesh2D.Mesh α n ni nb)
    (rows : Vector (Array (Incidence ni nb)) n) (i : Incidence ni nb) :
    Vector (Array (Incidence ni nb)) n :=
  let cell := incidentCell records i
  rows.set cell (rows[cell].push i)

private theorem mem_pushIncidence (records : Mesh2D.Mesh α n ni nb)
    (rows : Vector (Array (Incidence ni nb)) n) (i target : Incidence ni nb) :
    target ∈ (pushIncidence records rows i)[incidentCell records target] ↔
      target ∈ rows[incidentCell records target] ∨ target = i := by
  dsimp only [pushIncidence]
  simp only [Fin.getElem_fin, Vector.getElem_set]
  by_cases same : (incidentCell records i).val = (incidentCell records target).val
  · have hc : incidentCell records i = incidentCell records target := Fin.ext same
    simp only [ite_true, Array.mem_push, hc]
  · have different : target ≠ i := fun h => same (congrArg (fun x => (incidentCell records x).val) h.symm)
    simp only [same, ite_false, different, or_false]

private theorem mem_fold (records : Mesh2D.Mesh α n ni nb) (todo : List (Incidence ni nb))
    (rows : Vector (Array (Incidence ni nb)) n) (target : Incidence ni nb) :
    target ∈ (todo.foldl (pushIncidence records) rows)[incidentCell records target] ↔
      target ∈ rows[incidentCell records target] ∨ target ∈ todo := by
  induction todo generalizing rows with
  | nil => simp
  | cons i todo ih => simp only [List.foldl_cons, ih, mem_pushIncidence, List.mem_cons, or_assoc]

/-- Build each cell row by visiting each incidence once. -/
private def incidenceRows (records : Mesh2D.Mesh α n ni nb) : Vector (Array (Incidence ni nb)) n :=
  (allIncidences ni nb).foldl (pushIncidence records) (Vector.replicate n #[])

private theorem mem_incidenceRows (records : Mesh2D.Mesh α n ni nb) (i : Incidence ni nb) :
    i ∈ (incidenceRows records)[incidentCell records i] := by
  unfold incidenceRows
  rw [← Array.foldl_toList, mem_fold]
  exact .inr (Array.mem_toList_iff.mpr (mem_allIncidences i))

private def faces (ni nb : Nat) : Array (Face ni nb) :=
  (Array.ofFn (id : Fin ni → Fin ni)).map Sum.inl ++
    (Array.ofFn (id : Fin nb → Fin nb)).map Sum.inr

/-- Keep the legacy interior-then-exterior face order and supply node geometry separately. -/
abbrev mesh (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb) : Mesh α :=
  let rows := incidenceRows records
  { Cell := Fin n
    Face := Face ni nb
    Edge := topology.Edge
    Node := topology.Node
    Incidence := Incidence ni nb
    Point := Mesh2D.Area α
    Area := Mesh2D.Area α
    BoundaryTag := Fin nb
    cells := Array.ofFn id
    orderedFaces := faces ni nb
    nodePosition := topology.nodePosition
    cellNodes := topology.cellNodes
    faceEdges := topology.faceEdges
    measure := records.volume.get
    area := fun
      | .inl f => records.interior[f].area
      | .inr f => records.boundary[f].2
    incidentCell := incidentCell records
    incidences := rows.get
    owner := fun
      | .inl f => .inl (f, false)
      | .inr f => .inr f
    neighbor := fun
      | .inl f => .inl (.inl (f, true))
      | .inr f => .inr f }

/-- Face endpoint equality determines the complete ordered incidence row independently of geometry. -/
theorem incidences_eq_of_incidentCell {α β : Type} {n ni nb : Nat}
    (l : Mesh2D.Mesh α n ni nb) (r : Mesh2D.Mesh β n ni nb)
    (lt : Topology α n ni nb) (rt : Topology β n ni nb)
    (same : ∀ i, incidentCell l i = incidentCell r i) (c : Fin n) :
    (mesh l lt).incidences c = (mesh r rt).incidences c := by
  have pushes : pushIncidence l = pushIncidence r := by
    funext row i
    exact congrArg (fun c : Fin n => row.set c.val ((row.get c).push i)) (same i)
  change (incidenceRows l).get c = (incidenceRows r).get c
  simp only [incidenceRows, pushes]

def cellIndex (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb) :
    CellIndex (mesh records topology) where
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

def incidenceIndex (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb) :
    IncidenceIndex (mesh records topology) :=
  let m := mesh records topology
  let slot (i : m.Incidence) : Fin (m.incidences (m.incidentCell i)).size :=
    ⟨(m.incidences (m.incidentCell i)).findIdx (· == i),
      Array.findIdx_lt_size_of_exists ⟨i, mem_incidenceRows records i, by simp⟩⟩
  { slot
    incidence_at_slot := fun i => eq_of_beq (Array.findIdx_getElem (w := (slot i).isLt)) }

private theorem insideFold {X : Type}
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (ownerOp neighborOp : X → X → X) (v : Vector X (mesh records topology).cells.size)
    (f : Fin ni) (x : X) :
    Internal.updateIncidentCells (m := mesh records topology) ownerOp neighborOp
      (cellIndex records topology) v (.inl f) x =
      let inside := records.interior[f]
      (v.set inside.owner (ownerOp v[inside.owner] x)).set
        inside.neighbor (neighborOp v[inside.neighbor] x) := by
  let inside := records.interior[f]
  change ((v.set inside.owner (ownerOp v[inside.owner] x)).set inside.neighbor
    (neighborOp (v.set inside.owner (ownerOp v[inside.owner] x))[inside.neighbor] x)) = _
  simp only [Fin.getElem_fin, Vector.getElem_set, Fin.val_ne_of_ne inside.distinct, ite_false]
  rfl

private theorem outsideFold {X : Type}
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (ownerOp neighborOp : X → X → X) (v : Vector X (mesh records topology).cells.size)
    (f : Fin nb) (x : X) :
    Internal.updateIncidentCells (m := mesh records topology) ownerOp neighborOp
      (cellIndex records topology) v (.inr f) x =
      v.set records.boundary[f].1 (ownerOp v[records.boundary[f].1] x) := rfl

/-- Attach values in the two legacy face slot types to the combined face view. -/
def faceValues {X : Type} (inside : Fin ni → X) (outside : Fin nb → X) : Face ni nb → X
  | .inl f => inside f
  | .inr f => outside f

/-- Image of the shared incidence fold on the legacy distinct-owner/neighbor records. -/
theorem incidenceFold_eq {X : Type}
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (ownerOp neighborOp : X → X → X) (initialValue : X)
    (inside : Fin ni → X) (outside : Fin nb → X) :
    let m := mesh records topology
    let result := m.orderedFaces.foldl (fun values face =>
      Internal.updateIncidentCells (m := m) ownerOp neighborOp (cellIndex records topology) values face
        (faceValues inside outside face))
      (Vector.replicate m.cells.size initialValue)
    let interior := Fin.foldl ni (fun (values : Vector X n) f =>
      let face := records.interior[f]
      (values.set face.owner (ownerOp values[face.owner] (inside f))).set
        face.neighbor (neighborOp values[face.neighbor] (inside f))) (Vector.replicate n initialValue)
    let exterior := Fin.foldl nb (fun values f =>
      let owner := records.boundary[f].1
      values.set owner (ownerOp values[owner] (outside f))) interior
    result.toArray = exterior.toArray := by
  dsimp only
  change Vector.toArray ((faces ni nb).foldl _ (_ : Vector X (mesh records topology).cells.size)) = _
  simp only [faces, ← Array.foldl_toList, Array.toList_append, Array.toList_map,
    Array.toList_ofFn, List.foldl_append, List.foldl_map, Fin.foldl_eq_finRange_foldl, List.finRange]
  simp only [insideFold, outsideFold, faceValues]
  let slotCount : (mesh records topology).cells.size = n := by simp
  let castSlots (v : Vector X n) := v.cast slotCount.symm
  let initial : Vector X n := Vector.replicate n initialValue
  have castStart : castSlots initial = Vector.replicate (mesh records topology).cells.size initialValue := by
    apply Vector.ext
    intro i hi
    simp [castSlots, initial]
  let interiorUpdate (v : Vector X n) (f : Fin ni) :=
    let face := records.interior[f]
    (v.set face.owner (ownerOp v[face.owner] (inside f))).set face.neighbor (neighborOp v[face.neighbor] (inside f))
  let exteriorUpdate (v : Vector X n) (f : Fin nb) :=
    let owner := records.boundary[f].1
    v.set owner (ownerOp v[owner] (outside f))
  have insideCommutes (v : Vector X n) (f : Fin ni) :
      let face := records.interior[f]
      ((castSlots v).set face.owner (ownerOp (castSlots v)[face.owner] (inside f))).set
        face.neighbor (neighborOp (castSlots v)[face.neighbor] (inside f)) = castSlots (interiorUpdate v f) := by
    cases v
    rfl
  have outsideCommutes (v : Vector X n) (f : Fin nb) :
      let owner := records.boundary[f].1
      (castSlots v).set owner (ownerOp (castSlots v)[owner] (outside f)) = castSlots (exteriorUpdate v f) := by
    cases v
    rfl
  rw [← castStart, List.foldl_hom castSlots insideCommutes, List.foldl_hom castSlots outsideCommutes]
  rfl

/-- The shared signed scatter preserves the legacy fold on records with distinct interior endpoints.
The equality does not assume commutativity. -/
theorem scatter_eqGeneric {X : Type} [Zero X] [Add X] [Sub X]
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (model : Model α (Mesh2D.Area α) X)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (inside : Vector X ni) (outside : Vector X nb) :
    (scatterSlots (m := mesh records topology) model (cellIndex records topology)
      (fun | .inl f => inside[f] | .inr f => outside[f])).toArray =
        (Mesh2D.scatter records inside outside).toArray := by
  calc
    _ = (scatterSlots (m := mesh records topology) model (cellIndex records topology)
      (faceValues (fun f => inside[f]) (fun f => outside[f]))).toArray := by
        congr 2
        funext face
        cases face <;> rfl
    _ = _ := by
      simp only [scatterSlots, Internal.addFace, hZero, hAdd, hSub]
      exact incidenceFold_eq records topology (· + ·) (· - ·) 0 (fun f => inside[f]) (fun f => outside[f])

end CFDLean.Exec.FV.Indexed2D

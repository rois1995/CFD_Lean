import CFDLean.Exec.FixedMesh
import CFDLean.Exec.FV.Kernel

/-! A shared FV view of ordered interior and boundary records. -/

namespace CFDLean.Exec.FV.Indexed2D

abbrev Face (ni nb : Nat) := Fin ni ⊕ Fin nb

/-- Each interior face has two incidences and each exterior face has one. -/
abbrev Incidence (ni nb : Nat) := (Fin ni × Bool) ⊕ Fin nb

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
    (model : Model α (Mesh2D.Area α) X) (v : Vector X (mesh records topology).cells.size)
    (f : Fin ni) (x : X) :
    Internal.addFace (m := mesh records topology) model (cellIndex records topology) v (.inl f) x =
      let inside := records.interior[f]
      (v.set inside.owner (model.add v[inside.owner] x)).set
        inside.neighbor (model.sub v[inside.neighbor] x) := by
  let inside := records.interior[f]
  change ((v.set inside.owner (model.add v[inside.owner] x)).set inside.neighbor
    (model.sub (v.set inside.owner (model.add v[inside.owner] x))[inside.neighbor] x)) = _
  simp only [Fin.getElem_fin, Vector.getElem_set, Fin.val_ne_of_ne inside.distinct, ite_false]
  rfl

private theorem outsideFold {X : Type}
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (model : Model α (Mesh2D.Area α) X) (v : Vector X (mesh records topology).cells.size)
    (f : Fin nb) (x : X) :
    Internal.addFace (m := mesh records topology) model (cellIndex records topology) v (.inr f) x =
      v.set records.boundary[f].1 (model.add v[records.boundary[f].1] x) := rfl

/-- The shared signed scatter preserves the complete legacy face fold without a commutativity premise. -/
theorem scatter_eqGeneric {X : Type} [Zero X] [Add X] [Sub X]
    (records : Mesh2D.Mesh α n ni nb) (topology : Topology α n ni nb)
    (model : Model α (Mesh2D.Area α) X)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (inside : Vector X ni) (outside : Vector X nb) :
    (scatterSlots (m := mesh records topology) model (cellIndex records topology)
      (fun | .inl f => inside[f] | .inr f => outside[f])).toArray =
        (Mesh2D.scatter records inside outside).toArray := by
  unfold scatterSlots Mesh2D.scatter
  change Vector.toArray ((faces ni nb).foldl _ (_ : Vector X (mesh records topology).cells.size)) = _
  simp only [faces, ← Array.foldl_toList, Array.toList_append, Array.toList_map,
    Array.toList_ofFn, List.foldl_append, List.foldl_map, Fin.foldl_eq_finRange_foldl, List.finRange]
  simp only [insideFold, outsideFold, hZero, hAdd, hSub]
  let slotCount : (mesh records topology).cells.size = n := by simp
  let castSlots (v : Vector X n) := v.cast slotCount.symm
  let initial : Vector X n := Vector.replicate n 0
  have castStart : castSlots initial = Vector.replicate (mesh records topology).cells.size 0 := by
    apply Vector.ext
    intro i hi
    simp [castSlots, initial]
  let interiorUpdate (v : Vector X n) (f : Fin ni) :=
    let face := records.interior[f]
    (v.set face.owner (v[face.owner] + inside[f])).set face.neighbor (v[face.neighbor] - inside[f])
  let exteriorUpdate (v : Vector X n) (f : Fin nb) :=
    let owner := records.boundary[f].1
    v.set owner (v[owner] + outside[f])
  have insideCommutes (v : Vector X n) (f : Fin ni) :
      let face := records.interior[f]
      ((castSlots v).set face.owner ((castSlots v)[face.owner] + inside[f])).set
        face.neighbor ((castSlots v)[face.neighbor] - inside[f]) = castSlots (interiorUpdate v f) := by
    cases v
    rfl
  have outsideCommutes (v : Vector X n) (f : Fin nb) :
      let owner := records.boundary[f].1
      (castSlots v).set owner ((castSlots v)[owner] + outside[f]) = castSlots (exteriorUpdate v f) := by
    cases v
    rfl
  rw [← castStart, List.foldl_hom castSlots insideCommutes, List.foldl_hom castSlots outsideCommutes]
  rfl

end CFDLean.Exec.FV.Indexed2D

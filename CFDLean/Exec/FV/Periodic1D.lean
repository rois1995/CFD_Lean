import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.MusclKernel

/-! The periodic line as a runtime mesh with separate left and right incidence slots. -/

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} {n : Nat} [Add α] [Zero α]

def mesh (width : Fin n → α) (unitArea : α) : Mesh α where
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
  slot := fun i => ⟨i.val, by simpa [mesh] using i.isLt⟩
  cell_at_slot := by
    intro i
    change (Array.ofFn (id : Fin n → Fin n))[i.val]'(by simpa using i.isLt) = i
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

end CFDLean.Exec.FV.Periodic1D

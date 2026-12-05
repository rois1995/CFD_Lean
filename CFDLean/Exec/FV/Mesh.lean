/-! Runtime mesh and discrete-space views shared by the finite-volume operators. -/

namespace CFDLean.Exec.FV

structure Mesh (α : Type) where
  Cell : Type
  Face : Type
  Edge : Type
  Node : Type
  Incidence : Type
  Point : Type
  Area : Type
  BoundaryTag : Type
  cells : Array Cell
  orderedFaces : Array Face
  nodePosition : Node → Point
  cellNodes : Cell → Array Node
  faceEdges : Face → Array Edge
  measure : Cell → α
  area : Face → Area
  incidentCell : Incidence → Cell
  incidences : Cell → Array Incidence
  owner : Face → Incidence
  neighbor : Face → Sum Incidence BoundaryTag

structure Space {α : Type} (m : Mesh α) where
  Dof : Type
  LocalDof : m.Cell → Type
  localDofs : (cell : m.Cell) → Array (LocalDof cell)
  restriction : (cell : m.Cell) → LocalDof cell → Array (Dof × α)

abbrev Field {α : Type} (m : Mesh α) (s : Space m) (U : Type) := s.Dof → U

abbrev RunState (α U : Type) := Σ m : Mesh α, Σ s : Space m, Field m s U

abbrev CellField {α : Type} (m : Mesh α) (S : Type) := m.Cell → S

def cellSpace {α : Type} (m : Mesh α) (one : α) : Space m where
  Dof := m.Cell
  LocalDof := fun _ => Unit
  localDofs := fun _ => #[()]
  restriction := fun cell _ => #[(cell, one)]

/-- The order on cells used by arrays. The laws rule out dropping or aliasing a cell in scatter. -/
structure CellIndex {α : Type} (m : Mesh α) where
  slot : m.Cell → Fin m.cells.size
  cell_at_slot : ∀ cell, m.cells[slot cell] = cell
  slot_of_cell : ∀ slotIndex : Fin m.cells.size, slot m.cells[slotIndex] = slotIndex

structure Stencil {α : Type} (m : Mesh α) (Geometry : Type) where
  samples : m.Cell → Array m.Cell
  geometry : m.Cell → Geometry

end CFDLean.Exec.FV

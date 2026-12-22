import CaseFile.Indexed
import CFDLean.Exec.FV.Indexed2D

namespace CaseFile.Indexed

open CFDLean.Exec.FV CFDLean.Exec.Mesh2D

/-- An indexed face record represents one oriented edge of the finite-volume mesh. -/
def vertexTopology {α : Type} [Inhabited α] {n ni nb : Nat}
    (vertices : Fin n → Array (Area α)) : Indexed2D.Topology α n ni nb where
  Node := Fin n × Nat
  Edge := Indexed2D.Face ni nb
  nodePosition := fun (cell, vertex) => (vertices cell)[vertex]!
  cellNodes := fun cell => Array.ofFn fun vertex : Fin (vertices cell).size => (cell, vertex.val)
  faceEdges := fun face => #[face]

def Records.topology (r : Records) :
    Indexed2D.Topology Float r.cells.size r.faces.size r.boundaries.size :=
  vertexTopology (fun i => r.cells[i].vertices)

theorem indexed_topology_observations_eq (r : Records) :
    (∀ i v, r.topology.nodePosition (i, v) = r.cells[i].vertices[v]!) ∧
    (∀ i, r.topology.cellNodes i =
      Array.ofFn (fun j : Fin r.cells[i].vertices.size => (i, j.val))) ∧
    (∀ f, r.topology.faceEdges f = #[f]) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end CaseFile.Indexed

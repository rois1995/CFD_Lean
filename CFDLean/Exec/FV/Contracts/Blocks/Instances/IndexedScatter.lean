import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.FV.Indexed2D

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

variable {α S : Type} {n ni nb : ℕ} [AddCommGroup S]

theorem indexed_scatter_agrees (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb)
    (inside : Mesh2D.Values S ni) (outside : Mesh2D.Values S nb) (c : Fin n) :
    (Mesh2D.scatter records inside outside)[c] =
      ∑ k ∈ contrib (Indexed2D.mesh records topology) c,
        k.orient (Indexed2D.faceValues inside.get outside.get k.face) := by
  let m := Indexed2D.mesh records topology
  let indices := Indexed2D.cellIndex records topology
  simp only [Contribution.orient]
  rw [← orderedIncidenceFold_eq_sum indices Neg.neg]
  symm
  change (m.orderedFaces.foldl (fun acc f =>
    Internal.updateIncidentCells (· + ·) (fun old x => old + -x) indices acc f
      (Indexed2D.faceValues inside.get outside.get f))
    (Vector.replicate _ 0)).toArray[c.val]'(by simp [m]) = _
  apply getElem_congr_coll
  simp only [← sub_eq_add_neg]
  exact Indexed2D.incidenceFold_eq records topology (· + ·) (· - ·) 0
    (fun f => inside[f]) (fun f => outside[f])

end CFDLean.Exec.FV.Contracts.Blocks

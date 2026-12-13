import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.FV.Indexed2D

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

variable {α S : Type} {n ni nb : ℕ} [AddCommGroup S]

theorem indexed_scatter_agrees (records : Mesh2D.Mesh α n ni nb)
    (topology : Indexed2D.Topology α n ni nb)
    (model : Model α ((Indexed2D.mesh records topology).Area) S)
    (zero : model.zero = 0) (add : model.add = (· + ·)) (sub : model.sub = (· - ·))
    (inside : Mesh2D.Values S ni) (outside : Mesh2D.Values S nb) (c : Fin n) :
    (Mesh2D.scatter records inside outside)[c] =
      ∑ k ∈ contrib (Indexed2D.mesh records topology) c,
        k.orient (Indexed2D.faceValues inside.get outside.get k.face) := by
  let m := Indexed2D.mesh records topology
  let indices := Indexed2D.cellIndex records topology
  rw [← scatter_eq_signedSum model indices zero add sub]
  symm
  change (scatterSlots (m := m) model indices
    (Indexed2D.faceValues inside.get outside.get)).toArray[c.val]'(by simp [m]) = _
  apply getElem_congr_coll
  simp only [scatterSlots, Internal.addFace, zero, add, sub]
  exact Indexed2D.incidenceFold_eq records topology (· + ·) (· - ·) 0
    (fun f => inside[f]) (fun f => outside[f])

end CFDLean.Exec.FV.Contracts.Blocks

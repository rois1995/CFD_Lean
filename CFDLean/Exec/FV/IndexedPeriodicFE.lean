import CFDLean.Exec.FV.Periodic1D

namespace CFDLean.Exec.FV.Periodic1D

/-- Materialize the indexed FE result with the selected Rusanov arithmetic profile. -/
def advanceIndexedArray {α S : Type} {n : Nat} [Scalar α]
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one))
    (stencilCells : Fin n → Array (Fin n)) (half time dt : α)
    (u : Fin n → S) : Array S :=
  (Internal.advanceIndexedProfile profile width one model coordinates reconstruct stencilCells
    (Internal.rusanovProfile profile model coordinates half) time dt u).toArray

theorem advanceIndexedArray_eq {α S : Type} {n : Nat} [Scalar α]
    (profile : Internal.ArithmeticProfile) (width : Fin n → α) (one : α)
    (model : Model α α S) (coordinates : Components α S)
    (reconstruct : ScalarReconstruction (mesh width one))
    (stencilCells : Fin n → Array (Fin n)) (half time dt : α)
    (u : Fin n → S) :
    advanceIndexedArray profile width one model coordinates reconstruct stencilCells half time dt u =
      Array.ofFn (Internal.periodicStep profile width one model coordinates
        reconstruct stencilCells half time dt u) := by
  unfold advanceIndexedArray
  rw [← advanceIndexedProfile_get]
  apply Array.ext <;> simp [Vector.get]

end CFDLean.Exec.FV.Periodic1D

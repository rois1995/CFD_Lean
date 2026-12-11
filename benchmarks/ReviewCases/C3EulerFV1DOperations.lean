import CFDLean.Exec.E1.EulerInterval

/-! Check the exact operation order used by the Euler 1D arithmetic profile. -/
namespace CFDLean.ReviewCases.C3EulerFV1DOperations

open CFDLean.Exec CFDLean.Exec.FV

variable {α S Area : Type} [Scalar α] {m : Mesh α}

example (model : Model α Area S) (coordinates : Components α S)
    (half one : α) (area : Area) (left right : S) :
    Internal.rusanovProfile .fv1d model coordinates half one area left right =
      model.sub (model.scale half (model.add (model.flux area left) (model.flux area right)))
        (model.scale (model.speed area left right * half) (model.sub right left)) := rfl

example {T : Type} (model : Model α m.Area S) (indices : CellIndex m)
    (ordered : (m.Face → S) → CellField m S)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (state : CellField m S) :
    Internal.fvResidualProfile .fv1d model indices ordered traces flux exterior time state =
      ordered (transfers flux exterior time (traces state)) := rfl

example (model : Model α m.Area S) (coordinates : Components α S)
    (op : SemiDiscrete α (CellField m S)) (time dt : α) (state : CellField m S) (cell : m.Cell) :
    Internal.advanceProfile .fv1d model coordinates op time dt state cell =
      model.sub (state cell) (model.scale (dt / m.measure cell) (op.residual time state cell)) := rfl

example : Internal.ArithmeticProfile.unscaledDifferences .fv1d = false := rfl

example {n : Nat} (width : Fin n → α) (one : α) (model : Model α α S)
    (coordinates : Components α S) (reconstruct : ScalarReconstruction (Periodic1D.mesh width one))
    (stencil : Fin n → Array (Fin n)) (flux : NumericalTransfer α S) (time dt : α) (u : Fin n → S) :
    Internal.advanceIndexedProfile .fv1d width one model coordinates reconstruct stencil flux time dt u =
      Internal.advancePeriodicWith width one model coordinates reconstruct stencil flux
        (fun transfers =>
          let values := Vector.ofFn transfers
          Vector.ofFn fun c => model.sub (values.get c) (values.get (prevIdx c)))
        (advanceFV (m := Periodic1D.mesh width one) model) time dt u := rfl

end CFDLean.ReviewCases.C3EulerFV1DOperations

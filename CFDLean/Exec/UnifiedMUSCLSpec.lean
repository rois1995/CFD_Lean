import CFDLean.Exec.EulerReconstructionRefinement

/-! The exact-real mesh and reconstruction targets of FV1D-U. -/

noncomputable section
namespace CFDLean.Exec.FV1D

open Periodic

/-- The periodic mesh read by the array kernels, with one positive width per cell. -/
def unifiedArrayMesh {n : Nat} (widths : Array ℝ) (hw : widths.size = n)
    (hp : ∀ i : Fin widths.size, 0 < widths[i]) : Mesh1D (Fin n) :=
  ⟨arrayGrid n, fun i => widthAt widths i.val, fun i => by
    rw [widthAt_of_lt _ (hw.symm ▸ i.isLt)]
    exact hp ⟨i.val, hw.symm ▸ i.isLt⟩⟩

/-- The paired conservative MUSCL traces of an owning cell over the reals. -/
def realEulerMusclPair {I : Type} (L : Limiter) (m : Mesh1D I) (γ : ℝ)
    (u : I → EulerState ℝ) (i : I) : EulerState ℝ × EulerState ℝ :=
  let s (k : Fin 3) := CFDLean.FV1D.Nonuniform.slope m L.slopeFn (fun j => u j k) i / 2
  selectEulerPair (positiveState γ) (u i) (fun k => u i k - s k) (fun k => u i k + s k)

/-- The oriented face takes the right endpoint of its owner and the left endpoint of its successor. -/
def realEulerMusclReconstruction {I : Type} (L : Limiter) (m : Mesh1D I) (γ : ℝ) :
    CFDLean.FV1D.Reconstruction m (EulerState ℝ) where
  traces u i := ((realEulerMusclPair L m γ u i).2, (realEulerMusclPair L m γ u (m.grid.next i)).1)

end CFDLean.Exec.FV1D

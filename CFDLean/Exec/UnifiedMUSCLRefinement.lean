import CFDLean.Exec.UnifiedMUSCL
import CFDLean.Exec.EulerReconstructionRefinement

/-! Exact-real interpretation of the FV1D-U Euler MUSCL kernel. -/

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

private theorem triple_eta (f : EulerState ℝ) : triple (f 0) (f 1) (f 2) = f := by
  funext k
  fin_cases k <;> rfl

/-- U-L1. Both selected Euler MUSCL traces agree with the exact-real pair. -/
theorem eulerMusclCell_refines (L : Limiter) (γ : ℝ) (_hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (i : Fin u.size) :
    eulerMusclCell L (positiveState γ) w u i =
      realEulerMusclPair L (unifiedArrayMesh w hw hp) γ (fun j => u[j]) i := by
  rw [eulerMusclCell_eq]
  let m := unifiedArrayMesh w hw hp
  let s (k : Fin 3) := CFDLean.FV1D.Nonuniform.slope m L.slopeFn (fun j => u[j] k) i / 2
  have two : (Scalar.two : ℝ) = 2 := rfl
  have norm (x y z : ℝ) : 2 * x / (y + z) = x / ((y + z) / 2) := by
    rw [div_div_eq_mul_div]
    ring
  have component (k : Fin 3) :
      let v := u.map (fun q => q k)
      let j : Fin v.size := Fin.cast Array.size_map.symm i
      let hs := limiterSlope L (nuBackDiff w v j) (nuFwdDiff w v j) / Scalar.two
      (v[j] - hs, v[j] + hs) = (u[i] k - s k, u[i] k + s k) := by
    simp [nuBackDiff, nuFwdDiff, CFDLean.FV1D.Nonuniform.slope, CFDLean.FV1D.Nonuniform.backDiff,
      CFDLean.FV1D.Nonuniform.fwdDiff, Mesh1D.spacing, m, s, unifiedArrayMesh, arrayGrid,
      Grid.prev, Grid.next, prevIdx, nextIdx, Fin.getElem_fin, two, norm, smul_eq_mul, limiterSlope_eq]
  change selectEulerPair _ _ (triple _ _ _) (triple _ _ _) =
    selectEulerPair _ _ (fun k => u[i] k - s k) (fun k => u[i] k + s k)
  simp only [component]
  exact congrArg₂ (selectEulerPair (positiveState γ) u[i])
    (triple_eta (fun k => u[i] k - s k)) (triple_eta (fun k => u[i] k + s k))

/-- U-L4. Paired fallback protects both endpoints of an admissible owner. -/
theorem eulerMusclCell_admissible (L : Limiter) (γ : ℝ) (_hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (_hw : w.size = u.size) (_hp : ∀ i : Fin w.size, 0 < w[i])
    (i : Fin u.size) (hi : (Euler1D.decode u[i]).Admissible γ) :
    let q := eulerMusclCell L (positiveState γ) w u i
    (Euler1D.decode q.1).Admissible γ ∧ (Euler1D.decode q.2).Admissible γ := by
  rw [eulerMusclCell_eq]
  simp only [← positiveState_iff_m1]
  exact selectEulerPair_valid _ _ _ _ ((positiveState_iff_m1 γ u[i]).2 hi)

end CFDLean.Exec.FV1D

import CFDLean.Exec.UnifiedMUSCL
import CFDLean.Exec.WenoRefinement

/-! Exact-real refinement of the additional FV1D-U Burgers SSP compositions. -/

noncomputable section
namespace CFDLean.Exec

open Periodic
open _root_.CFDLean.Exec.FV1D (samples axpby_samples)

variable {n : ℕ} [NeZero n]

/-- U-B1. The graded first-order SSPRK2 kernel stores the FVNA-F composition. -/
theorem burgersNonuniformSsprk2_refines (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u) :
    burgersNonuniformSsprk2 dt w old =
      samples (Time.SSP.ssprk2 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u) := by
  have half : (Scalar.half : ℝ) = 1 / 2 := rfl
  simp only [burgersNonuniformSsprk2, half]
  rw [burgers_nonuniform_refines dt w hw hp u old hu,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, hu, axpby_samples]
  rfl

/-- U-B1. The graded first-order SSPRK3 kernel stores the FVNA-F composition. -/
theorem burgersNonuniformSsprk3_refines (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u) :
    burgersNonuniformSsprk3 dt w old =
      samples (Time.SSP.ssprk3 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u) := by
  have half : (Scalar.half : ℝ) = 1 / 2 := rfl
  simp only [burgersNonuniformSsprk3, half]
  rw [burgers_nonuniform_refines dt w hw hp u old hu,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, hu, axpby_samples,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, axpby_samples]
  rfl

omit [NeZero n] in
private theorem wenoStage_represents (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoStep ε.val dt w u) ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step
      (FV1D.face FV1D.burgers Scalar.half) dt v) := by
  obtain ⟨hs, hu⟩ := h
  subst hs
  have hf : v = fun i => u[i] := funext fun i => (hu i).symm
  subst v
  have size : (burgersWenoStep ε.val dt w u).size = u.size := Array.size_ofFn
  refine ⟨size, fun i => ?_⟩
  have hi : i.val < (burgersWenoStep ε.val dt w u).size := size.symm ▸ i.isLt
  simpa only [getElem?_pos (burgersWenoStep ε.val dt w u) i.val hi, Option.getD_some] using
    burgersWenoStep_refines ε dt w u hw hp i

omit [NeZero n] in
/-- U-B1. The graded WENO SSPRK2 kernel represents the B-F composition. -/
theorem burgersWenoSsprk2_refines (_hn : 0 < n) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ) (_hdt : 0 ≤ dt)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoSsprk2 ε.val dt w u) (Time.SSP.ssprk2
      ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step (FV1D.face FV1D.burgers Scalar.half) dt) v) :=
  axpby_refines _ _ h (wenoStage_represents w hw hp ε dt (wenoStage_represents w hw hp ε dt h))

end CFDLean.Exec

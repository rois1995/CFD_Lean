import CFDLean.Exec.UnifiedMUSCL
import CFDLean.Exec.UnifiedMUSCLSpec
import CFDLean.Exec.FV1DUnifiedSSPSpec

/-! Independent FV1D-U refinement statements for the Euler MUSCL and Burgers SSP array kernels. -/

noncomputable section
namespace CFDLean.Verification.FV1DUnifiedChallenge

open CFDLean.Periodic
open CFDLean.Exec
open CFDLean.Exec.FV1D (EulerState eulerMusclStep positiveState realEulerMusclReconstruction
  unifiedArrayMesh samples ReconstructionOption MeshOption EulerFieldAdmissible eulerForwardEuler
  eulerBlend eulerSsprk2Step eulerSsprk3Step realEulerForwardEuler)

abbrev EulerMusclStepRefines : Prop :=
  ∀ (L : Limiter) (γ dt : ℝ) (_hg : 1 < γ) (_hdt : 0 ≤ dt)
    (w : Array ℝ) (u : Array (EulerState ℝ)) (_hn : 0 < u.size)
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (_ha : ∀ i : Fin u.size, (Euler1D.decode u[i]).Admissible γ),
    eulerMusclStep L γ Real.sqrt (positiveState γ) dt w u =
      Array.ofFn ((realEulerMusclReconstruction L (unifiedArrayMesh w hw hp) γ).step
        (CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)) dt (fun i => u[i]))

abbrev BurgersGradedRk2Refines : Prop :=
  ∀ {n : ℕ} [NeZero n] (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u),
    burgersNonuniformSsprk2 dt w old =
      samples (Time.SSP.ssprk2 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u)

abbrev BurgersGradedRk3Refines : Prop :=
  ∀ {n : ℕ} [NeZero n] (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u),
    burgersNonuniformSsprk3 dt w old =
      samples (Time.SSP.ssprk3 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u)

abbrev BurgersWenoRk2Refines : Prop :=
  ∀ {n : ℕ} (_hn : 0 < n) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ) (_hdt : 0 ≤ dt)
    {u : Array ℝ} {v : Fin n → ℝ} (_h : Represents u v),
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoSsprk2 ε.val dt w u) (Time.SSP.ssprk2
      ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step
        (CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed) dt) v)

abbrev EulerSsprk2Refines : Prop :=
  ∀ {n : Nat} (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (_hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (U : Fin n → EulerState ℝ)
    (_h₀ : EulerFieldAdmissible γ (Array.ofFn U))
    (_h₁ : EulerFieldAdmissible γ (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U))),
    eulerSsprk2Step r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U) =
      Array.ofFn (Time.SSP.ssprk2 (realEulerForwardEuler r hε
        (unifiedArrayMesh (mesh.toWidths n) hm.1 hm.2) γ dt) U)

abbrev EulerSsprk3Refines : Prop :=
  ∀ {n : Nat} (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (_hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (U : Fin n → EulerState ℝ)
    (_h₀ : EulerFieldAdmissible γ (Array.ofFn U))
    (_h₁ : EulerFieldAdmissible γ (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U)))
    (_h₂ : let u := Array.ofFn U
      let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
      EulerFieldAdmissible γ (eulerBlend Scalar.threeQuarters u Scalar.quarter (E (E u)))),
    eulerSsprk3Step r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U) =
      Array.ofFn (Time.SSP.ssprk3 (realEulerForwardEuler r hε
        (unifiedArrayMesh (mesh.toWidths n) hm.1 hm.2) γ dt) U)

end CFDLean.Verification.FV1DUnifiedChallenge

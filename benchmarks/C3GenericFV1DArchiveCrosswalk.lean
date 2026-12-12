import Lean.Elab.Command
import Lean.Data.Json
import CFDLean.Exec.FV1DRefinement
import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.UnifiedBurgersRefinement
import CFDLean.Exec.WenoRefinement

/-! The exact types recorded by the baseline inventory, reconstructed using
the successors while the archived API and the shared operator both exist. -/

noncomputable section
namespace CFDLean.Verification.GenericFV1DArchiveCrosswalk

open CFDLean.Exec Periodic
open _root_.CFDLean.Exec.FV1D

theorem burgers_legacyFace_eq_real :
    _root_.CFDLean.Exec.FV1D.face burgers (Scalar.half : ℝ) =
      _root_.CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed :=
  funext fun L => funext fun R => burgers_sharedFace_eq_real L R

theorem stepArray_eq_shared {α S : Type} [Mul α] [Div α]
    (M : Model α S) (half dx dt : α) (old : Array S) :
    stepArray M half dx dt old =
      FV.Periodic1D.advanceFirstOrderArray M.sub M.scale
        (fun L R => FV.rusanov (M.toShared L (fun _ => true)) half () L R) dt old (fun _ => dx) :=
  firstOrderArray_eq_shared M half dt old (fun _ => dx)

section

variable {n : ℕ} [NeZero n]

theorem burgers_stepArray_eq_shared (dx dt : ℝ) (old : Array ℝ) :
    stepArray burgers (1/2) dx dt old = Compatibility.uniformBurgersFirstOrder dx dt old := by
  rw [stepArray_eq_shared]
  exact _root_.CFDLean.Exec.FV1D.burgers_stepArray_eq_shared dx dt old

theorem burgers_stepArray_refines (dx dt : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u) :
    stepArray burgers (1/2) dx dt old = samples (Burgers.Schemes.RusanovForwardEuler.step dx dt u) := by
  rw [stepArray_eq_shared]
  exact _root_.CFDLean.Exec.FV1D.burgers_stepArray_refines dx dt hdx hdt u old hu

theorem euler_refines (γ dx dt : ℝ) (_hg : 1 < γ) (_hdx : 0 < dx) (_hdt : 0 ≤ dt)
    (u : ZMod n → Conservative 1) (_hadm : ∀ j, (u j).Admissible γ) (old : Array (EulerState ℝ))
    (hu : old = samples (fun j => Euler1D.encode (u j))) :
    stepArray (euler 1 2 γ abs Real.sqrt max) (1/2) dx dt old =
      samples (fun j => Euler1D.encode (Euler1D.step γ dx dt u j)) := by
  rw [stepArray_eq_shared]
  exact _root_.CFDLean.Exec.FV1D.euler_refines γ dx dt _hg _hdx _hdt u _hadm old hu

end

section

open _root_.CFDLean.Exec.Scalar
variable {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]

theorem eulerStep_dispatch (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    eulerStep reconstruction integrator mesh γ sqrt valid dt u =
      match integrator with
      | .ssprk2 => eulerSsprk2Step reconstruction mesh γ sqrt valid dt u
      | .ssprk3 => eulerSsprk3Step reconstruction mesh γ sqrt valid dt u
      | .forwardEuler =>
        let model := euler 1 two γ Scalar.abs sqrt Scalar.max
        let w := mesh.toWidths u.size
        match reconstruction with
        | .firstOrder =>
          match mesh with
          | .uniform dx => stepArray model half dx dt u
          | .explicit widths => nonuniformStepArray model half dt widths u
        | .muscl .minmod => reconstructedStep model half dt w u (eulerCell .minmod 0 valid w u)
        | .muscl L => eulerMusclStep L γ sqrt valid dt w u
        | .wenoJS5 ε => reconstructedStep model half dt w u (eulerCell .weno ε valid w u) := by
  have current := _root_.CFDLean.Exec.FV1D.eulerStep_dispatch reconstruction integrator mesh γ sqrt valid dt u
  cases integrator with
  | ssprk2 => exact current
  | ssprk3 => exact current
  | forwardEuler =>
    cases reconstruction with
    | firstOrder => cases mesh <;> simpa only [stepArray_eq_shared] using current
    | muscl limiter => cases limiter <;> exact current
    | wenoJS5 _ => exact current

end

theorem burgersWenoStep_refines (ε : {x : ℝ // 0 < x}) (dt : ℝ) (w u : Array ℝ)
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) (i : Fin u.size) :
    let m : Mesh1D (Fin u.size) := ⟨arrayGrid u.size, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    (burgersWenoStep ε.val dt w u)[i.val]?.getD 0 =
      (CFDLean.FV1D.Reconstruction.gradedWeno m ε).step
        (_root_.CFDLean.Exec.FV1D.face _root_.CFDLean.Exec.FV1D.burgers Scalar.half) dt (fun j => u[j]) i := by
  simpa only [burgers_legacyFace_eq_real] using _root_.CFDLean.Exec.burgersWenoStep_refines ε dt w u hw hp i

theorem burgersWenoSsprk3_refines {n : Nat} (widths : Array ℝ) (hw : widths.size = n)
    (hp : ∀ i : Fin widths.size, 0 < widths[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt widths j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoSsprk3 ε.val dt widths u) (Time.SSP.ssprk3
      ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step (_root_.CFDLean.Exec.FV1D.face _root_.CFDLean.Exec.FV1D.burgers Scalar.half) dt) v) := by
  simpa only [burgers_legacyFace_eq_real] using _root_.CFDLean.Exec.burgersWenoSsprk3_refines widths hw hp ε dt h

section

variable {n : ℕ}

theorem burgersWenoSsprk2_refines (_hn : 0 < n) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ) (_hdt : 0 ≤ dt)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoSsprk2 ε.val dt w u) (Time.SSP.ssprk2
      ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step (_root_.CFDLean.Exec.FV1D.face _root_.CFDLean.Exec.FV1D.burgers Scalar.half) dt) v) := by
  simpa only [burgers_legacyFace_eq_real] using _root_.CFDLean.Exec.burgersWenoSsprk2_refines _hn w hw hp ε dt _hdt h

end

section

variable (dx dt : ℝ) (widths : Array ℝ)

theorem burgers_nonuniformStepArray_uniform (hdx : 0 < dx) (old : Array ℝ) (hs : widths.size = old.size)
    (hw : ∀ (i : ℕ) (hi : i < widths.size), widths[i] = dx) :
    nonuniformStepArray burgers (1/2) dt widths old = stepArray burgers (1/2) dx dt old := by
  rw [stepArray_eq_shared]
  exact _root_.CFDLean.Exec.burgers_nonuniformStepArray_uniform dx dt widths hdx old hs hw

theorem euler_nonuniformStepArray_uniform (γ : ℝ) (hdx : 0 < dx) (old : Array (EulerState ℝ))
    (hs : widths.size = old.size) (hw : ∀ (i : ℕ) (hi : i < widths.size), widths[i] = dx) :
    nonuniformStepArray (euler 1 2 γ abs Real.sqrt max) (1/2) dt widths old =
      stepArray (euler 1 2 γ abs Real.sqrt max) (1/2) dx dt old := by
  rw [stepArray_eq_shared]
  exact _root_.CFDLean.Exec.euler_nonuniformStepArray_uniform dx dt widths γ hdx old hs hw

end

end CFDLean.Verification.GenericFV1DArchiveCrosswalk

open Lean

run_cmd do
  let env ← getEnv
  for name in [
    `CFDLean.Exec.FV1D.burgers_stepArray_eq_shared,
    `CFDLean.Exec.FV1D.burgers_stepArray_refines,
    `CFDLean.Exec.FV1D.eulerStep_dispatch,
    `CFDLean.Exec.FV1D.euler_refines,
    `CFDLean.Exec.burgersWenoSsprk2_refines,
    `CFDLean.Exec.burgersWenoSsprk3_refines,
    `CFDLean.Exec.burgersWenoStep_refines,
    `CFDLean.Exec.burgers_nonuniformStepArray_uniform,
    `CFDLean.Exec.euler_nonuniformStepArray_uniform] do
    let leaf := name.getString!
    let archive := Name.str `CFDLean.Verification.GenericFV1DArchiveCrosswalk leaf
    for target in [name, archive] do
      let some (.thmInfo info) := env.find? target | throwError "expected theorem {target}"
      let raw ← Lean.Elab.Command.liftTermElabM do
        withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.coercions false) do
          return toString (← Lean.PrettyPrinter.ppExpr info.type)
      let axioms ← collectAxioms target
      logInfo ("FV1D_TYPE " ++ (Json.mkObj [
        ("original", toJson name.toString), ("name", toJson target.toString),
        ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString)),
        ("raw_type", toJson raw)]).compress)

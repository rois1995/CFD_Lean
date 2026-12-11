import CFDLean.Exec.FV.TimeCompatibility
import CFDLean.Exec.Kernel
import CFDLean.Exec.FV.Instances.BurgersPeriodic
import CFDLean.Exec.UnifiedMUSCL

/-! FV1D-U shared reconstruction, time integration and mesh selectors.
The Euler SSP kernels evaluate the selected Forward Euler route on every stage input. -/

namespace CFDLean.Exec.FV1D

open Scalar

inductive ReconstructionOption (α : Type) where
  | firstOrder
  | muscl (limiter : Limiter)
  | wenoJS5 (epsilon : α)

inductive MeshOption (α : Type) where
  | uniform (dx : α)
  | explicit (widths : Array α)

def MeshOption.toWidths {α : Type} (mesh : MeshOption α) (n : Nat) : Array α :=
  match mesh with
  | .uniform dx => Array.replicate n dx
  | .explicit widths => widths

variable {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]

/-- The selected pair at an owner, in its left/right order. -/
def eulerSelectedPair (reconstruction : ReconstructionOption α) (valid : EulerState α → Bool)
    (w : Array α) (u : Array (EulerState α)) (i : Fin u.size) : EulerState α × EulerState α :=
  match reconstruction with
  | .firstOrder => (u[i], u[i])
  | .muscl .minmod => eulerCell .minmod 0 valid w u i
  | .muscl L => eulerMusclCell L valid w u i
  | .wenoJS5 ε => eulerCell .weno ε valid w u i

/-- The selected Euler Forward Euler route, with the accepted minmod and WENO callbacks. -/
def eulerForwardEuler (reconstruction : ReconstructionOption α) (mesh : MeshOption α)
    (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  let model := euler 1 two γ Scalar.abs sqrt Scalar.max
  let w := mesh.toWidths u.size
  match reconstruction with
  | .firstOrder =>
    match mesh with
    | .uniform dx => stepArray model half dx dt u
    | .explicit widths => nonuniformStepArray model half dt widths u
  | .muscl .minmod => reconstructedStep model half dt w u (eulerSelectedPair (.muscl .minmod) valid w u)
  | .muscl L => eulerMusclStep L γ sqrt valid dt w u
  | .wenoJS5 ε => reconstructedStep model half dt w u (eulerSelectedPair (.wenoJS5 ε) valid w u)

@[simp] theorem eulerForwardEuler_size (reconstruction : ReconstructionOption α) (mesh : MeshOption α)
    (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    (eulerForwardEuler reconstruction mesh γ sqrt valid dt u).size = u.size := by
  cases reconstruction with
  | firstOrder => cases mesh <;> simp [eulerForwardEuler]
  | muscl L => cases L <;> exact Array.size_ofFn
  | wenoJS5 ε => exact Array.size_ofFn

/-- Componentwise Euler Shu–Osher blend. -/
def eulerBlend (a : α) (x : Array (EulerState α)) (b : α) (y : Array (EulerState α)) :
    Array (EulerState α) :=
  Array.zipWith (fun p q k => a * p k + b * q k) x y

/-- Two Forward Euler evaluations, then the SSPRK2 blend with the initial state. -/
def eulerSsprk2Step (reconstruction : ReconstructionOption α) (mesh : MeshOption α)
    (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  let E := eulerForwardEuler reconstruction mesh γ sqrt valid dt
  Compatibility.runLegacySchedule .ssprk2 E eulerBlend u

/-- The last Forward Euler evaluation uses the three-quarter, one-quarter blend. -/
def eulerSsprk3Step (reconstruction : ReconstructionOption α) (mesh : MeshOption α)
    (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  let E := eulerForwardEuler reconstruction mesh γ sqrt valid dt
  Compatibility.runLegacySchedule .ssprk3 E eulerBlend u

/-- Euler dispatch for the chosen reconstruction, time integrator and mesh. -/
def eulerStep (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator) (mesh : MeshOption α)
    (γ : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  match integrator with
  | .forwardEuler => eulerForwardEuler reconstruction mesh γ sqrt valid dt u
  | .ssprk2 => eulerSsprk2Step reconstruction mesh γ sqrt valid dt u
  | .ssprk3 => eulerSsprk3Step reconstruction mesh γ sqrt valid dt u

/-- Burgers dispatch uses the existing uniform, graded and WENO array kernels. -/
def burgersStep (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (dt : α) (u : Array α) : Array α :=
  match reconstruction, integrator, mesh with
  | .firstOrder, .forwardEuler, .uniform dx => Compatibility.uniformBurgersSchedule .forwardEuler dx dt u
  | .firstOrder, .ssprk2, .uniform dx => Compatibility.uniformBurgersSchedule .ssprk2 dx dt u
  | .firstOrder, .ssprk3, .uniform dx => Compatibility.uniformBurgersSchedule .ssprk3 dx dt u
  | .firstOrder, .forwardEuler, .explicit w => nonuniformStepArray burgers half dt w u
  | .firstOrder, .ssprk2, .explicit w => burgersNonuniformSsprk2 dt w u
  | .firstOrder, .ssprk3, .explicit w => burgersNonuniformSsprk3 dt w u
  | .muscl L, .forwardEuler, .uniform dx => limiterEulerStepArray L dx dt u
  | .muscl L, .ssprk2, .uniform dx => limiterSsprk2StepArray L dx dt u
  | .muscl L, .ssprk3, .uniform dx => limiterSsprk3StepArray L dx dt u
  | .muscl L, .forwardEuler, .explicit w => nuLimiterEulerStepArray L dt w u
  | .muscl L, .ssprk2, .explicit w => nuLimiterSsprk2StepArray L dt w u
  | .muscl L, .ssprk3, .explicit w => nuLimiterSsprk3StepArray L dt w u
  | .wenoJS5 ε, .forwardEuler, mesh => burgersWenoStep ε dt (mesh.toWidths u.size) u
  | .wenoJS5 ε, .ssprk2, mesh => burgersWenoSsprk2 ε dt (mesh.toWidths u.size) u
  | .wenoJS5 ε, .ssprk3, mesh => burgersWenoSsprk3 ε dt (mesh.toWidths u.size) u

/-- U-I. Every Burgers selector combination reduces to its specified shared path. -/
theorem burgersStep_shared_dispatch (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (dt : α) (u : Array α) :
    burgersStep reconstruction integrator mesh dt u =
      match reconstruction with
      | .firstOrder =>
        match mesh, integrator with
        | .uniform dx, method => Compatibility.uniformBurgersSchedule method dx dt u
        | .explicit w, .forwardEuler => nonuniformStepArray burgers half dt w u
        | .explicit w, .ssprk2 => burgersNonuniformSsprk2 dt w u
        | .explicit w, .ssprk3 => burgersNonuniformSsprk3 dt w u
      | .muscl L =>
        match mesh, integrator with
        | .uniform dx, .forwardEuler => limiterEulerStepArray L dx dt u
        | .uniform dx, .ssprk2 => limiterSsprk2StepArray L dx dt u
        | .uniform dx, .ssprk3 => limiterSsprk3StepArray L dx dt u
        | .explicit w, .forwardEuler => nuLimiterEulerStepArray L dt w u
        | .explicit w, .ssprk2 => nuLimiterSsprk2StepArray L dt w u
        | .explicit w, .ssprk3 => nuLimiterSsprk3StepArray L dt w u
      | .wenoJS5 ε =>
        let w := mesh.toWidths u.size
        match integrator with
        | .forwardEuler => burgersWenoStep ε dt w u
        | .ssprk2 => burgersWenoSsprk2 ε dt w u
        | .ssprk3 => burgersWenoSsprk3 ε dt w u := by
  cases reconstruction <;> cases mesh <;> cases integrator <;> rfl

/-- U-I. Every Burgers selector combination reduces to its specified array kernel. -/
theorem burgersStep_dispatch (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (dt : α) (u : Array α) :
    burgersStep reconstruction integrator mesh dt u =
      match reconstruction with
      | .firstOrder =>
        match mesh, integrator with
        | .uniform dx, .forwardEuler => eulerStepArray dx dt u
        | .uniform dx, .ssprk2 => ssprk2StepArray dx dt u
        | .uniform dx, .ssprk3 => ssprk3StepArray dx dt u
        | .explicit w, .forwardEuler => nonuniformStepArray burgers half dt w u
        | .explicit w, .ssprk2 => burgersNonuniformSsprk2 dt w u
        | .explicit w, .ssprk3 => burgersNonuniformSsprk3 dt w u
      | .muscl L =>
        match mesh, integrator with
        | .uniform dx, .forwardEuler => limiterEulerStepArray L dx dt u
        | .uniform dx, .ssprk2 => limiterSsprk2StepArray L dx dt u
        | .uniform dx, .ssprk3 => limiterSsprk3StepArray L dx dt u
        | .explicit w, .forwardEuler => nuLimiterEulerStepArray L dt w u
        | .explicit w, .ssprk2 => nuLimiterSsprk2StepArray L dt w u
        | .explicit w, .ssprk3 => nuLimiterSsprk3StepArray L dt w u
      | .wenoJS5 ε =>
        let w := mesh.toWidths u.size
        match integrator with
        | .forwardEuler => burgersWenoStep ε dt w u
        | .ssprk2 => burgersWenoSsprk2 ε dt w u
        | .ssprk3 => burgersWenoSsprk3 ε dt w u := by
  cases reconstruction <;> cases mesh <;> cases integrator <;> rfl

/-- U-I. Every Euler selector combination reduces to its specified array kernel. -/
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
  cases integrator <;> rfl

end CFDLean.Exec.FV1D

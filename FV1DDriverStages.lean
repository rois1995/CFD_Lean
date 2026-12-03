import CFDLean.Exec.FV1DUnifiedSSP

/-! Stage observation for the native driver, using the accepted FV1D-U operators. -/

namespace FV1DDriver
open CFDLean.Exec CFDLean.Exec.FV1D Scalar

/-- Visit FE inputs in execution order. Delay the final update so the driver can call the
accepted whole-step dispatch after the last stage check. -/
def stages {m : Type → Type} [Monad m] {S : Type} (integrator : TimeIntegrator)
    (observe : Nat → Array S → m Unit) (fe : Array S → Array S)
    (blend : Float → Array S → Float → Array S → Array S) (u : Array S) :
    m (Unit → Array S) := do
  observe 1 u
  match integrator with
  | .forwardEuler => return fun () => fe u
  | .ssprk2 =>
    let y₁ := fe u
    observe 2 y₁
    return fun () => blend half u half (fe y₁)
  | .ssprk3 =>
    let y₁ := fe u
    observe 2 y₁
    let y₂ := blend threeQuarters u quarter (fe y₁)
    observe 3 y₂
    return fun () => blend third u twoThirds (fe y₂)

theorem eulerStages_eq (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (γ : Float) (sqrt : Float → Float) (valid : EulerState Float → Bool)
    (dt : Float) (u : Array (EulerState Float)) :
    (stages (m := Id) s (fun _ _ => pure ()) (eulerForwardEuler r mesh γ sqrt valid dt)
      eulerBlend u) () = eulerStep r s mesh γ sqrt valid dt u := by
  cases s <;> rfl

/-- WENO SSP constructs the uniform width array once at the beginning of a step. -/
def burgersStageFE (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat)
    (dt : Float) : Array Float → Array Float :=
  match r with
  | .wenoJS5 _ => burgersStep r .forwardEuler (.explicit (mesh.toWidths n)) dt
  | _ => burgersStep r .forwardEuler mesh dt

theorem burgersStages_eq (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (dt : Float) (u : Array Float) :
    (stages (m := Id) s (fun _ _ => pure ()) (burgersStageFE r mesh u.size dt)
      axpby u) () = burgersStep r s mesh dt u := by
  cases r <;> cases s <;> cases mesh <;> rfl

end FV1DDriver

import CFDLean.Exec.Arithmetic

/-! Burgers E0-K, the kernel: an executable array implementation of the first-order periodic Rusanov finite-volume scheme for the
1D Burgers equation with Forward Euler, SSPRK2 and SSPRK3 in Shu-Osher form. Generic over the arithmetic `α`; the
`Float` instance is for execution, the `ℝ` instance (`CFDLean.Exec.RealScalar`) is for the specification. No Mathlib. -/
namespace CFDLean.Exec

open Scalar

variable {α : Type} [Scalar α]

/-- One Forward-Euler step of the periodic Rusanov scheme; entry `i` is
`u[i] + dt * (-(F(u[i], u[i+1]) - F(u[i-1], u[i])) / dx)` with periodic indices. Same size as `u`. -/
def eulerStepArray (dx dt : α) (u : Array α) : Array α :=
  Array.ofFn fun i : Fin u.size =>
    u[i] + dt * (-(rusanov u[i] (u[(i.val + 1) % u.size]'(succ_mod_lt i)) -
      rusanov (u[(i.val + u.size - 1) % u.size]'(pred_mod_lt i)) u[i]) / dx)

/-- SSPRK2 in Shu-Osher form: `½ u + ½ E(E u)`. -/
def ssprk2StepArray (dx dt : α) (u : Array α) : Array α :=
  axpby half u half (eulerStepArray dx dt (eulerStepArray dx dt u))

/-- SSPRK3 in Shu-Osher form: `⅓ u + ⅔ E(¾ u + ¼ E(E u))`. -/
def ssprk3StepArray (dx dt : α) (u : Array α) : Array α :=
  axpby third u twoThirds
    (eulerStepArray dx dt (axpby threeQuarters u quarter (eulerStepArray dx dt (eulerStepArray dx dt u))))

end CFDLean.Exec

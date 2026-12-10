import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.E1.Limiter

namespace CFDLean.Verification.ContractsMultiBlock

open CFDLean.Exec
open CFDLean.Exec.FV1D (burgersStep)
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def inputs : Array ℚ := #[1/8, 3/8, 5/8, 7/8]
private def assembled : Array ℚ :=
  E1.Interval.sharedMusclStep .vanLeer .ssprk3 (1/4) (1/32) inputs

-- Bind the combined substitution to the same dispatcher used by the compiled run.
example : assembled = burgersStep (.muscl .vanLeer) .ssprk3 (.uniform (1/4)) (1/32) inputs :=
  E1.Interval.sharedMusclStep_eq _ _ _ _ _

-- The independent fraction oracle places each output cell in these disjoint bands.
example :
    let lower : Fin 4 → ℚ := fun i => (#[1855, 3617, 6058, 8468] : Array ℚ)[i.val]! / 10000
    assembled.size = 4 ∧ ∀ i : Fin 4, lower i ≤ assembled[i.val]! ∧ assembled[i.val]! < lower i + 1/10000 := by
  decide +kernel

example : assembled.toList.sum = inputs.toList.sum ∧
    assembled ≠ burgersStep .firstOrder .forwardEuler (.uniform (1/4)) (1/32) inputs ∧
    assembled ≠ burgersStep (.muscl .minmod) .ssprk3 (.uniform (1/4)) (1/32) inputs := by
  decide +kernel

private def scalarAdvectionTransfer : FV.NumericalTransfer ℚ ℚ := FV.upwind id

-- A scalar advection transfer cannot be selected for three-component Euler states.
example : True := by
  fail_if_success
    let bad : FV.NumericalTransfer ℚ (FV1D.EulerState ℚ) := scalarAdvectionTransfer
  trivial

end CFDLean.Verification.ContractsMultiBlock

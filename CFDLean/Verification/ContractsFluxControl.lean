import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Instances.Advection

namespace CFDLean.Verification.ContractsFluxControl

open CFDLean.Exec CFDLean.Exec.FV
open scoped CFDLean.Exec.E1

private def linearAdvection : Model ℚ ℚ ℚ :=
  { Instances.advection 1 with speed := fun area _ _ => 2 * Scalar.abs area }

private def upwindFlux : NumericalTransfer ℚ ℚ := upwind id

private def rusanovFlux : NumericalTransfer ℚ ℚ := rusanov linearAdvection (1/2)

private def impulse (cell : Fin 3) : ℚ := if cell.val == 0 then 1 else 0

private def advance (flux : NumericalTransfer ℚ ℚ) (scheme : ShuOsherTableau ℚ)
    (dt : ℚ) : List ℚ :=
  (Periodic1D.periodicRun (fun _ => 1) 1 linearAdvection (scalarComponents ℚ) firstOrder
    (fun cell => #[cell]) flux scheme 0 dt impulse).toList

-- The two transfers agree on equal traces and reverse with the face orientation.
example : upwindFlux 1 2 2 = 2 ∧ rusanovFlux 1 2 2 = 2 := by decide +kernel
example : upwindFlux (-1) 2 1 = -upwindFlux 1 1 2 ∧
    rusanovFlux (-1) 2 1 = -rusanovFlux 1 1 2 := by decide +kernel

-- Switch only the numerical transfer, then also switch the time tableau.
example : advance upwindFlux feTableau (1/4) = [3/4, 1/4, 0] := by decide +kernel
example : advance rusanovFlux feTableau (1/4) = [1/2, 3/8, 1/8] := by decide +kernel
example : advance rusanovFlux (ssprk2Tableau 1) (1/4) = [43/64, 25/128, 17/128] := by decide +kernel

-- This timestep fits the upwind bound but exceeds the selected Rusanov bound.
-- The resulting negative component rules out inheriting the upwind interval guarantee.
example : advance upwindFlux feTableau (3/4) = [1/4, 3/4, 0] := by decide +kernel
example : advance rusanovFlux feTableau (3/4) = [-1/2, 9/8, 3/8] := by decide +kernel

end CFDLean.Verification.ContractsFluxControl

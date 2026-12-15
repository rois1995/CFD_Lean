import CFDLean.Verification.C5Challenge
import CFDLean.Exec.FV.Contracts.Entropy.HighOrder

namespace CFDLean.Verification.C5Verify

open C5Challenge
open CFDLean.Exec.FV.Contracts.Entropy
open CFDLean.Scalar.FiniteVolume

theorem first_order_cell_entropy : FirstOrderCellEntropy := firstOrder_cell_entropy

theorem first_order_total_entropy : FirstOrderTotalEntropy := firstOrder_total_entropy

theorem ssprk2_cell_balance : SSPCellEntropy .ssprk2 := ssprk2_cell_entropy

theorem ssprk3_cell_balance : SSPCellEntropy .ssprk3 := ssprk3_cell_entropy

theorem ssprk_total_balance : SSPTotalEntropy := ssprk_total_entropy

theorem entropy_flux_criterion : CandidateFluxEntropy := by
  intro n dx ratio u face hdx hratio h
  have next (i : Fin n) : (CFDLean.Exec.arrayGrid n).next i = CFDLean.Exec.nextIdx i := rfl
  have prev (i : Fin n) : (CFDLean.Exec.arrayGrid n).prev i = CFDLean.Exec.prevIdx i := rfl
  have check : ratio * divergenceSquares (CFDLean.Exec.arrayGrid n) face ≤
      2 * dissipationMargin (CFDLean.Exec.arrayGrid n) u face := by
    simpa only [divergenceSquares, divergenceSquareAt, fluxDivergence, dissipationMargin,
      dissipationAt, next, prev, pow_two] using h
  exact candidate_entropy (CFDLean.Exec.arrayGrid n) dx ratio u face hdx hratio check

theorem checked_stage_balance : AcceptedStageEntropy :=
  fun method epsilon dx dt slot u _ passes => checked_step_sound method epsilon dx dt slot u passes

theorem checked_schedule_balance : AcceptedScheduleEntropy :=
  fun schedule method epsilon dx dt u _ passes => checked_schedule_sound schedule method epsilon dx dt u passes

private theorem quadraticEntropy_eq_eta : (quadraticEntropy : ℝ → ℝ) = eta := rfl

theorem checked_rat_stage_balance : AcceptedRationalStageEntropy := by
  intro method epsilon dx dt slot u out passes
  simpa only [SoundUpdate, stateEntropy, stateMass, rationalState, Array.size_map, asReal, quadraticEntropy_eq_eta] using
    checked_rat_step_sound method epsilon dx dt slot u passes

theorem checked_rat_schedule_balance : AcceptedRationalScheduleEntropy := by
  intro schedule method epsilon dx dt u out passes
  simpa only [SoundUpdate, stateEntropy, stateMass, rationalState, Array.size_map, asReal, quadraticEntropy_eq_eta] using
    checked_rat_schedule_sound schedule method epsilon dx dt u passes

end CFDLean.Verification.C5Verify

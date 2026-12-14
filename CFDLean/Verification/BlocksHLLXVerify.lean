import CFDLean.Verification.BlocksHLLXChallenge
import CFDLean.Exec.FV.Contracts.Blocks.HLLX.DriverRefinement
import CFDLean.Exec.FV.Contracts.Blocks.HLLX.Refinement
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry

/-! Bind the independent BlocksHLLX comparator statements to the existing proofs. -/

namespace CFDLean.Verification.BlocksHLLXVerify

open CFDLean.Verification.BlocksHLLXChallenge

theorem transfer_eq : TransferEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.transfer_eq

theorem rate_eq : RateEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.rate_eq

theorem line_refines : LineRefines :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.line_refines

theorem diagonal_refines : DiagonalRefines :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.diagonal_refines

theorem periodicLine_mem : PeriodicLineMem :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodicLine_mem

theorem indexed_mem : IndexedMem :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.indexed_mem

theorem periodicGrid_mem : PeriodicGridMem :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodicGrid_mem

theorem periodic_line_step_eq : PeriodicLineStepEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_line_step_eq

theorem periodic_grid_step_eq : PeriodicGridStepEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_grid_step_eq

theorem indexed_firstOrderStep_eq : IndexedFirstOrderStepEq :=
  CFDLean.Exec.FV.Contracts.Blocks.indexed_firstOrderStep_eq

theorem fromSignals_equal : FromSignalsEqual :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.fromSignals_equal

theorem signals_eq : SignalsEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.signals_eq

theorem rate_abs : RateAbs :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.rate_abs

theorem consistent : Consistent :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.consistent

theorem reversed : Reversed :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.reversed

theorem zero_rate_of_coincident : ZeroRateOfCoincident :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.zero_rate_of_coincident

theorem cellRates_eq_sum : CellRatesEqSum :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.cellRates_eq_sum

theorem generated_measures : GeneratedMeasures :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.generated_measures

theorem diagonal_checkedRate_eq : DiagonalCheckedRateEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.diagonal_checkedRate_eq

theorem indexed_rusanov_mem : IndexedRusanovMem :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.indexed_rusanov_mem

theorem driver_tableaux_contract : DriverTableauxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.driver_tableaux_contract

theorem periodic_grid_blend_eq : PeriodicGridBlendEq :=
  CFDLean.Exec.FV.Contracts.Blocks.HLLX.periodic_grid_blend_eq

end CFDLean.Verification.BlocksHLLXVerify

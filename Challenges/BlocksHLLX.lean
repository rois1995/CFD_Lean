import CFDLean.Verification.BlocksHLLXChallenge

/-! Opt-in comparator challenge for BlocksHLLX. -/
set_option warn.sorry false

namespace CFDLean.Verification.BlocksHLLXVerify

open CFDLean.Verification.BlocksHLLXChallenge

theorem transfer_eq : TransferEq := sorry
theorem rate_eq : RateEq := sorry
theorem line_refines : LineRefines := sorry
theorem diagonal_refines : DiagonalRefines := sorry
theorem periodicLine_mem : PeriodicLineMem := sorry
theorem indexed_mem : IndexedMem := sorry
theorem periodicGrid_mem : PeriodicGridMem := sorry
theorem periodic_line_step_eq : PeriodicLineStepEq := sorry
theorem periodic_grid_step_eq : PeriodicGridStepEq := sorry
theorem indexed_firstOrderStep_eq : IndexedFirstOrderStepEq := sorry

theorem fromSignals_equal : FromSignalsEqual := sorry
theorem signals_eq : SignalsEq := sorry
theorem rate_abs : RateAbs := sorry
theorem consistent : Consistent := sorry
theorem reversed : Reversed := sorry
theorem zero_rate_of_coincident : ZeroRateOfCoincident := sorry
theorem cellRates_eq_sum : CellRatesEqSum := sorry
theorem generated_measures : GeneratedMeasures := sorry
theorem diagonal_checkedRate_eq : DiagonalCheckedRateEq := sorry
theorem indexed_rusanov_mem : IndexedRusanovMem := sorry
theorem driver_tableaux_contract : DriverTableauxContract := sorry
theorem periodic_grid_blend_eq : PeriodicGridBlendEq := sorry

end CFDLean.Verification.BlocksHLLXVerify

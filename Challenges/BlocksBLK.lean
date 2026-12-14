import CFDLean.Verification.BlocksBLKChallenge

/-! Opt-in comparator challenge for BlocksBLK. -/
set_option warn.sorry false

namespace CFDLean.Verification.BlocksBLKVerify

open CFDLean.Verification.BlocksBLKChallenge

theorem scatter_eq_signedSum : ScatterEqSignedSum := sorry
theorem firstOrder_decomposition : FirstOrderDecomposition := sorry
theorem firstOrder_cell_mem : FirstOrderCellMem := sorry
theorem periodic_scatter_agrees : PeriodicScatterAgrees := sorry
theorem indexed_scatter_agrees : IndexedScatterAgrees := sorry
theorem firstOrder_mem : FirstOrderMem := sorry
theorem cellRateSums_eq_contrib : CellRateSumsEqContrib := sorry
theorem runTableau_preserves : RunTableauPreserves := sorry
theorem fe_timeContract : FeTimeContract := sorry
theorem ssprk2_timeContract : Ssprk2TimeContract := sorry
theorem ssprk3_timeContract : Ssprk3TimeContract := sorry
theorem ssprk2_stageSafety : Ssprk2StageSafety := sorry
theorem ssprk3_stageSafety : Ssprk3StageSafety := sorry
theorem firstOrderRun_mem : FirstOrderRunMem := sorry
theorem rusanov_fluxContract : RusanovFluxContract := sorry
theorem advection_fluxContract : AdvectionFluxContract := sorry
theorem advection2D_fluxContract : Advection2DFluxContract := sorry
theorem burgers_fluxContract : BurgersFluxContract := sorry
theorem burgers2D_fluxContract : Burgers2DFluxContract := sorry
theorem advection_modelContract : AdvectionModelContract := sorry
theorem advection2D_modelContract : Advection2DModelContract := sorry
theorem burgers_modelContract : BurgersModelContract := sorry
theorem burgers2D_modelContract : Burgers2DModelContract := sorry
theorem euler2D_modelContract : Euler2DModelContract := sorry
theorem euler2D_fluxContract : Euler2DFluxContract := sorry
theorem periodic1D_meshContract : Periodic1DMeshContract := sorry
theorem indexed_meshContract : IndexedMeshContract := sorry
theorem generatedPeriodic2D_meshContract : GeneratedPeriodic2DMeshContract := sorry
theorem fixedExterior_contract : FixedExteriorContract := sorry
theorem ownerExterior_contract : OwnerExteriorContract := sorry
theorem indexed_ownerPair_eq : IndexedOwnerPairEq := sorry
theorem advance_rusanov_mem : AdvanceRusanovMem := sorry
theorem euler_admissible : EulerAdmissible := sorry
theorem ssprk2_mem : Ssprk2Mem := sorry
theorem ssprk3_mem : Ssprk3Mem := sorry
theorem indexedEuler_firstOrderStep_eq : IndexedEulerFirstOrderStepEq := sorry
theorem indexedEuler_fixed_mem : IndexedEulerFixedMem := sorry
theorem indexedEuler_owner_mem : IndexedEulerOwnerMem := sorry
theorem indexedEuler_step_mem : IndexedEulerStepMem := sorry
theorem indexedEuler_ssprk2_mem : IndexedEulerSsprk2Mem := sorry
theorem indexedEuler_ssprk3_mem : IndexedEulerSsprk3Mem := sorry
theorem burgersHLL_waveBounds : BurgersHLLWaveBounds := sorry
theorem burgersHLL_fluxContract : BurgersHLLFluxContract := sorry
theorem burgersHLL_asymmetric : BurgersHLLAsymmetric := sorry
theorem burgersHLL_run_mem : BurgersHLLRunMem := sorry
theorem burgersHLL_standardTableau_contract : BurgersHLLStandardTableauContract := sorry
theorem burgersHLL_periodicLine_mem : BurgersHLLPeriodicLineMem := sorry
theorem burgersHLL_indexed_mem : BurgersHLLIndexedMem := sorry
theorem burgersHLL_periodicGrid_mem : BurgersHLLPeriodicGridMem := sorry
theorem signed_upwind_fluxContract : SignedUpwindFluxContract := sorry

theorem firstOrder_mem_unfolded : FirstOrderMemUnfolded := sorry
theorem firstOrderRun_mem_unfolded : FirstOrderRunMemUnfolded := sorry
theorem burgersHLL_fluxContract_unfolded : BurgersHLLFluxContractUnfolded := sorry

end CFDLean.Verification.BlocksBLKVerify

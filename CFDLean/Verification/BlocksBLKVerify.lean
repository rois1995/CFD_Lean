import CFDLean.Verification.BlocksBLKChallenge
import CFDLean.Exec.FV.Contracts.Blocks.Extension.HLL
import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Euler2D
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Fluxes
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry
import CFDLean.Exec.FV.Contracts.Blocks.Instances.IndexedScatter
import CFDLean.Exec.FV.Contracts.Blocks.Instances.PeriodicLine
import CFDLean.Exec.FV.Contracts.Blocks.Tableau
import CFDLean.Exec.FV.Contracts.InvariantDomain
import CFDLean.Exec.FV.Contracts.SSP

/-! Bind the independent BlocksBLK comparator statements to the existing proofs. -/

namespace CFDLean.Verification.BlocksBLKVerify

open CFDLean.Verification.BlocksBLKChallenge

theorem scatter_eq_signedSum : ScatterEqSignedSum :=
  CFDLean.Exec.FV.Contracts.Blocks.scatter_eq_signedSum

theorem firstOrder_decomposition : FirstOrderDecomposition :=
  CFDLean.Exec.FV.Contracts.Blocks.firstOrder_decomposition

theorem firstOrder_cell_mem : FirstOrderCellMem :=
  CFDLean.Exec.FV.Contracts.Blocks.firstOrder_cell_mem

theorem periodic_scatter_agrees : PeriodicScatterAgrees :=
  CFDLean.Exec.FV.Contracts.Blocks.periodic_scatter_agrees

theorem indexed_scatter_agrees : IndexedScatterAgrees :=
  CFDLean.Exec.FV.Contracts.Blocks.indexed_scatter_agrees

theorem firstOrder_mem : FirstOrderMem :=
  CFDLean.Exec.FV.Contracts.Blocks.firstOrder_mem

theorem cellRateSums_eq_contrib : CellRateSumsEqContrib :=
  CFDLean.Exec.FV.Contracts.Blocks.cellRateSums_eq_contrib

theorem runTableau_preserves : RunTableauPreserves :=
  CFDLean.Exec.FV.Contracts.Blocks.runTableau_preserves

theorem fe_timeContract : FeTimeContract :=
  CFDLean.Exec.FV.Contracts.Blocks.fe_timeContract

theorem ssprk2_timeContract : Ssprk2TimeContract :=
  CFDLean.Exec.FV.Contracts.Blocks.ssprk2_timeContract

theorem ssprk3_timeContract : Ssprk3TimeContract :=
  CFDLean.Exec.FV.Contracts.Blocks.ssprk3_timeContract

theorem ssprk2_stageSafety : Ssprk2StageSafety :=
  CFDLean.Exec.FV.Contracts.Blocks.ssprk2_stageSafety

theorem ssprk3_stageSafety : Ssprk3StageSafety :=
  CFDLean.Exec.FV.Contracts.Blocks.ssprk3_stageSafety

theorem firstOrderRun_mem : FirstOrderRunMem :=
  CFDLean.Exec.FV.Contracts.Blocks.firstOrderRun_mem

theorem rusanov_fluxContract : RusanovFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.rusanov_fluxContract

theorem advection_fluxContract : AdvectionFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.advection_fluxContract

theorem advection2D_fluxContract : Advection2DFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.advection2D_fluxContract

theorem burgers_fluxContract : BurgersFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgers_fluxContract

theorem burgers2D_fluxContract : Burgers2DFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgers2D_fluxContract

theorem advection_modelContract : AdvectionModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.advection_modelContract

theorem advection2D_modelContract : Advection2DModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.advection2D_modelContract

theorem burgers_modelContract : BurgersModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgers_modelContract

theorem burgers2D_modelContract : Burgers2DModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgers2D_modelContract

theorem euler2D_modelContract : Euler2DModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.euler2D_modelContract

theorem euler2D_fluxContract : Euler2DFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.euler2D_fluxContract

theorem periodic1D_meshContract : Periodic1DMeshContract :=
  CFDLean.Exec.FV.Contracts.Blocks.periodic1D_meshContract

theorem indexed_meshContract : IndexedMeshContract :=
  CFDLean.Exec.FV.Contracts.Blocks.indexed_meshContract

theorem generatedPeriodic2D_meshContract : GeneratedPeriodic2DMeshContract :=
  CFDLean.Exec.FV.Contracts.Blocks.generatedPeriodic2D_meshContract

theorem fixedExterior_contract : FixedExteriorContract :=
  CFDLean.Exec.FV.Contracts.Blocks.fixedExterior_contract

theorem ownerExterior_contract : OwnerExteriorContract :=
  CFDLean.Exec.FV.Contracts.Blocks.ownerExterior_contract

theorem indexed_ownerPair_eq : IndexedOwnerPairEq :=
  CFDLean.Exec.FV.Contracts.Blocks.indexed_ownerPair_eq

theorem advance_rusanov_mem : AdvanceRusanovMem :=
  CFDLean.Exec.FV.Contracts.advance_rusanov_mem

theorem euler_admissible : EulerAdmissible :=
  CFDLean.Exec.FV.Contracts.euler_admissible

theorem ssprk2_mem : Ssprk2Mem :=
  CFDLean.Exec.FV.Contracts.ssprk2_mem

theorem ssprk3_mem : Ssprk3Mem :=
  CFDLean.Exec.FV.Contracts.ssprk3_mem

theorem indexedEuler_firstOrderStep_eq : IndexedEulerFirstOrderStepEq :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_firstOrderStep_eq

theorem indexedEuler_fixed_mem : IndexedEulerFixedMem :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_fixed_mem

theorem indexedEuler_owner_mem : IndexedEulerOwnerMem :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_owner_mem

theorem indexedEuler_step_mem : IndexedEulerStepMem :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_step_mem

theorem indexedEuler_ssprk2_mem : IndexedEulerSsprk2Mem :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_ssprk2_mem

theorem indexedEuler_ssprk3_mem : IndexedEulerSsprk3Mem :=
  CFDLean.Exec.FV.Contracts.Blocks.indexedEuler_ssprk3_mem

theorem burgersHLL_waveBounds : BurgersHLLWaveBounds :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_waveBounds

theorem burgersHLL_fluxContract : BurgersHLLFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_fluxContract

theorem burgersHLL_asymmetric : BurgersHLLAsymmetric :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_asymmetric

theorem burgersHLL_run_mem : BurgersHLLRunMem :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_run_mem

theorem burgersHLL_standardTableau_contract : BurgersHLLStandardTableauContract :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_standardTableau_contract

theorem burgersHLL_periodicLine_mem : BurgersHLLPeriodicLineMem :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_periodicLine_mem

theorem burgersHLL_indexed_mem : BurgersHLLIndexedMem :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_indexed_mem

theorem burgersHLL_periodicGrid_mem : BurgersHLLPeriodicGridMem :=
  CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_periodicGrid_mem

theorem signed_upwind_fluxContract : SignedUpwindFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.signed_upwind_fluxContract

open CFDLean.Exec.FV.Contracts.Blocks in
theorem firstOrder_mem_unfolded : FirstOrderMemUnfolded := by
  intro S _ _ m model components stencil cells incidences flux exterior _ K rate central
    ops convex fluxAdd splits geometry boundary time dt u nonnegDt old roundTrip cfl
  rcases ops with ⟨zero, add, sub, scale⟩
  exact CFDLean.Exec.FV.Contracts.Blocks.firstOrder_mem model components stencil cells incidences flux exterior
    ⟨⟨zero, add, sub, scale⟩, convex, fluxAdd⟩ ⟨splits.1, splits.2.1, splits.2.2⟩
    ⟨geometry.1, geometry.2⟩ ⟨boundary⟩ time dt u nonnegDt old
    (by
      exact roundTrip)
    (by simpa only [ContributionBound, FirstOrderCFL] using cfl)

open CFDLean.Exec.FV.Contracts.Blocks in
theorem firstOrderRun_mem_unfolded : FirstOrderRunMemUnfolded := by
  intro S _ _ m model components stencil cells incidences flux exterior _ K rate central
    ops convex fluxAdd splits geometry boundary tab blends stageTime time dt initial old guards
  rcases ops with ⟨zero, add, sub, scale⟩
  exact CFDLean.Exec.FV.Contracts.Blocks.firstOrderRun_mem model components stencil cells incidences flux exterior
    ⟨⟨zero, add, sub, scale⟩, convex, fluxAdd⟩ ⟨splits.1, splits.2.1, splits.2.2⟩
    ⟨geometry.1, geometry.2⟩ ⟨boundary⟩ tab ⟨blends⟩ stageTime time dt initial old
    (by
      simpa only [ExecutedStageBounds, FirstOrderStageSafety, StageSafety,
        CoordinateRoundTrip, ContributionBound, FirstOrderCFL] using guards)

theorem burgersHLL_fluxContract_unfolded : BurgersHLLFluxContractUnfolded := by
  intro A _ projection model physical lo hi
  let split := CFDLean.Exec.FV.Contracts.Blocks.burgersHLL_fluxContract projection model physical lo hi
  exact ⟨split.rate_nonneg, split.owner, split.neighbor⟩

end CFDLean.Verification.BlocksBLKVerify

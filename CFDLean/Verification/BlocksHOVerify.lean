import CFDLean.Verification.BlocksHOChallenge

/-! Bind the BlocksHO comparator statements to the existing proofs. -/

namespace CFDLean.Verification.BlocksHOVerify

open CFDLean.Verification.BlocksHOChallenge

theorem sum_externalOccurrences : SumExternalOccurrences :=
  CFDLean.Exec.FV.Contracts.Blocks.sum_externalOccurrences

theorem subcell_average_mem : SubcellAverageMem :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_average_mem

theorem subcell_update_average : SubcellUpdateAverage :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_update_average

theorem subcell_residual_sum : SubcellResidualSum :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_residual_sum

theorem subcell_residual_zero : SubcellResidualZero :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_residual_zero

theorem subcell_central_cancel : SubcellCentralCancel :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_central_cancel

theorem subcell_flux_mem : SubcellFluxMem :=
  CFDLean.Exec.FV.Contracts.Blocks.subcell_flux_mem

theorem reconstructed_fe_mem : ReconstructedFeMem :=
  CFDLean.Exec.FV.Contracts.Blocks.reconstructed_fe_mem

theorem advance_reconstructed_mem : AdvanceReconstructedMem :=
  CFDLean.Exec.FV.Contracts.advance_reconstructed_mem

theorem reconstructedRun_mem : ReconstructedRunMem :=
  CFDLean.Exec.FV.Contracts.Blocks.reconstructedRun_mem

theorem limited_midpoints_mem : LimitedMidpointsMem :=
  CFDLean.Exec.FV.Contracts.Blocks.limited_midpoints_mem

theorem uniform_muscl_midpoints : UniformMusclMidpoints :=
  CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_midpoints

theorem uniform_muscl_mean : UniformMusclMean :=
  CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_mean

theorem uniform_muscl_trace_mem : UniformMusclTraceMem :=
  CFDLean.Exec.FV.Contracts.Blocks.uniform_muscl_trace_mem

theorem directional_muscl_midpoints : DirectionalMusclMidpoints :=
  CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_midpoints

theorem directional_muscl_mean : DirectionalMusclMean :=
  CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_mean

theorem directional_muscl_trace_mem : DirectionalMusclTraceMem :=
  CFDLean.Exec.FV.Contracts.Blocks.directional_muscl_trace_mem

theorem cartesian_barth_jespersen_trace_bounds : CartesianBarthJespersenTraceBounds :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_barth_jespersen_trace_bounds

theorem cartesian_barth_jespersen_mean : CartesianBarthJespersenMean :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_barth_jespersen_mean

theorem reconstructedTransfer_point : ReconstructedTransferPoint :=
  CFDLean.Exec.FV.Contracts.Blocks.reconstructedTransfer_point

theorem chain_reconstructionContract : ChainReconstructionContract :=
  CFDLean.Exec.FV.Contracts.Blocks.chain_reconstructionContract

theorem chain_partitionContract : ChainPartitionContract :=
  CFDLean.Exec.FV.Contracts.Blocks.chain_partitionContract

theorem periodicChain_partition : PeriodicChainPartition :=
  CFDLean.Exec.FV.Contracts.Blocks.periodicChain_partition

theorem periodicChain_reconstruction : PeriodicChainReconstruction :=
  CFDLean.Exec.FV.Contracts.Blocks.periodicChain_reconstruction

theorem cartesianChain_partition : CartesianChainPartition :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesianChain_partition

theorem cartesianChain_reconstruction : CartesianChainReconstruction :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesianChain_reconstruction

theorem unlimited_muscl_trace_outside : UnlimitedMusclTraceOutside :=
  CFDLean.Exec.FV.Contracts.Blocks.unlimited_muscl_trace_outside

theorem rawLineTraces_eq_lift : RawLineTracesEqLift :=
  CFDLean.Exec.FV.Contracts.Blocks.rawLineTraces_eq_lift

theorem scalar_muscl_periodic_contract : ScalarMusclPeriodicContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_muscl_periodic_contract

theorem scalar_muscl_cartesian_contract : ScalarMusclCartesianContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_muscl_cartesian_contract

theorem scalar_barth_jespersen_cartesian_contract : ScalarBarthJespersenCartesianContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_barth_jespersen_cartesian_contract

theorem cartesian_linear_pair_mean : CartesianLinearPairMean :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_linear_pair_mean

theorem scalar_cartesian_midpoint_contract : ScalarCartesianMidpointContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_cartesian_midpoint_contract

theorem lobatto_mean : LobattoMean :=
  CFDLean.Exec.FV.Contracts.Blocks.lobatto_mean

theorem transverse_quadrature_mean : TransverseQuadratureMean :=
  CFDLean.Exec.FV.Contracts.Blocks.transverse_quadrature_mean

theorem transverse_lineMeans_mean : TransverseLineMeansMean :=
  CFDLean.Exec.FV.Contracts.Blocks.transverse_lineMeans_mean

theorem cartesian_lobatto_mean : CartesianLobattoMean :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_lobatto_mean

theorem scaleFactor_eq_min : ScaleFactorEqMin :=
  CFDLean.Exec.FV.Contracts.Blocks.scaleFactor_eq_min

theorem scaled_sample_mem : ScaledSampleMem :=
  CFDLean.Exec.FV.Contracts.Blocks.scaled_sample_mem

theorem scaled_samples_mean : ScaledSamplesMean :=
  CFDLean.Exec.FV.Contracts.Blocks.scaled_samples_mean

theorem reconstructedTransfer_gauss : ReconstructedTransferGauss :=
  CFDLean.Exec.FV.Contracts.Blocks.reconstructedTransfer_gauss

theorem cartesianIntegrate_eq_sum : CartesianIntegrateEqSum :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesianIntegrate_eq_sum

theorem scalar_weno_periodic_contract : ScalarWenoPeriodicContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_weno_periodic_contract

theorem cartesianWenoPoint_component_mean : CartesianWenoPointComponentMean :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesianWenoPoint_component_mean

theorem scalar_weno_cartesian_contract : ScalarWenoCartesianContract :=
  CFDLean.Exec.FV.Contracts.Blocks.scalar_weno_cartesian_contract

theorem lineMeans_component : LineMeansComponent :=
  CFDLean.Exec.FV.CartesianWeno.lineMeans_component

theorem eulerLine_strict_domain : EulerLineStrictDomain :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_strict_domain

theorem eulerLine_modelContract : EulerLineModelContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_modelContract

theorem eulerLine_fluxContract : EulerLineFluxContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_fluxContract

theorem eulerLine_lobatto_mean : EulerLineLobattoMean :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_lobatto_mean

theorem eulerLine_reconstructedRun_mem : EulerLineReconstructedRunMem :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_reconstructedRun_mem

theorem eulerCartesian_reconstructedRun_mem : EulerCartesianReconstructedRunMem :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_reconstructedRun_mem

theorem eulerLine_muscl_contract : EulerLineMusclContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_muscl_contract

theorem eulerLine_weno_contract : EulerLineWenoContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerLine_weno_contract

theorem eulerCartesian_muscl_contract : EulerCartesianMusclContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_muscl_contract

theorem eulerCartesian_weno_contract : EulerCartesianWenoContract :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerCartesian_weno_contract

theorem reconstructedCFL_iff_normalized : ReconstructedCFLIffNormalized :=
  CFDLean.Exec.FV.Contracts.Blocks.reconstructedCFL_iff_normalized

theorem point_reconstructedStep_eq_driver : PointReconstructedStepEqDriver :=
  CFDLean.Exec.FV.Contracts.Blocks.point_reconstructedStep_eq_driver

theorem cartesian_reconstructedStep_eq_driver : CartesianReconstructedStepEqDriver :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_reconstructedStep_eq_driver

theorem eulerCartesianMusclTrace_eq_raw_lift : EulerCartesianMusclTraceEqRawLift :=
  CFDLean.Exec.FV.Contracts.Blocks.eulerCartesianMusclTrace_eq_raw_lift

theorem cartesian_midpoint_reconstructedStep_eq_driver : CartesianMidpointReconstructedStepEqDriver :=
  CFDLean.Exec.FV.Contracts.Blocks.cartesian_midpoint_reconstructedStep_eq_driver

end CFDLean.Verification.BlocksHOVerify

import CFDLean.Verification.BlocksHOChallenge

/-! Opt-in comparator challenge for BlocksHO. -/
set_option warn.sorry false

namespace CFDLean.Verification.BlocksHOVerify

open CFDLean.Verification.BlocksHOChallenge

theorem sum_externalOccurrences : SumExternalOccurrences := sorry
theorem subcell_average_mem : SubcellAverageMem := sorry
theorem subcell_update_average : SubcellUpdateAverage := sorry
theorem subcell_residual_sum : SubcellResidualSum := sorry
theorem subcell_residual_zero : SubcellResidualZero := sorry
theorem subcell_central_cancel : SubcellCentralCancel := sorry
theorem subcell_flux_mem : SubcellFluxMem := sorry
theorem reconstructed_fe_mem : ReconstructedFeMem := sorry
theorem advance_reconstructed_mem : AdvanceReconstructedMem := sorry
theorem reconstructedRun_mem : ReconstructedRunMem := sorry
theorem limited_midpoints_mem : LimitedMidpointsMem := sorry
theorem uniform_muscl_midpoints : UniformMusclMidpoints := sorry
theorem uniform_muscl_mean : UniformMusclMean := sorry
theorem uniform_muscl_trace_mem : UniformMusclTraceMem := sorry
theorem directional_muscl_midpoints : DirectionalMusclMidpoints := sorry
theorem directional_muscl_mean : DirectionalMusclMean := sorry
theorem directional_muscl_trace_mem : DirectionalMusclTraceMem := sorry
theorem cartesian_barth_jespersen_trace_bounds : CartesianBarthJespersenTraceBounds := sorry
theorem cartesian_barth_jespersen_mean : CartesianBarthJespersenMean := sorry
theorem reconstructedTransfer_point : ReconstructedTransferPoint := sorry
theorem chain_reconstructionContract : ChainReconstructionContract := sorry
theorem chain_partitionContract : ChainPartitionContract := sorry
theorem periodicChain_partition : PeriodicChainPartition := sorry
theorem periodicChain_reconstruction : PeriodicChainReconstruction := sorry
theorem cartesianChain_partition : CartesianChainPartition := sorry
theorem cartesianChain_reconstruction : CartesianChainReconstruction := sorry
theorem unlimited_muscl_trace_outside : UnlimitedMusclTraceOutside := sorry
theorem rawLineTraces_eq_lift : RawLineTracesEqLift := sorry
theorem scalar_muscl_periodic_contract : ScalarMusclPeriodicContract := sorry
theorem scalar_muscl_cartesian_contract : ScalarMusclCartesianContract := sorry
theorem scalar_barth_jespersen_cartesian_contract : ScalarBarthJespersenCartesianContract := sorry
theorem cartesian_linear_pair_mean : CartesianLinearPairMean := sorry
theorem scalar_cartesian_midpoint_contract : ScalarCartesianMidpointContract := sorry
theorem lobatto_mean : LobattoMean := sorry
theorem transverse_quadrature_mean : TransverseQuadratureMean := sorry
theorem transverse_lineMeans_mean : TransverseLineMeansMean := sorry
theorem cartesian_lobatto_mean : CartesianLobattoMean := sorry
theorem scaleFactor_eq_min : ScaleFactorEqMin := sorry
theorem scaled_sample_mem : ScaledSampleMem := sorry
theorem scaled_samples_mean : ScaledSamplesMean := sorry
theorem reconstructedTransfer_gauss : ReconstructedTransferGauss := sorry
theorem cartesianIntegrate_eq_sum : CartesianIntegrateEqSum := sorry
theorem scalar_weno_periodic_contract : ScalarWenoPeriodicContract := sorry
theorem cartesianWenoPoint_component_mean : CartesianWenoPointComponentMean := sorry
theorem scalar_weno_cartesian_contract : ScalarWenoCartesianContract := sorry
theorem lineMeans_component : LineMeansComponent := sorry
theorem eulerLine_strict_domain : EulerLineStrictDomain := sorry
theorem eulerLine_modelContract : EulerLineModelContract := sorry
theorem eulerLine_fluxContract : EulerLineFluxContract := sorry
theorem eulerLine_lobatto_mean : EulerLineLobattoMean := sorry
theorem eulerLine_reconstructedRun_mem : EulerLineReconstructedRunMem := sorry
theorem eulerCartesian_reconstructedRun_mem : EulerCartesianReconstructedRunMem := sorry
theorem eulerLine_muscl_contract : EulerLineMusclContract := sorry
theorem eulerLine_weno_contract : EulerLineWenoContract := sorry
theorem eulerCartesian_muscl_contract : EulerCartesianMusclContract := sorry
theorem eulerCartesian_weno_contract : EulerCartesianWenoContract := sorry
theorem reconstructedCFL_iff_normalized : ReconstructedCFLIffNormalized := sorry
theorem point_reconstructedStep_eq_driver : PointReconstructedStepEqDriver := sorry
theorem cartesian_reconstructedStep_eq_driver : CartesianReconstructedStepEqDriver := sorry
theorem eulerCartesianMusclTrace_eq_raw_lift : EulerCartesianMusclTraceEqRawLift := sorry
theorem cartesian_midpoint_reconstructedStep_eq_driver : CartesianMidpointReconstructedStepEqDriver := sorry

end CFDLean.Verification.BlocksHOVerify

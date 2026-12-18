import CFDLean.Verification.F8Statements

namespace CFDLean.Verification.F8Verify

open F8Statements

theorem checkedGeometry_incidentEdges : CheckedGeometry_incidentEdges :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.checkedGeometry_incidentEdges

theorem patchPartition_sound : PatchPartition_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.patchPartition_sound

theorem lineEulerEmbedding_agrees : LineEulerEmbedding_agrees :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerEmbedding_agrees

theorem lineEulerFE_agrees : LineEulerFE_agrees :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerFE_agrees

theorem lineEulerTableau_agrees : LineEulerTableau_agrees :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.lineEulerTableau_agrees

theorem pressureWall_components : PressureWall_components :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.pressureWall_components

theorem reflectedWall_eq_rusanov : ReflectedWall_eq_rusanov :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.reflectedWall_eq_rusanov

theorem wall_entropyPotential : Wall_entropyPotential :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.wall_entropyPotential

theorem reflectedWall_entropy_nonnegative : ReflectedWall_entropy_nonnegative :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.reflectedWall_entropy_nonnegative

theorem classification_sound : Classification_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.classification_sound

theorem classification_area_sound : Classification_area_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.classification_area_sound

theorem subInflow_velocityProjections : SubInflow_velocityProjections :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.subInflow_velocityProjections

theorem subOutflow_pressureOnly : SubOutflow_pressureOnly :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.subOutflow_pressureOnly

theorem uniformPhysical_consistent : UniformPhysical_consistent :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.uniformPhysical_consistent

theorem physicalFE_component_balance : PhysicalFE_component_balance :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.physicalFE_component_balance

theorem physicalSSP_component_balance : PhysicalSSP_component_balance :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.physicalSSP_component_balance

theorem rusanovBar_implies_tadmor : RusanovBar_implies_tadmor :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.rusanovBar_implies_tadmor

theorem physicalFE_entropy_budget : PhysicalFE_entropy_budget :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.physicalFE_entropy_budget

theorem physicalSSP_entropy_budget : PhysicalSSP_entropy_budget :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.physicalSSP_entropy_budget

theorem verifyBoundaryRun_sound : VerifyBoundaryRun_sound :=
  @F8Driver.verifyBoundaryRun_sound

theorem uncontaminatedWindow_sound : UncontaminatedWindow_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.uncontaminatedWindow_sound

theorem measurementTime_sound : MeasurementTime_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.measurementTime_sound

theorem replayBoundaryStep_sound : ReplayBoundaryStep_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.replayBoundaryStep_sound

theorem boundedLine_FE_local : BoundedLine_FE_local :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.boundedLine_FE_local

theorem boundedLine_window : BoundedLine_window :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.boundedLine_window

theorem physicalLineTransfer_transverse : PhysicalLineTransfer_transverse :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.physicalLineTransfer_transverse

theorem referenceAdvance_cast : ReferenceAdvance_cast :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.referenceAdvance_cast

theorem referenceForward_entropy : ReferenceForward_entropy :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.referenceForward_entropy

theorem referenceSSP_entropy : ReferenceSSP_entropy :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.referenceSSP_entropy

theorem exactEntropy_sound : ExactEntropy_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.exactEntropy_sound

theorem referenceFE_budgetUpper_sound : ReferenceFE_budgetUpper_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.referenceFE_budgetUpper_sound

theorem referenceSSP_budgetUpper_sound : ReferenceSSP_budgetUpper_sound :=
  @CFDLean.Exec.FV.Contracts.EulerBoundary.referenceSSP_budgetUpper_sound

end CFDLean.Verification.F8Verify

import CFDLean.Verification.F7Statements

/-! F7 comparator baseline with independently reviewed statements. -/

namespace CFDLean.Verification.F7Verify

open F7Statements

theorem nativeThermodynamics_agree : NativeThermodynamics :=
  @CFDLean.Exec.FV.Contracts.EulerFace.nativeThermodynamics_agree

theorem normalProjection_pressure : NormalPressure :=
  @CFDLean.Exec.FV.Contracts.EulerFace.normalProjection_pressure

theorem logInterval_sound : RealLogEnclosure :=
  @CFDLean.Exec.E1.Interval.logInterval_sound

theorem checkNativeFace_sound : NativeFace :=
  @CFDLean.Exec.FV.Contracts.EulerFace.checkNativeFace_sound

theorem endpoints_agree : EndpointSpeeds :=
  @CFDLean.Exec.FV.Contracts.EulerFace.endpoints_agree

theorem selectWaveBound_sound : BoundedWave :=
  @CFDLean.Exec.FV.Contracts.EulerFace.selectWaveBound_sound

theorem selectGreedy_sound : GreedyFace :=
  @CFDLean.Exec.FV.Contracts.EulerFace.selectGreedy_sound

theorem selectedEulerFE_entropy {I : Type} [Fintype I] : SelectedFE I :=
  @CFDLean.Exec.FV.Contracts.EulerFace.selectedEulerFE_entropy I _

theorem selectedEulerSSP_entropy : SelectedSSP :=
  @CFDLean.Exec.FV.Contracts.EulerFace.selectedEulerSSP_entropy

theorem endpointTransfer_agree : EndpointTransfers :=
  @CFDLean.Exec.FV.Contracts.EulerFace.endpointTransfer_agree

theorem verifyRun_sound {S : Type} : ReferenceReplaySound S :=
  @CFDLean.Exec.FV.Contracts.EulerFace.verifyRun_sound S

end CFDLean.Verification.F7Verify

import CFDLean.Verification.F6Statements

/-! F6 comparator baseline with independently pinned statements. -/

namespace CFDLean.Verification.F6Verify

open F6Statements

theorem certifyBurgersLineSegments_sound : BurgersLineSegments :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.certifyBurgersLineSegments_sound

theorem certifyEulerLineSegments_sound : EulerLineSegments :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.certifyEulerLineSegments_sound

theorem certifyBurgersCartesianSegments_sound : BurgersCartesianSegments :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.certifyBurgersCartesianSegments_sound

theorem certifyEulerCartesianSegments_sound : EulerCartesianSegments :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.certifyEulerCartesianSegments_sound

theorem eulerLineSegmentMargins_sound : EulerLineSegmentMargins :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.eulerLineSegmentMargins_sound

theorem eulerCartesianSegmentMargins_sound : EulerCartesianSegmentMargins :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.eulerCartesianSegmentMargins_sound

theorem burgersLineLegacyStageBounds_agree : BurgersLegacyStages :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.burgersLineLegacyStageBounds_agree

theorem burgersLineShadowSegments_sound : BurgersShadowSegments :=
  @CFDLean.Exec.FV.Contracts.LongHorizon.burgersLineShadowSegments_sound

end CFDLean.Verification.F6Verify

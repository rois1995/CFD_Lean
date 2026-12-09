import CFDLean.Verification.FV1DUnifiedChallenge

/-! Opt-in comparator challenge for the FV1D-U step refinement statements. -/
set_option warningAsError false

namespace CFDLean.Verification.FV1DUnifiedVerify

open CFDLean.Verification.FV1DUnifiedChallenge

theorem euler_muscl_step_refines : EulerMusclStepRefines := sorry
theorem burgers_graded_rk2_refines : BurgersGradedRk2Refines := sorry
theorem burgers_graded_rk3_refines : BurgersGradedRk3Refines := sorry
theorem burgers_weno_rk2_refines : BurgersWenoRk2Refines := sorry
theorem euler_rk3_refines : EulerSsprk3Refines := sorry
theorem euler_rk2_refines : EulerSsprk2Refines := sorry

end CFDLean.Verification.FV1DUnifiedVerify

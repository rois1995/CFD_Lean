import CFDLean.Verification.FV1DUnifiedChallenge
import CFDLean.Exec.UnifiedMUSCLRefinement
import CFDLean.Exec.UnifiedBurgersRefinement
import CFDLean.Exec.FV1DUnifiedSSPRefinement

/-! Bridges from the U1L-1 implementation proofs to the comparator statements. -/

namespace CFDLean.Verification.FV1DUnifiedVerify

open CFDLean.Verification.FV1DUnifiedChallenge

theorem euler_muscl_step_refines : EulerMusclStepRefines := CFDLean.Exec.FV1D.eulerMusclStep_refines
theorem burgers_graded_rk2_refines : BurgersGradedRk2Refines := CFDLean.Exec.burgersNonuniformSsprk2_refines
theorem burgers_graded_rk3_refines : BurgersGradedRk3Refines := CFDLean.Exec.burgersNonuniformSsprk3_refines
theorem burgers_weno_rk2_refines : BurgersWenoRk2Refines := CFDLean.Exec.burgersWenoSsprk2_refines
theorem euler_rk3_refines : EulerSsprk3Refines := CFDLean.Exec.FV1D.eulerSsprk3Step_refines
theorem euler_rk2_refines : EulerSsprk2Refines := CFDLean.Exec.FV1D.eulerSsprk2Step_refines

end CFDLean.Verification.FV1DUnifiedVerify

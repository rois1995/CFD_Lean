import CFDLean.Verification.BurgersE0SharedChallenge

/-! Independent comparator obligations for the shared uniform Burgers schedule. -/
set_option warningAsError false

namespace CFDLean.Verification.BurgersE0SharedVerify

open BurgersE0SharedChallenge

theorem euler_step_refines : EulerStepRefines := sorry
theorem ssprk3_step_refines : SSPRK3StepRefines := sorry
theorem ssprk3_run_refines : SSPRK3RunRefines := sorry
theorem ssprk3_run_bounds : SSPRK3RunBounds := sorry
theorem ssprk3_run_sum : SSPRK3RunSum := sorry
theorem ssprk3_run_total_variation : SSPRK3RunTotalVariation := sorry

end CFDLean.Verification.BurgersE0SharedVerify

import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.FV.Instances.BurgersPeriodic

namespace CFDLean.Verification.ContractsAPriori
open CFDLean.Exec FV.Contracts.APriori

/-- The nonzero four-step error and all three guards of the common FE fixture. -/
theorem four_cells :
    let b := forwardEuler (17/16) (1/4) (1/32)
    b.peak ≤ maxFinite ∧ 4 * (17/16 : ℚ) * (1/32) ≤ 1/4 ∧ 1 + 4*b.error ≤ 17/16 ∧
      27/2^61 ≤ 4*b.error ∧ 4*b.error < 1/2^46 := by decide +kernel

/-- At fixed Courant number the executed quotient can overflow before multiplication by dt. -/
theorem tiny_width :
    let d : ℚ := 16/2^1074
    let t : ℚ := 1/2^1074
    4*t ≤ d ∧ maxFinite < (forwardEuler 1 d t).peak ∧
      ((FV1D.Compatibility.uniformBurgersFirstOrder (Float.ofBits 16) (Float.ofBits 1) #[-1, 1, 1]).map Float.isFinite) =
        #[false, false, false] := by decide +kernel

end CFDLean.Verification.ContractsAPriori

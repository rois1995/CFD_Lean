import CFDLean.Exec.FV.Contracts.SSP

noncomputable section
namespace CFDLean.Verification.ContractsC1SSP

open CFDLean.Exec CFDLean.Exec.FV

private def safe (x : ℝ) := x = 0 ∨ x = 1
private def E (x : ℝ) : ℝ := if x = 0 then 1 else if x = 1 then 2 else -1
private def mix (a x b y : ℝ) := a*x+b*y

example (x : ℝ) (h : safe x) : 0 ≤ E x := by
  rcases h with rfl | rfl <;> norm_num [E]

-- U and E(U) are safe, while the actual third FE input is 1/2 and the RK3 output is negative.
example : safe 0 ∧ safe (E 0) ∧ ¬ safe (mix (3/4) 0 (1/4) (E (E 0))) ∧
    runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => E) (fun _ => mix) () () 0 = (-(2/3) : ℝ) := by
  rw [ssprk3Tableau_autonomous]
  change safe 0 ∧ safe (E 0) ∧ ¬ safe _ ∧ mix (1/3) 0 (2/3) (E (mix (3/4) 0 (1/4) (E (E 0)))) = _
  norm_num [safe, E, mix]

end CFDLean.Verification.ContractsC1SSP

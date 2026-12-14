import CFDLean.Exec.FV.Contracts.Burgers

namespace CFDLean.Verification.ContractsC1Burgers

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts

-- Equality elaborates only if the independent derivation has the old quantified type.
example : @burgers_step_bounds = @Burgers.Schemes.RusanovForwardEuler.step_bounds := rfl

example (c : Fin 1) : burgersStep 1 4 (fun _ : Fin 1 => 0) c ∈ Set.Icc (0 : ℝ) 0 := by
  apply burgers_bounds <;> norm_num [Burgers.Rusanov.waveSpeed]

-- At the non-strict endpoint, a right-moving jump on the two-cell periodic line mixes both means.
example : burgersStep 1 (1/2) (![0, 1] : Fin 2 → ℝ) 0 = 1/2 := by
  rw [burgersStep, uniformStep, advance_firstOrder _ _ (show RealStateOps Instances.burgers from ⟨rfl,rfl,rfl,rfl⟩)
    _ _ _ _ (fun _ => rfl)]
  change 0 - (1/2/1) * ((1/2 * (1*(0*0/2)+1*(1*1/2)) - ((abs (1:ℝ)) * max (abs 0) (abs 1)*(1/2))*(1-0)) -
    (1/2 * (1*(1*1/2)+1*(0*0/2)) - ((abs (1:ℝ)) * max (abs 1) (abs 0)*(1/2))*(0-1))) = _
  norm_num

end CFDLean.Verification.ContractsC1Burgers

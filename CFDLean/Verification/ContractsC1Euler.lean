import CFDLean.Exec.FV.Contracts.Euler

noncomputable section
namespace CFDLean.Verification.ContractsC1Euler

open CFDLean.Exec CFDLean.Exec.FV.Contracts CFDLean.Euler1D

-- The old and new promised statements have definitionally equal types.
example : @euler_step_admissible = @step_admissible := rfl

private def rest (r : ℝ) : Vector 3 := ![r, 0, r/2]

private theorem restSpeed (r : ℝ) (hr : 0 < r) : endpointSpeed 2 (rest r) = 1 := by
  simp [endpointSpeed, decode, Conservative.pressure, squareSum, rest, Matrix.cons_val_two]
  field_simp [hr.ne']
  ring

private theorem restFlux (r : ℝ) : flux 2 (rest r) = ![0, r/2, 0] := by
  funext k
  fin_cases k <;> simp [flux, encode, physicalFlux, dot, decode, Conservative.pressure, squareSum,
    rest, Matrix.cons_val_two]
  ring

example : let u : Fin 1 → Vector 3 := fun _ => rest 1
    eulerCFL 2 1 1 u ∧ 1 < 1*(speed 2 (u 0) (u 0) + speed 2 (u 0) (u 0)) := by
  dsimp only
  constructor
  · intro j
    norm_num [speed, restSpeed]
  · norm_num [speed, restSpeed]

private def field : Fin 3 → Vector 3 := ![rest 1, rest 2, rest 3]

example : eulerStep 2 1 1 field 1 = ![2, -(1/2), 1] := by
  have left : field (prevIdx 1) = rest 1 := rfl
  have center : field 1 = rest 2 := rfl
  have right : field (nextIdx 1) = rest 3 := rfl
  have a : speed 2 (field (prevIdx 1)) (field 1) = 1 := by
    rw [left, center]; norm_num [speed, restSpeed]
  have b : speed 2 (field 1) (field (nextIdx 1)) = 1 := by
    rw [right, center]; norm_num [speed, restSpeed]
  rw [euler_split_update 2 1 1 field 1 (by rw [a]; norm_num) (by rw [b]; norm_num)]
  simp only [a, b]
  simp only [left, center, right, restFlux]
  funext k
  fin_cases k <;> norm_num [rest, Matrix.cons_val_two]

end CFDLean.Verification.ContractsC1Euler

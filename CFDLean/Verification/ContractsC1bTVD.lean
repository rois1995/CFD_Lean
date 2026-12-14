import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.E1.Limiter
import CFDLean.Exec.FV.Contracts.BurgersMinmodTVD

namespace CFDLean.Verification.ContractsC1bTVD

open CFDLean.Exec
open CFDLean.Exec.FV1D (burgersStep)
open CFDLean.Exec.FV1D.Compatibility (uniformBurgersMUSCL gradedBurgersMUSCL)
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def field := #[(0 : ℚ), 1/2, 1]
private def uniform := uniformBurgersMUSCL Scalar.minmod 1 (1/8) field
private def graded := gradedBurgersMUSCL Scalar.minmod (1/8) #[1, 2, 1] field
private def firstOrder := burgersStep .firstOrder .forwardEuler (.uniform (1 : ℚ)) (1/8) field

-- Hold the field, model, Rusanov transfer, mesh and FE tableau fixed.
example : firstOrder = #[13/128, 31/64, 117/128] := by decide +kernel
example : burgersStep (.muscl .minmod) .forwardEuler (.uniform (1 : ℚ)) (1/8) field = uniform := by
  decide +kernel
example : firstOrder.toList.sum = field.toList.sum ∧ uniform.toList.sum = field.toList.sum := by
  decide +kernel

-- The same reconstruction at 3/2 exceeds the sufficient CFL and leaves [0,1].
example : let out := burgersStep (.muscl .minmod) .forwardEuler (.uniform (1 : ℚ)) (3/2) field
    ¬ (6 * (3/2 : ℚ) ≤ 1) ∧ out[0]! = 147/128 ∧ 1 < out[0]! := by
  decide +kernel

private def unequalSlopes : Array ℚ := #[0, 1/4, 1]

-- Change just the limiter on unequal same-sign slopes so its choice affects the step.
example : burgersStep (.muscl .minmod) .forwardEuler (.uniform (1 : ℚ)) (1/8) unequalSlopes =
    #[193/2048, 259/1024, 1849/2048] := by decide +kernel
example : burgersStep (.muscl .vanLeer) .forwardEuler (.uniform (1 : ℚ)) (1/8) unequalSlopes =
    #[769/8192, 1015/4096, 7441/8192] := by decide +kernel

example : uniform = #[49/512, 119/256, 481/512] ∧ graded = #[109/1152, 551/1152, 1093/1152] := by
  decide +kernel
example : (uniform ++ graded).all (fun u => decide (0 ≤ u ∧ u ≤ 1)) = true ∧
    totalVariationArray field = 2 ∧ totalVariationArray uniform = 27/16 ∧
    totalVariationArray graded = 41/24 := by decide +kernel

private def widths : Array ℝ := #[1, 2, 1]

private theorem widths_pos (i : ℕ) (hi : i < widths.size) : 0 < widths[i] := by
  change i < 3 at hi
  interval_cases i <;> norm_num [widths]

-- At θ = 2 the face from width 1 to width 2 would require 4 ≤ 3.
example : ¬ (meshOf (n := 3) widths rfl widths_pos).MeshRatio 2 := by
  intro ratio
  have bad := (meshOf_meshRatio_iff (n := 3) widths rfl widths_pos 2).mp ratio ⟨0, by decide⟩
  norm_num [widths, nextIdx] at bad

end CFDLean.Verification.ContractsC1bTVD

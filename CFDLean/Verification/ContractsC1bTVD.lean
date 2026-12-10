import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.BurgersMinmodTVD

namespace CFDLean.Verification.ContractsC1bTVD

open CFDLean.Exec
open CFDLean.Exec.FV1D.Compatibility (uniformBurgersMUSCL gradedBurgersMUSCL)
open scoped CFDLean.Exec.E1

private def field := #[(0 : ℚ), 1/2, 1]
private def uniform := uniformBurgersMUSCL Scalar.minmod 1 (1/8) field
private def graded := gradedBurgersMUSCL Scalar.minmod (1/8) #[1, 2, 1] field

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

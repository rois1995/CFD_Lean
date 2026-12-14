import CFDLean.Exec.FV.Contracts.Blocks.HO.Tableau

namespace CFDLean.ReviewCases.BlockHOLocal

/- The fictitious unit weight accepts this update. The boundary weight is one sixth. -/
example : (3/8 : ℚ) * 2 ≤ 1 ∧ ¬ (3/8 : ℚ) * 2 ≤ 1/6 ∧
    (1/6 : ℚ) - (3/8) * (1 - 0) = -5/24 := by
  norm_num

/- The exact linear mean can agree while the trace lies outside the interval. -/
example : ((-1/4 : ℚ) + 5/4) / 2 = 1/2 ∧ ¬ (-1/4 : ℚ) ∈ Set.Icc 0 1 := by
  norm_num [Set.mem_Icc]

/- A γ = 2 mean can have positive pressure even when a reconstructed trace fails. -/
private def pressure (ρ momentum energy : ℚ) := energy - momentum * momentum / (2 * ρ)

example : pressure 1 1 1 = 1/2 ∧ pressure 1 2 1 = -1 := by
  norm_num [pressure]

/- The three incidences at either side and their auxiliary partners give rate six. -/
example : (1/4 : ℚ) * 2 ≤ 1/2 ∧ ¬ (1/4 : ℚ) * (3 + 3) ≤ 1/2 ∧
    (1/2 : ℚ) - (1/4) * 3 = -1/4 ∧ (1/12 : ℚ) * (3 + 3) ≤ 1/2 ∧
    (1/2 : ℚ) - (1/12) * 3 = 1/4 := by
  norm_num

end CFDLean.ReviewCases.BlockHOLocal

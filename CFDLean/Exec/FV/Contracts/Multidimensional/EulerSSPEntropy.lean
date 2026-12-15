import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropyCell
import CFDLean.Time.SSP

/-! Convex entropy through the exact shared SSPRK3 weights, for any Euler dimension. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

/-- Compose the three actual FE budgets with the two convex SSPRK3 blends. -/
theorem eulerSSP_localBalance {k : Nat} {domain : Set (Fin k → ℝ)} {entropy : (Fin k → ℝ) → ℝ}
    (convex : ConvexOn ℝ domain entropy) {u u₁ u₂ u₄ : Fin k → ℝ}
    (h₀ : u ∈ domain) (h₂ : u₂ ∈ domain) (h₄ : u₄ ∈ domain)
    {loss₀ loss₁ loss₃ : ℝ} (first : entropy u₁ ≤ entropy u - loss₀)
    (second : entropy u₂ ≤ entropy u₁ - loss₁)
    (third : entropy u₄ ≤ entropy ((3/4 : ℝ) • u + (1/4 : ℝ) • u₂) - loss₃) :
    let out := (1/3 : ℝ) • u + (2/3 : ℝ) • u₄
    out ∈ domain ∧ entropy out ≤ entropy u - (loss₀ + loss₁)/6 - (2/3) * loss₃ := by
  dsimp only
  constructor
  · exact convex.1 h₀ h₄ (by norm_num) (by norm_num) (by norm_num)
  · have middle := convex.2 h₀ h₂ (show 0 ≤ (3/4 : ℝ) by norm_num) (show 0 ≤ (1/4 : ℝ) by norm_num)
      (by norm_num)
    have final := convex.2 h₀ h₄ (show 0 ≤ (1/3 : ℝ) by norm_num) (show 0 ≤ (2/3 : ℝ) by norm_num)
      (by norm_num)
    simp only [smul_eq_mul] at middle final
    linarith only [first, second, third, middle, final]

end CFDLean.Exec.FV.Contracts.Multidimensional

import CFDLean.Exec.FV.Contracts.Blocks.HO.SampleConvexity
import Mathlib.Tactic.Module

/-! Convex feasibility for a common radial factor and one weighted entropy budget. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open scoped BigOperators

variable {I S : Type} [Fintype I] [AddCommGroup S] [Module ℝ S]

noncomputable def radialSample (mean value : S) (factor : ℝ) : S :=
  mean + factor • (value - mean)

theorem radial_preserves_mean (weight : I → ℝ) (value : I → S) (mean : S) (factor : ℝ)
    (normalized : (∑ i, weight i) = 1) (conservative : (∑ i, weight i • value i) = mean) :
    (∑ i, weight i • radialSample mean (value i) factor) = mean :=
  Blocks.radial_sample_mean weight value mean factor normalized conservative

/-- The nodal domain can include the intersection with the coordinate range. -/
def RadialFeasible (domain : Set S) (entropy : S → ℝ) (weight : I → ℝ) (value : I → S)
    (mean : S) (budget factor : ℝ) : Prop :=
  (∀ i, radialSample mean (value i) factor ∈ domain) ∧
  (∑ i, weight i * entropy (radialSample mean (value i) factor)) ≤ budget

theorem radial_feasible_prefix {domain : Set S} {entropy : S → ℝ}
    (convex : ConvexOn ℝ domain entropy) {weight : I → ℝ}
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1)
    {value : I → S} {mean : S} {budget upper lower : ℝ}
    (meanInDomain : mean ∈ domain) (meanInBudget : entropy mean ≤ budget)
    (low : 0 ≤ lower) (high : lower ≤ upper)
    (accepted : RadialFeasible domain entropy weight value mean budget upper) :
    RadialFeasible domain entropy weight value mean budget lower := by
  rcases (low.trans high).eq_or_lt with hz | positive
  · have eq : lower = 0 := le_antisymm (high.trans hz.ge) low
    subst lower
    simpa [RadialFeasible, radialSample, ← Finset.sum_mul, normalized]
      using And.intro (fun _ : I => meanInDomain) meanInBudget
  let scale := lower / upper
  have scaleLo : 0 ≤ scale := div_nonneg low positive.le
  have scaleHi : scale ≤ 1 := (div_le_one positive).2 high
  have complement := sub_nonneg.mpr scaleHi
  have scaleMul : scale * upper = lower := div_mul_cancel₀ _ positive.ne'
  have mix (i : I) : radialSample mean (value i) lower =
      (1 - scale) • mean + scale • radialSample mean (value i) upper := by
    conv_lhs => rw [← scaleMul]
    unfold radialSample
    module
  refine ⟨fun i => ?_, ?_⟩
  · rw [mix]
    exact convex.1 meanInDomain (accepted.1 i) complement scaleLo (sub_add_cancel _ _)
  calc
    _ ≤ ∑ i, weight i * ((1 - scale) * entropy mean +
          scale * entropy (radialSample mean (value i) upper)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mix i]
      exact mul_le_mul_of_nonneg_left
        (convex.2 meanInDomain (accepted.1 i) complement scaleLo (sub_add_cancel _ _)) (nonnegative i)
    _ = (1 - scale) * entropy mean +
          scale * (∑ i, weight i * entropy (radialSample mean (value i) upper)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, normalized, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (1 - scale) * budget + scale * budget :=
      add_le_add (mul_le_mul_of_nonneg_left meanInBudget complement)
        (mul_le_mul_of_nonneg_left accepted.2 scaleLo)
    _ = budget := by ring

end CFDLean.Exec.FV.Contracts.EulerHO

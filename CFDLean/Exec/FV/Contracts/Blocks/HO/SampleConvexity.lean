import CFDLean.Exec.FV.Contracts.Blocks.HO.Interfaces
import Mathlib.Analysis.Convex.Jensen

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

/-- The selected samples bound any convex functional of their conservative mean. -/
theorem ReconstructionContract.convex_le_sampleMean
    {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ} {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} {traces : rule.Traces (S := S)}
    {exterior : ExteriorTrace (ℝ × Nat) m S} {K : Set S} {time : ℝ} {u : CellField m S}
    (h : ReconstructionContract samples traces exterior K time u)
    {f : S → ℝ} (convex : ConvexOn ℝ K f) (cell : m.Cell) :
    f (u cell) ≤ ∑ j, samples.weight cell j * f (samples.value cell j) := by
  rw [← h.mean cell]
  exact convex.map_sum_le (fun j _ => h.weights_nonneg cell j) (h.weights_sum cell)
    (fun j _ => h.samples_mem cell j)

/-- Radial scaling at one common factor preserves a normalized conservative mean. -/
theorem radial_sample_mean {I S : Type} [Fintype I] [AddCommGroup S] [Module ℝ S]
    (weight : I → ℝ) (value : I → S) (mean : S) (factor : ℝ)
    (total : (∑ i, weight i) = 1) (conservative : (∑ i, weight i • value i) = mean) :
    (∑ i, weight i • (mean + factor • (value i - mean))) = mean := by
  calc
    _ = ∑ i, (weight i • mean + factor • (weight i • value i - weight i • mean)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_add, smul_comm (weight i) factor, smul_sub]
    _ = mean := by
      simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_smul, total, one_smul, conservative, sub_self, smul_zero, add_zero]

end CFDLean.Exec.FV.Contracts.Blocks

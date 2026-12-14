import CFDLean.Exec.FV.Contracts.Blocks.HO.Local

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

variable {S : Type} {m : Mesh ℝ} {quadrature : FaceQuadrature m}
variable {samples : ReconstructionSamples quadrature S}

/-- The scheduler reads a rate divided by the weighted sample volume exactly once. -/
theorem reconstructedCFL_iff_normalized (partition : SubcellPartition samples)
    (traces : quadrature.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (rate : m.Area → S → S → ℝ) (time dt : ℝ) (positive : ∀ cell, 0 < m.measure cell) :
    ReconstructedCFL partition traces exterior rate time dt ↔
      ∀ cell j, 0 < samples.weight cell j →
        dt * (partition.rateSum cell traces exterior rate time j /
          (samples.weight cell j * m.measure cell)) ≤ 1 := by
  refine ⟨?_, ?_⟩ <;> intro cfl cell j weight
  · rw [← mul_div_assoc, div_le_one (mul_pos weight (positive cell))]
    exact cfl cell j weight
  · have normalized := cfl cell j weight
    rwa [← mul_div_assoc, div_le_one (mul_pos weight (positive cell))] at normalized

end CFDLean.Exec.FV.Contracts.Blocks

end

import CFDLean.Exec.FV.Contracts.Blocks.HO.SampleConvexity
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropy

/-! Convex entropy of the selected Euler reconstruction samples. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Blocks Multidimensional
open scoped BigOperators

/-- The Jensen deficit of conservative selected samples is nonnegative. -/
theorem quadrature_mean {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
    {rule : FaceQuadrature m} {samples : ReconstructionSamples rule S}
    {traces : rule.Traces (S := S)} {exterior : ExteriorTrace (ℝ × Nat) m S}
    {K : Set S} {time : ℝ} {u : CellField m S} {entropy : S → ℝ}
    (h : ReconstructionContract samples traces exterior K time u)
    (convex : ConvexOn ℝ K entropy) (cell : m.Cell) :
    0 ≤ (∑ j, samples.weight cell j * entropy (samples.value cell j)) - entropy (u cell) :=
  sub_nonneg.mpr (h.convex_le_sampleMean convex cell)


/-- The planar Euler Jensen deficit uses the established physical entropy. -/
theorem planar_quadrature_entropy {m : Mesh ℝ} {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule (Mesh2D.Euler.State ℝ)}
    {traces : rule.Traces (S := Mesh2D.Euler.State ℝ)}
    {exterior : ExteriorTrace (ℝ × Nat) m (Mesh2D.Euler.State ℝ)}
    {gamma time : ℝ} {u : CellField m (Mesh2D.Euler.State ℝ)}
    (hg : 1 < gamma)
    (h : ReconstructionContract samples traces exterior (euler2DDomain gamma) time u)
    (cell : m.Cell) :
    0 ≤ (∑ j, samples.weight cell j * physicalEulerEntropy gamma (samples.value cell j)) -
      physicalEulerEntropy gamma (u cell) :=
  quadrature_mean h (physicalEulerEntropy_convex hg) cell

/-- The line deficit uses the same entropy after inserting zero transverse momentum. -/
theorem line_quadrature_entropy {m : Mesh ℝ} {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule (FV1D.EulerState ℝ)}
    {traces : rule.Traces (S := FV1D.EulerState ℝ)}
    {exterior : ExteriorTrace (ℝ × Nat) m (FV1D.EulerState ℝ)}
    {gamma time : ℝ} {u : CellField m (FV1D.EulerState ℝ)}
    (hg : 1 < gamma)
    (h : ReconstructionContract samples traces exterior
      (embedEulerLine ⁻¹' euler2DDomain gamma) time u) (cell : m.Cell) :
    0 ≤ (∑ j, samples.weight cell j *
      physicalEulerEntropy gamma (embedEulerLine (samples.value cell j))) -
      physicalEulerEntropy gamma (embedEulerLine (u cell)) :=
  quadrature_mean h ((physicalEulerEntropy_convex hg).comp_linearMap embedEulerLine) cell

end CFDLean.Exec.FV.Contracts.EulerHO

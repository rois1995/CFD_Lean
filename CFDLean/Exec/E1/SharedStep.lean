import CFDLean.Exec.E1.Budget
import CFDLean.Exec.FV.SpatialCompatibility

namespace CFDLean.Exec.E1
open CFDLean.Exec.FV1D.Compatibility

/-- Carry the accepted E1 real per-cell bound to the shared uniform Burgers step. -/
theorem real_shared_cell_bound {dx dt : Float} {old : Array Float} {budget x t : ℚ}
    {qs : Array ℚ} (accepted : checkStep dx dt old budget = true)
    (hx : value dx = some x) (ht : value dt = some t) (hu : old.mapM value = some qs)
    (i : Nat) (r : ℝ)
    (hr : (uniformBurgersFirstOrder (x : ℝ) (t : ℝ) (qs.map fun q : ℚ => (q : ℝ)))[i]? =
      some r) :
    ∃ q : ℚ, ((uniformBurgersFirstOrder dx dt old)[i]?.bind value) = some q ∧
      |(q : ℝ) - r| ≤ (budget : ℝ) := by
  rw [← eulerStepArray_eqGeneric] at hr ⊢
  exact real_cell_bound accepted hx ht hu i r hr

end CFDLean.Exec.E1

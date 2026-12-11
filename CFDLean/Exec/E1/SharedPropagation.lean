import CFDLean.Exec.E1.Propagation
import CFDLean.Exec.FV.SpatialCompatibility

namespace CFDLean.Exec.E1
open CFDLean.Exec CFDLean.Time CFDLean.Exec.FV1D.Compatibility CFDLean.Burgers.Rusanov
open scoped BigOperators

/-- Transport accepted trace words and prefix bounds to the shared periodic Burgers step. -/
theorem checkPropagation_shared_sound {dx dt A : Float} {states : Array (Array Float)}
    {budgets : Array ℚ} {bounds : List ℚ}
    (accepted : checkPropagation dx dt A states budgets = some bounds) :
    ∃ (x t a : ℚ), value dx = some x ∧ value dt = some t ∧ value A = some a ∧
      (0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) ∧
      states.size = budgets.size + 1 ∧
      (∀ j < budgets.size,
        (states[j+1]?.getD #[]).map Float.toBits =
          (uniformBurgersFirstOrder dx dt (states[j]?.getD #[])).map Float.toBits) ∧
      ∃ (nonzero : NeZero (states[0]?.getD #[]).size)
          (U : ℕ → Fin (states[0]?.getD #[]).size → ℝ),
        letI := nonzero
        ∀ k ≤ budgets.size, ∃ (qs : Array ℚ) (b : ℚ)
            (V : Fin (states[0]?.getD #[]).size → ℝ),
          (states[k]?.getD #[]).mapM value = some qs ∧
          Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
          Represents (run (uniformBurgersFirstOrder (x : ℝ) (t : ℝ)) k (Array.ofFn (U 0))) V ∧
          bounds[k]? = some b ∧
          (b : ℝ) = ((states[0]?.getD #[]).size : ℝ) * (x : ℝ) *
            ∑ j ∈ Finset.range k, (budgets[j]! : ℝ) ∧
          (x : ℝ) * l1Distance (U k) V ≤ (b : ℝ) := by
  obtain ⟨x, t, a, hx, ht, ha, params, count, nz, U, prefixes⟩ :=
    checkPropagation_sound accepted
  let _ := nz
  refine ⟨x, t, a, hx, ht, ha, params, count, ?_, nz, U, ?_⟩
  · intro j hj
    have hc := accepted
    simp only [checkPropagation, checkPropagationWith, hx, ht, ha, Bool.and_eq_true, decide_eq_true_eq] at hc
    split at hc
    next h =>
      have hs := h.2 ⟨j, hj⟩
      simp only [Propagation.stepOK, Propagation.stepOKWith, Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin] at hs
      simpa only [eulerStepArray_eqGeneric] using hs.1
    next => simp at hc
  · intro k hk
    obtain ⟨qs, b, dec, rep, bound, sum, err⟩ := prefixes k hk
    refine ⟨qs, b, _, dec, rep, ?_, bound, sum, err⟩
    exact run_refines (fun _ _ h => by
      rw [← eulerStepArray_eqGeneric]
      exact eulerStepArray_refines (x : ℝ) (t : ℝ) h) k (represents_ofFn (U 0))

end CFDLean.Exec.E1

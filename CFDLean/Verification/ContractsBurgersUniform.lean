import CFDLean.Exec.Refinement

namespace CFDLean.Exec.FV.Contracts

open CFDLean CFDLean.Exec.FV1D.Compatibility
open CFDLean.Burgers.Rusanov CFDLean.Scalar

/-- The exact discrete Rusanov step on the same uniform periodic grid and tableau. -/
noncomputable def uniformBurgersReference {n : ℕ} [NeZero n] (method : FV1D.TimeIntegrator)
    (dx dt : ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  match method with
  | .forwardEuler => eulerStep (finGrid n) dx dt
  | .ssprk2 => ssprk2Step (finGrid n) dx dt
  | .ssprk3 => ssprk3Step (finGrid n) dx dt

theorem uniformBurgersSchedule_refines (method : FV1D.TimeIntegrator) (dx dt : ℝ) :
    RefinedBy (uniformBurgersSchedule method dx dt)
      (fun _ _ => uniformBurgersReference method dx dt) := by
  intro n inst a u input
  cases method
  · exact uniformBurgersFirstOrder_refines dx dt input
  · exact axpby_refines _ _ input
      (uniformBurgersFirstOrder_refines dx dt (uniformBurgersFirstOrder_refines dx dt input))
  · exact uniformBurgersSSPRK3_refines dx dt input

theorem uniformBurgersSchedule_size {α : Type} [Scalar α] (method : FV1D.TimeIntegrator)
    (dx dt : α) (a : Array α) : (uniformBurgersSchedule method dx dt a).size = a.size := by
  let step := uniformBurgersFirstOrder dx dt
  have stepSize (u : Array α) : (step u).size = u.size := by simp [step, uniformBurgersFirstOrder]
  cases method
  · exact stepSize _
  · change (axpby Scalar.half a Scalar.half (step (step a))).size = a.size
    simp [axpby, stepSize]
  · change (axpby Scalar.third a Scalar.twoThirds
      (step (axpby Scalar.threeQuarters a Scalar.quarter (step (step a))))).size = a.size
    simp [axpby, stepSize]

/-- At every iteration the shared exact-real evolution keeps the initial box and its variation bound. -/
theorem run_uniformBurgersSchedule_stable (method : FV1D.TimeIntegrator)
    (dx dt m M : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : 2 * (dt * max |m| |M|) ≤ dx) (a : Array ℝ) (hb : EntriesBetween m M a) (k : ℕ) :
    EntriesBetween m M (run (uniformBurgersSchedule method dx dt) k a) ∧
      totalVariationArray (run (uniformBurgersSchedule method dx dt) k a) ≤ totalVariationArray a := by
  have stable (n : ℕ) [NeZero n] (u : Fin n → ℝ) (j : ℕ)
      (inBox : u ∈ FiniteVolume.boundedStates m M) :
      (uniformBurgersReference method dx dt)^[j] u ∈ FiniteVolume.boundedStates m M ∧
        FiniteVolume.totalVariation (finGrid n) ((uniformBurgersReference method dx dt)^[j] u) ≤
          FiniteVolume.totalVariation (finGrid n) u := by
    cases method
    · exact eulerStep_iterate_stable _ dx dt m M hdx hdt hcfl u inBox j
    · exact ssprk2Step_iterate_stable _ dx dt m M hdx hdt hcfl u inBox j
    · exact ssprk3Step_iterate_stable _ dx dt m M hdx hdt hcfl u inBox j
  exact ⟨run_entriesBetween (uniformBurgersSchedule_size method dx dt)
      (uniformBurgersSchedule_refines method dx dt) (fun n _ u j h => (stable n u j h).1) hb k,
    run_totalVariationArray_le (uniformBurgersSchedule_size method dx dt)
      (uniformBurgersSchedule_refines method dx dt) (fun n _ u j h => (stable n u j h).2) hb k⟩

/-- Every shared uniform periodic real step conserves the sum of the cells. -/
theorem run_uniformBurgersSchedule_sum (method : FV1D.TimeIntegrator) (dx dt : ℝ)
    (hdx : dx ≠ 0) (a : Array ℝ) (k : ℕ) :
    sumArray (run (uniformBurgersSchedule method dx dt) k a) = sumArray a := by
  apply run_sumArray (uniformBurgersSchedule_size method dx dt) (uniformBurgersSchedule_refines method dx dt)
  intro n inst u
  cases method
  · exact eulerStep_sum _ dx dt hdx u
  · exact ssprk2Step_sum _ dx dt hdx u
  · exact ssprk3Step_sum _ dx dt hdx u

end CFDLean.Exec.FV.Contracts

import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics

/-! Shared check of the weighted moment of the exact decoded native samples. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open Mesh2D (Values)
open scoped BigOperators

structure ReconstructionBudgetInput (n : Nat) where
  mean : CartesianEuler.State ℚ
  weights : Values ℚ n
  samples : Values (CartesianEuler.State ℚ) n

def ReconstructionBudgetInput.moment {n : Nat} (data : ReconstructionBudgetInput n) :
    CartesianEuler.State ℚ :=
  Vector.ofFn fun k => (∑ j : Fin n, data.weights[j] * data.samples[j][k]) - data.mean[k]

def ReconstructionBudgetInput.ofGroups (mean : CartesianEuler.State ℚ) (weights : Array ℚ)
    (groups : Array (HighOrderNative.Samples (CartesianEuler.State Float))) :
    Except FaceFailure (ReconstructionBudgetInput weights.size) := do
  let nodes ← (recordedSampleValues groups).mapM fun state => CartesianEuler.pack <$> exactState state
  let Decidable.isTrue count := (inferInstance : Decidable (nodes.size = weights.size))
    | throw { reason := "entropy-sample-count-mismatch" }
  return ⟨mean, weights.toVector, ⟨nodes, count⟩⟩

/-- Use the frozen componentwise binary64 scale on the exact decoded values. -/
def ReconstructionBudgetInput.withinMomentBound {n : Nat} (data : ReconstructionBudgetInput n) : Bool :=
  let residual := data.moment
  (List.finRange 4).all (fun k =>
      let scale := ∑ j : Fin n, data.weights[j] * |data.samples[j][k]|
      |residual[k]| ≤ max 1 (max |data.mean[k]| scale) / (2^40 : ℚ))

theorem ReconstructionBudgetInput.withinMomentBound_sound {n : Nat}
    (data : ReconstructionBudgetInput n) (accepted : data.withinMomentBound = true) (k : Fin 4) :
    |data.moment[k]| ≤
      max 1 (max |data.mean[k]| (∑ j : Fin n, data.weights[j] * |data.samples[j][k]|)) / (2^40 : ℚ) := by
  unfold ReconstructionBudgetInput.withinMomentBound at accepted
  exact of_decide_eq_true (List.all_eq_true.mp accepted k (List.mem_finRange k))

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendBalance

/-! Exact decoded moment checks and outward reconstruction entropy allowances. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open E1.Interval
open Mesh2D (Values)
open scoped BigOperators

structure ReconstructionBudgetInput (n : Nat) where
  mean : CartesianEuler.State ℚ
  weights : Values ℚ n
  samples : Values (CartesianEuler.State ℚ) n

def ReconstructionBudgetInput.moment {n : Nat} (data : ReconstructionBudgetInput n) :
    CartesianEuler.State ℚ :=
  Vector.ofFn fun k => (∑ j : Fin n, data.weights[j] * data.samples[j][k]) - data.mean[k]

def ReconstructionBudgetInput.validate {n : Nat} (data : ReconstructionBudgetInput n)
    (gamma : ℚ) : Except FaceFailure Unit := do
  unless data.weights.toArray.all (fun w => 0 < w) &&
      data.weights.toArray.foldl (· + ·) 0 == 1 do
    throw { reason := "invalid-entropy-sample-weights" }
  unless admissibleQ gamma data.mean.get &&
      data.samples.toArray.all (fun z => admissibleQ gamma z.get) do
    throw { reason := "inadmissible-blend-reconstruction-sample" }
  let residual := data.moment
  unless (List.finRange 4).all (fun k =>
      let scale := ∑ j : Fin n, data.weights[j] * |data.samples[j][k]|
      |residual[k]| ≤ max 1 (max |data.mean[k]| scale) / (2^40 : ℚ)) do
    throw { reason := "blend-reconstruction-moment-mismatch" }

theorem ReconstructionBudgetInput.validate_sound {n : Nat} (data : ReconstructionBudgetInput n) (gamma : ℚ)
    (accepted : data.validate gamma = .ok ()) :
    (∀ j : Fin n, 0 < data.weights[j]) ∧ (∑ j : Fin n, (data.weights[j] : ℝ)) = 1 ∧
      admissibleQ gamma data.mean.get = true ∧
      ∀ j : Fin n, admissibleQ gamma data.samples[j].get = true := by
  unfold ReconstructionBudgetInput.validate at accepted
  simp only [Bind.bind, Except.bind] at accepted
  split at accepted
  · rename_i weights
    split at accepted
    · rename_i admitted
      simp only [Bool.and_eq_true, beq_iff_eq] at weights admitted
      refine ⟨?_, ?_, admitted.1, ?_⟩
      · intro j
        exact of_decide_eq_true (Array.all_eq_true.mp weights.1 j.val (by simp))
      · have total := weights.2
        rw [← Array.foldl_toList, ← List.sum_eq_foldl] at total
        have listEq : data.weights.toArray.toList = List.ofFn (fun j : Fin n => data.weights[j]) := by
          apply List.ext_get <;> simp
        rw [listEq, List.sum_ofFn] at total
        exact_mod_cast total
      · intro j
        exact Array.all_eq_true.mp admitted.2 j.val (by simp)
    · cases accepted
  · cases accepted


structure ReconstructionAllowanceEvaluation (p : Nat) where
  entropyGap : Eval p
  signedMoment : Eval p
  budget : Eval p
  constantReconstruction : Bool

def ReconstructionBudgetInput.evaluate {n : Nat} (data : ReconstructionBudgetInput n)
    (gamma : ℚ) (p : Nat) : ReconstructionAllowanceEvaluation p :=
  if data.samples == Vector.replicate n data.mean then ⟨0, 0, 0, true⟩
  else
    let terms := epoLogTerms p
    let gap := (evaluateSampleEntropy p terms gamma data.mean data.weights data.samples).deficit
    let signedMoment := evaluateEntropyPair p terms gamma data.mean data.moment
    ⟨gap, signedMoment, gap - signedMoment, false⟩

theorem ReconstructionBudgetInput.moment_cast {n : Nat} (data : ReconstructionBudgetInput n) :
    EulerFace.castState data.moment.get =
      (∑ j : Fin n, (data.weights[j] : ℝ) • EulerFace.castState data.samples[j].get) -
        EulerFace.castState data.mean.get := by
  funext k
  change (data.moment[k.val] : ℝ) = _
  simp [ReconstructionBudgetInput.moment, EulerFace.castState, Finset.sum_apply,
    Vector.getElem_ofFn]
  rfl

theorem ReconstructionBudgetInput.evaluate_sound {n : Nat} (data : ReconstructionBudgetInput n)
    (gamma : ℚ) (p : Nat) (normalized : ∑ j : Fin n, (data.weights[j] : ℝ) = 1) :
    ((data.evaluate gamma p).budget).Fits
      (reconstructionAllowance gamma (EulerFace.castState data.mean.get)
        (fun j : Fin n => (data.weights[j] : ℝ)) (fun j => EulerFace.castState data.samples[j].get)) := by
  unfold ReconstructionBudgetInput.evaluate
  split
  · rename_i h
    have same : data.samples = Vector.replicate n data.mean := beq_iff_eq.mp h
    have sample (j : Fin n) : data.samples[j] = data.mean := by simp [same]
    simp only [sample, reconstructionAllowance_constant]
    change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
    simpa only [Rat.cast_zero] using Eval.fitsConstant p 0
  · rw [reconstructionAllowance_eq_gap_sub_moment _ _ _ _ normalized]
    have gap := (evaluateSampleEntropy_sound p (epoLogTerms p) gamma data.mean
      data.weights data.samples).2.2
    have pair := evaluateEntropyPair_sound p (epoLogTerms p) gamma data.mean data.moment
    rw [data.moment_cast] at pair
    exact Eval.fitsSub gap pair

end CFDLean.Exec.FV.Contracts.EulerHO

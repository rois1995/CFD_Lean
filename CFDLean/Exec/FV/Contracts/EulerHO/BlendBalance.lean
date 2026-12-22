import CFDLean.Discrete.FixedMesh
import CFDLean.Exec.FV.Contracts.EulerBoundary.EntropyBalance
import Mathlib.Tactic.Linarith

/-! A limited oriented transfer is shared. Only complete cell budgets are summed. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerHO

open scoped BigOperators

variable {C I B S : Type} [DecidableEq C] [Fintype C] [Fintype I] [Fintype B]
  [AddCommGroup S] [Module ℝ S]

def blendTransfer (factor : ℝ) (low high : S) : S := low + factor • (high - low)

/-- Either incident cell uses the same stored factor because both consume the
same oriented transfer array. The sole surviving amount is the one at the boundary. -/
theorem blended_advance_signed_balance (mesh : Assembly.Interfaces C I B)
    (volume : C → ℝ) (positive : ∀ i, 0 < volume i) (dt : ℝ) (u : C → S)
    (factor : I → ℝ) (boundaryFactor : B → ℝ) (low high : I → S) (lowB highB : B → S) :
    let inside := fun i => blendTransfer (factor i) (low i) (high i)
    let outside := fun f => blendTransfer (boundaryFactor f) (lowB f) (highB f)
    let next := FixedMesh.step volume dt u (FixedMesh.residual mesh inside outside)
    (∑ i, volume i • next i) = (∑ i, volume i • u i) - dt • ∑ f, outside f :=
  FixedMesh.step_balance mesh volume positive dt u _ _

omit [AddCommGroup S] [Module ℝ S] in
/-- Add the accepted complete-cell inequalities with their respective signed
candidate and low-order boundary transfers. -/
theorem blended_entropy_budget (mesh : Assembly.Interfaces C I B) (volume : C → ℝ)
    (positive : ∀ i, 0 < volume i) (dt : ℝ) (entropy : S → ℝ) (candidate low : C → S)
    (candidateG lowG : I → ℝ) (candidateB lowB : B → ℝ)
    (budget : ∀ i,
      entropy (candidate i) + (dt / volume i) * FixedMesh.residual mesh candidateG candidateB i ≤
        entropy (low i) + (dt / volume i) * FixedMesh.residual mesh lowG lowB i) :
    (∑ i, volume i * entropy (candidate i)) + dt * (∑ f, candidateB f) ≤
      (∑ i, volume i * entropy (low i)) + dt * (∑ f, lowB f) := by
  have item i := mul_le_mul_of_nonneg_left (budget i) (positive i).le
  have divide i : volume i * (dt / volume i) = dt := by field_simp [(positive i).ne']
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => item i
  simp only [mul_add, ← mul_assoc, divide, Finset.sum_add_distrib, ← Finset.mul_sum,
    FixedMesh.global_balance] at total
  exact total

/-- A positive tangent of the signed cell comparison rules out every positive
factor along this one-face exact-real correction. -/
theorem blend_face_positive_tangent {gamma : ℝ} (hg : 1 < gamma)
    (low direction : Fin 4 → ℝ) (factor before charge : ℝ) (positive : 0 < factor)
    (lo : low ∈ Blocks.euler2DDomain gamma)
    (next : low + factor • direction ∈ Blocks.euler2DDomain gamma)
    (tangent : 0 < EulerBoundary.statePairing (EulerBoundary.entropyVariables gamma low) direction + charge) :
    Multidimensional.physicalEulerEntropy gamma low + before <
      Multidimensional.physicalEulerEntropy gamma (low + factor • direction) + (before + factor * charge) := by
  have bound := EulerBoundary.physicalEntropy_tangent hg lo next
  have changeAmount : (low + factor • direction) - low = factor • direction := by abel
  rw [changeAmount] at bound
  have scale : EulerBoundary.statePairing (EulerBoundary.entropyVariables gamma low) (factor • direction) =
      factor * EulerBoundary.statePairing (EulerBoundary.entropyVariables gamma low) direction := by
    simp only [EulerBoundary.statePairing, Pi.smul_apply, smul_eq_mul]
    ring
  rw [scale] at bound
  have strict := mul_pos positive tangent
  rw [mul_add] at strict
  linarith only [bound, strict]

omit [DecidableEq C] [AddCommGroup S] [Module ℝ S] in
/-- The sum of the signed supporting tangents is a lower bound for the
global candidate-minus-baseline ledger, including the boundary change. -/
theorem blend_global_positive_tangent {gamma : ℝ} (hg : 1 < gamma)
    (low candidate : C → Fin 4 → ℝ) (volume : C → ℝ) (boundaryChange : ℝ)
    (positive : ∀ i, 0 ≤ volume i)
    (lo : ∀ i, low i ∈ Blocks.euler2DDomain gamma)
    (hi : ∀ i, candidate i ∈ Blocks.euler2DDomain gamma)
    (sign : 0 < (∑ i, volume i * EulerBoundary.statePairing
      (EulerBoundary.entropyVariables gamma (low i)) (candidate i - low i)) + boundaryChange) :
    (∑ i, volume i * Multidimensional.physicalEulerEntropy gamma (low i)) <
      (∑ i, volume i * Multidimensional.physicalEulerEntropy gamma (candidate i)) + boundaryChange := by
  have item (i : C) := mul_le_mul_of_nonneg_left (EulerBoundary.physicalEntropy_tangent hg (lo i) (hi i))
    (positive i)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => item i
  simp only [mul_sub, Finset.sum_sub_distrib] at total
  linarith only [sign, total]

end CFDLean.Exec.FV.Contracts.EulerHO

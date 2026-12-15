import CFDLean.Discrete.FixedMesh
import CFDLean.Entropy.Scalar.FluxCriterion

/-! Quadratic entropy of conservative face transfers on a closed finite-volume mesh. -/

noncomputable section

namespace CFDLean.Scalar.FiniteVolume.ClosedMesh

open scoped BigOperators

variable {C F B : Type*} [Fintype C] [Fintype F] [Fintype B] [IsEmpty B] [DecidableEq C]

/-- `transfer` already includes the face measure and any quadrature weights. -/
def divergence (m : Assembly.Interfaces C F B) (transfer : F → ℝ) : C → ℝ :=
  FixedMesh.residual m transfer (fun _ => 0)

def entropy (volume u : C → ℝ) : ℝ := ∑ c, volume c * quadraticEntropy (u c)

def production (m : Assembly.Interfaces C F B) (u : C → ℝ) (transfer : F → ℝ) : ℝ :=
  ∑ f, (u (m.tail f) - u (m.head f)) * transfer f

def squaredDivergence (m : Assembly.Interfaces C F B) (volume : C → ℝ) (transfer : F → ℝ) : ℝ :=
  ∑ c, (divergence m transfer c)^2 / volume c

/-- Advance using the same fixed-mesh operator used for conservative face assembly. -/
def candidate (m : Assembly.Interfaces C F B) (volume : C → ℝ) (dt : ℝ)
    (u : C → ℝ) (transfer : F → ℝ) : C → ℝ :=
  FixedMesh.step volume dt u (divergence m transfer)

private theorem weightedDivergence (m : Assembly.Interfaces C F B) (u : C → ℝ) (transfer : F → ℝ) :
    ∑ c, u c * divergence m transfer c = production m u transfer := by
  simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro face _
  simp [FixedMesh.interior, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, sub_mul]

/-- The conservative candidate preserves the measure-weighted total. -/
theorem candidate_mass (m : Assembly.Interfaces C F B) (volume : C → ℝ) (dt : ℝ)
    (u : C → ℝ) (transfer : F → ℝ) (positive : ∀ c, 0 < volume c) :
    ∑ c, volume c * candidate m volume dt u transfer c = ∑ c, volume c * u c := by
  simpa only [candidate, divergence, smul_eq_mul] using
    FixedMesh.step_closed m volume positive dt u transfer (fun _ => (0 : ℝ))

/-- The linear term is oriented face work and the time remainder is an exact square. -/
theorem candidate_entropy_change (m : Assembly.Interfaces C F B) (volume : C → ℝ) (dt : ℝ)
    (u : C → ℝ) (transfer : F → ℝ) (positive : ∀ c, 0 < volume c) :
    entropy volume (candidate m volume dt u transfer) - entropy volume u =
      -dt * production m u transfer + dt^2 * squaredDivergence m volume transfer / 2 := by
  have cell (c : C) : volume c * quadraticEntropy (candidate m volume dt u transfer c) -
      volume c * quadraticEntropy (u c) =
    -dt * (u c * divergence m transfer c) +
      (dt^2 / 2) * ((divergence m transfer c)^2 / volume c) := by
    simp only [quadraticEntropy, candidate, FixedMesh.step, smul_eq_mul]
    field_simp [(positive c).ne']
    ring
  unfold entropy
  rw [← Finset.sum_sub_distrib]
  simp only [cell, Finset.sum_add_distrib, ← Finset.mul_sum, weightedDivergence,
    squaredDivergence]
  ring

/-- Sufficient condition for dissipation by the actual conservative candidate. -/
theorem candidate_entropy (m : Assembly.Interfaces C F B) (volume : C → ℝ) (dt : ℝ)
    (u : C → ℝ) (transfer : F → ℝ) (positive : ∀ c, 0 < volume c) (nonneg : 0 ≤ dt)
    (guard : dt * squaredDivergence m volume transfer ≤ 2 * production m u transfer) :
    entropy volume (candidate m volume dt u transfer) ≤ entropy volume u := by
  have bound := mul_le_mul_of_nonneg_left guard nonneg
  rw [← sub_nonpos, candidate_entropy_change m volume dt u transfer positive]
  nlinarith only [bound]

end CFDLean.Scalar.FiniteVolume.ClosedMesh

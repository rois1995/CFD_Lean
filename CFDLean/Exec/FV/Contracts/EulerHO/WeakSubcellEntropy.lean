import CFDLean.Exec.FV.Contracts.Multidimensional.EulerEntropyCell

/-! EPO entropy after conservative averaging of the individually checked subcells. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Multidimensional
open scoped BigOperators

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] {k : Nat}
local notation "State" => Fin k → ℝ

/-- Average the admissible updates with their original positive subcell
weights. A separate incidence identity equates the weighted charges to
the exterior entropy flux, cancelling every auxiliary pair once. -/
theorem subcell_entropy_budget {domain : Set State} {entropy : State → ℝ}
    (convex : ConvexOn ℝ domain entropy) (faces : ∀ i, EulerCellFaces (J i) k)
    (value : I → State) (weight : I → ℝ) (dt volume outward : ℝ)
    (state : ∀ i, value i ∈ domain) (positive : ∀ i, 0 < weight i)
    (normalized : (∑ i, weight i) = 1) (volumePos : 0 < volume) (dtNonneg : 0 ≤ dt)
    (lengths : ∀ i j, 0 ≤ (faces i).length j) (speeds : ∀ i j, 0 < (faces i).rate j)
    (cfl : ∀ i, ∑ j, (faces i).weight (dt / (weight i * volume)) j ≤ 1)
    (closure : ∀ i, ∑ j, (faces i).length j • (faces i).physical j (value i) = 0)
    (entropyClosure : ∀ i, ∑ j, (faces i).length j * (faces i).normalFlux j (value i) = 0)
    (accepted : ∀ i j, RusanovFaceEntropy domain entropy ((faces i).physical j) ((faces i).normalFlux j)
      ((faces i).rate j) (value i) ((faces i).neighbor j))
    (cancel : (∑ i, ∑ j, (faces i).length j * rusanovEntropyFlux entropy ((faces i).normalFlux j)
        ((faces i).rate j) (value i) ((faces i).neighbor j)) = outward) :
    let next := ∑ i, weight i • (faces i).advance (dt / (weight i * volume)) (value i)
    next ∈ domain ∧ entropy next ≤ (∑ i, weight i * entropy (value i)) - (dt / volume) * outward := by
  let next i := (faces i).advance (dt / (weight i * volume)) (value i)
  let charge i := ∑ j, (faces i).length j * rusanovEntropyFlux entropy ((faces i).normalFlux j)
    ((faces i).rate j) (value i) ((faces i).neighbor j)
  have localBound i : next i ∈ domain ∧ entropy (next i) ≤
      entropy (value i) - (dt / (weight i * volume)) * charge i :=
    (faces i).advance_entropy _ _ convex (state i) (div_nonneg dtNonneg (mul_pos (positive i) volumePos).le)
      (lengths i) (speeds i) (cfl i) (closure i) (entropyClosure i) (accepted i)
  have domainAll : ∀ i, next i ∈ domain := fun i => (localBound i).1
  have nonneg : ∀ i, 0 ≤ weight i := fun i => (positive i).le
  change (∑ i, weight i • next i) ∈ domain ∧ _
  refine ⟨convex.1.sum_mem (fun i _ => nonneg i) normalized (fun i _ => domainAll i), ?_⟩
  apply (convex.map_sum_le (fun i _ => nonneg i) normalized (fun i _ => domainAll i)).trans
  simp only [smul_eq_mul]
  have budget i : weight i * entropy (next i) ≤ weight i * entropy (value i) - (dt / volume) * charge i := by
    have h := mul_le_mul_of_nonneg_left (localBound i).2 (nonneg i)
    have factor : weight i * (dt / (weight i * volume)) = dt / volume := by
      field_simp [(positive i).ne', volumePos.ne']
    simpa [mul_sub, ← mul_assoc, factor] using h
  have sumBound := Finset.sum_le_sum (s := Finset.univ) fun i _ => budget i
  have sumCharge : (∑ i, charge i) = outward := cancel
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, sumCharge] using sumBound

end CFDLean.Exec.FV.Contracts.EulerHO

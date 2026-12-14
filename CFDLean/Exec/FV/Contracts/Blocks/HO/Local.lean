import CFDLean.Exec.FV.Contracts.Blocks.HO.Interfaces
import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

variable {S : Type} [AddCommGroup S] [Module ℝ S]

/-- A conservative convex average of admissible subcell states lies in the same set. -/
theorem subcell_average_mem {I : Type} [Fintype I] {K : Set S} (convex : Convex ℝ K)
    (weight : I → ℝ) (updated : I → S) (nonneg : ∀ i, 0 ≤ weight i)
    (total : ∑ i, weight i = 1) (members : ∀ i, updated i ∈ K) :
    (∑ i, weight i • updated i) ∈ K :=
  convex.sum_mem (fun i _ => nonneg i) total (fun i _ => members i)

/-- Averaging updates on the weighted subvolumes advances the original volume by the summed residual. -/
theorem subcell_update_average {I : Type} [Fintype I] (weight : I → ℝ)
    (sample residual : I → S) (dt volume : ℝ) (positive : 0 < volume)
    (inactive : ∀ i, weight i = 0 → residual i = 0) :
    (∑ i, weight i • (sample i - (dt / (weight i * volume)) • residual i)) =
      (∑ i, weight i • sample i) - (dt / volume) • (∑ i, residual i) := by
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_sub, smul_smul]
  by_cases h : weight i = 0
  · rw [inactive i h, smul_zero, smul_zero]
  · have eq : weight i * (dt / (weight i * volume)) = dt / volume := by
      field_simp [h, positive.ne']
    rw [eq]

variable {m : Mesh ℝ} {rule : FaceQuadrature m}
variable {samples : ReconstructionSamples rule S}

namespace SubcellPartition

variable (partition : SubcellPartition samples) (cell : m.Cell)

/-- Use the unscaled face area at both sides of every auxiliary transfer. -/
def pair (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S) (time : ℝ) :
    partition.Occurrence cell → S × S
  | .inl edge => rule.pair traces exterior time edge.1.val.face edge.2
  | .inr (edge, _) =>
    let transfer := partition.auxiliary cell edge
    (samples.value cell transfer.owner, samples.value cell transfer.neighbor)

def signedTransfer (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (e : partition.Occurrence cell) : S :=
  let states := partition.pair cell traces exterior time e
  partition.multiplier cell e • partition.orient cell e
    (flux (partition.area cell e) states.1 states.2)

def residual (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (j : Fin (samples.count cell)) : S :=
  ∑ e : partition.Occurrence cell, if partition.sample cell e = j
    then partition.signedTransfer cell traces exterior flux time e else 0

def rateSum (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (rate : m.Area → S → S → ℝ) (time : ℝ) (j : Fin (samples.count cell)) : ℝ :=
  ∑ e : partition.Occurrence cell, if partition.sample cell e = j then
    let states := partition.pair cell traces exterior time e
    partition.multiplier cell e * rate (partition.area cell e) states.1 states.2 else 0

end SubcellPartition

/-- Integrate the same samples selected by the reconstruction contract. -/
def reconstructedTransfer (rule : FaceQuadrature m) (traces : rule.Traces (S := S))
    (exterior : ExteriorTrace (ℝ × Nat) m S) (flux : NumericalTransfer m.Area S) (time : ℝ)
    (face : m.Face) : S :=
  ∑ j : Fin (rule.count face),
    let states := rule.pair traces exterior time face j
    rule.multiplier face j • flux (m.area face) states.1 states.2

theorem subcell_residual_sum (partition : SubcellPartition samples)
    (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (cell : m.Cell) :
    (∑ j, partition.residual cell traces exterior flux time j) =
      ∑ k ∈ contrib m cell, k.orient (reconstructedTransfer rule traces exterior flux time k.face) := by
  classical
  unfold SubcellPartition.residual
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ e : ExternalOccurrence rule cell ⊕ (Fin (partition.auxiliaryCount cell) × Bool),
    partition.signedTransfer cell traces exterior flux time e) = _
  rw [Fintype.sum_sum_type]
  have aux : ∀ e : Fin (partition.auxiliaryCount cell),
      partition.signedTransfer cell traces exterior flux time (.inr (e, true)) +
        partition.signedTransfer cell traces exterior flux time (.inr (e, false)) = 0 := by
    intro e
    simp [SubcellPartition.signedTransfer, SubcellPartition.pair, SubcellPartition.area,
      SubcellPartition.orient, SubcellPartition.incoming, SubcellPartition.multiplier, smul_neg]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, aux, Finset.sum_const_zero, add_zero]
  change (∑ e : ExternalOccurrence rule cell,
    let states := rule.pair traces exterior time e.1.val.face e.2
    rule.multiplier e.1.val.face e.2 • e.1.val.orient
      (flux (m.area e.1.val.face) states.1 states.2)) = _
  rw [sum_externalOccurrences cell (fun k j =>
    let states := rule.pair traces exterior time k.face j
    rule.multiplier k.face j • k.orient (flux (m.area k.face) states.1 states.2))]
  apply Finset.sum_congr rfl
  intro k _
  cases side : k.2 <;> simp [Contribution.orient, side, reconstructedTransfer, smul_neg, Finset.sum_neg_distrib]

/-- The subcell residual of an unused sample vanishes independently of the flux. -/
theorem subcell_residual_zero [AddCommGroup m.Area] (partition : SubcellPartition samples)
    (geometry : SubcellPartitionContract partition)
    (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (cell : m.Cell)
    (j : Fin (samples.count cell)) (inactive : samples.weight cell j = 0) :
    partition.residual cell traces exterior flux time j = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases selected : partition.sample cell e = j
  · have multiplier := geometry.zero_weight cell e (by simpa only [selected] using inactive)
    simp [selected, SubcellPartition.signedTransfer, multiplier]
  · simp [selected]

private theorem sum_by_group {I G X : Type} [Fintype I] [Fintype G] [DecidableEq G]
    [AddCommMonoid X] (group : I → G) (value : I → X) :
    (∑ g, ∑ i, if group i = g then value i else 0) = ∑ i, value i := by
  rw [Finset.sum_comm]
  simp

/-- Cancel the physical flux at a single subcell state within equal-multiplier groups. -/
theorem subcell_central_cancel [AddCommGroup m.Area] {K : Set S} (model : Model ℝ m.Area S)
    (state : ModelContract model K) (partition : SubcellPartition samples)
    (geometry : SubcellPartitionContract partition) (cell : m.Cell) (j : Fin (samples.count cell))
    (positive : 0 < samples.weight cell j) :
    (∑ e : partition.Occurrence cell, if partition.sample cell e = j then
      partition.multiplier cell e • partition.orient cell e
        (model.flux (partition.area cell e) (samples.value cell j)) else 0) = 0 := by
  classical
  let physical : m.Area →+ S := AddMonoidHom.mk' (fun a => model.flux a (samples.value cell j))
    (fun a b => state.fluxAdd a b (samples.value cell j))
  have oriented (e : partition.Occurrence cell) :
      partition.orient cell e (model.flux (partition.area cell e) (samples.value cell j)) =
        physical (partition.orient cell e (partition.area cell e)) := by
    change partition.orient cell e (physical (partition.area cell e)) = _
    cases side : partition.incoming cell e <;> simp [SubcellPartition.orient, side]
  rw [← sum_by_group (partition.group cell)]
  apply Finset.sum_eq_zero
  intro g _
  have cancels : (∑ e : partition.Occurrence cell,
      if partition.sample cell e = j ∧ partition.group cell e = g
      then physical (partition.orient cell e (partition.area cell e)) else 0) = 0 := by
    calc
      _ = physical (∑ e : partition.Occurrence cell,
          if partition.sample cell e = j ∧ partition.group cell e = g
          then partition.orient cell e (partition.area cell e) else 0) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : partition.sample cell e = j ∧ partition.group cell e = g <;> simp [h]
      _ = 0 := by rw [geometry.closed cell j positive g, map_zero]
  calc
    _ = partition.groupMultiplier cell g • (∑ e : partition.Occurrence cell,
          if partition.sample cell e = j ∧ partition.group cell e = g
          then physical (partition.orient cell e (partition.area cell e)) else 0) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases eqGroup : partition.group cell e = g
      · by_cases eqSample : partition.sample cell e = j
        · simp only [eqGroup, eqSample, and_self, ite_true, oriented]
          rw [geometry.same_multiplier cell e, eqGroup]
        · simp [eqGroup, eqSample]
      · simp [eqGroup]
    _ = 0 := by rw [cancels, smul_zero]

/-- The subcell bound counts every external and auxiliary incidence on its own weighted volume. -/
def ReconstructedCFL (partition : SubcellPartition samples)
    (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (rate : m.Area → S → S → ℝ) (time dt : ℝ) : Prop :=
  ∀ cell j, 0 < samples.weight cell j →
    dt * partition.rateSum cell traces exterior rate time j ≤ samples.weight cell j * m.measure cell

end CFDLean.Exec.FV.Contracts.Blocks

end

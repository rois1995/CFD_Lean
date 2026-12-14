import CFDLean.Exec.FV.Contracts.Blocks.HO.Local

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

variable {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
variable {rule : FaceQuadrature m} {samples : ReconstructionSamples rule S}
variable {K : Set S} {u : CellField m S} {time : ℝ}
variable {traces : rule.Traces (S := S)} {exterior : ExteriorTrace (ℝ × Nat) m S}

private theorem face_sample_pair_mem
    (reconstruction : ReconstructionContract samples traces exterior K time u)
    (boundary : BoundaryContract exterior K)
    (ordinal : Fin m.orderedFaces.size) (point : Fin (rule.count m.orderedFaces[ordinal])) :
    let pair := rule.pair traces exterior time m.orderedFaces[ordinal] point
    pair.1 ∈ K ∧ pair.2 ∈ K := by
  classical
  let face := m.orderedFaces[ordinal]
  let owner := m.incidentCell (m.owner face)
  let own : Contribution m := (ordinal, false)
  have own_mem : own ∈ contrib m owner := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let ownEdge : ExternalOccurrence rule owner := ⟨⟨own, own_mem⟩, point⟩
  have own_eq : samples.value owner (samples.boundary owner ownEdge) =
      (rule.pair traces exterior time face point).1 :=
    reconstruction.selected owner ownEdge
  have left : (rule.pair traces exterior time face point).1 ∈ K :=
    own_eq ▸ reconstruction.samples_mem owner (samples.boundary owner ownEdge)
  refine ⟨left, ?_⟩
  cases neighbor : m.neighbor face with
  | inl inc =>
    let cell := m.incidentCell inc
    let edge : Contribution m := (ordinal, true)
    have edge_mem : edge ∈ contrib m cell := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((m.neighbor face).getLeft?).map m.incidentCell = some cell
      rw [neighbor]
      rfl
    let opposite : ExternalOccurrence rule cell := ⟨⟨edge, edge_mem⟩, point⟩
    have right_eq : samples.value cell (samples.boundary cell opposite) =
        (rule.pair traces exterior time face point).2 :=
      reconstruction.selected cell opposite
    exact right_eq ▸ reconstruction.samples_mem cell (samples.boundary cell opposite)
  | inr tag =>
    change (rule.pair traces exterior time face point).2 ∈ K
    have right_eq : (rule.pair traces exterior time face point).2 =
        exterior (time, point.val) face tag (traces face point (m.owner face)) := by
      simp [FaceQuadrature.pair, facePair, neighbor]
    rw [right_eq]
    exact boundary.inK (time, point.val) face tag left

variable (partition : SubcellPartition samples) (cell : m.Cell)

private theorem pair_mem (reconstruction : ReconstructionContract samples traces exterior K time u)
    (boundary : BoundaryContract exterior K) (e : partition.Occurrence cell) :
    let pair := partition.pair cell traces exterior time e
    pair.1 ∈ K ∧ pair.2 ∈ K := by
  cases e with
  | inl edge =>
    exact face_sample_pair_mem reconstruction boundary edge.1.val.1 edge.2
  | inr side =>
    let a := partition.auxiliary cell side.1
    exact ⟨reconstruction.samples_mem cell a.owner, reconstruction.samples_mem cell a.neighbor⟩

private theorem sample_eq_side (reconstruction : ReconstructionContract samples traces exterior K time u)
    (e : partition.Occurrence cell) :
    let pair := partition.pair cell traces exterior time e
    samples.value cell (partition.sample cell e) =
      if partition.incoming cell e then pair.2 else pair.1 := by
  cases e with
  | inl edge => exact reconstruction.selected cell edge
  | inr side =>
    obtain ⟨e, incoming⟩ := side
    cases incoming <;> rfl

private theorem multiplier_nonneg [AddCommGroup m.Area]
    (reconstruction : ReconstructionContract samples traces exterior K time u)
    (geometry : SubcellPartitionContract partition) (e : partition.Occurrence cell) :
    0 ≤ partition.multiplier cell e := by
  cases e with
  | inl edge => exact reconstruction.multipliers_nonneg edge.1.val.face edge.2
  | inr side => exact geometry.auxiliary_nonneg cell side.1

private theorem weighted_update_mem {I : Type} [Fintype I] (convex : Convex ℝ K)
    (x : S) (hx : x ∈ K) (w : I → ℝ) (y : I → S) (nonneg : ∀ i, 0 ≤ w i)
    (total : (∑ i, w i) ≤ 1) (members : ∀ i, y i ∈ K) :
    x - (∑ i, w i • (x - y i)) ∈ K := by
  let weights : Option I → ℝ
    | none => 1 - ∑ i, w i
    | some i => w i
  let values : Option I → S
    | none => x
    | some i => y i
  have avg := subcell_average_mem convex weights values (by
    intro i
    cases i
    · exact sub_nonneg.mpr total
    · exact nonneg _) (by
    rw [Fintype.sum_option]
    dsimp only [weights]
    ring) (by
    intro i
    cases i
    · exact hx
    · exact members _)
  have update : x - (∑ i, w i • (x - y i)) =
      (1 - ∑ i, w i) • x + ∑ i, w i • y i := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    module
  rw [update]
  simpa only [Fintype.sum_option, weights, values] using avg

variable {model : Model ℝ m.Area S} {flux : NumericalTransfer m.Area S}
variable {rate : m.Area → S → S → ℝ} {central : ℝ}

private theorem subcell_witness (transfer : FluxContract model K flux rate central)
    (reconstruction : ReconstructionContract samples traces exterior K time u)
    (boundary : BoundaryContract exterior K) (e : partition.Occurrence cell) :
    let pair := partition.pair cell traces exterior time e
    let x := samples.value cell (partition.sample cell e)
    ∃ μ ∈ Set.Icc 0 (rate (partition.area cell e) pair.1 pair.2), ∃ y ∈ K,
      partition.orient cell e (flux (partition.area cell e) pair.1 pair.2) =
        central • partition.orient cell e (model.flux (partition.area cell e) x) + μ • (x - y) := by
  let z := partition.pair cell traces exterior time e
  let a := partition.area cell e
  have picked := sample_eq_side partition cell reconstruction e
  obtain ⟨hl, hr⟩ : z.1 ∈ K ∧ z.2 ∈ K := pair_mem partition cell reconstruction boundary e
  dsimp only
  cases side : partition.incoming cell e
  · obtain ⟨μ, hμ, y, hy, identity⟩ := transfer.owner a hl hr
    refine ⟨μ, hμ, y, hy, ?_⟩
    rw [picked]
    simpa [SubcellPartition.orient, side, a, z] using identity
  · obtain ⟨μ, hμ, y, hy, identity⟩ := transfer.neighbor a hl hr
    refine ⟨μ, hμ, y, hy, ?_⟩
    rw [picked]
    simp only [SubcellPartition.orient, side, ite_true]
    change -(flux a z.1 z.2) = _
    rw [identity]
    module

/-- Each positive-weight sample has an admissible first-order-type update under its own CFL. -/
theorem subcell_flux_mem [AddCommGroup m.Area] (state : ModelContract model K)
    (transfer : FluxContract model K flux rate central)
    (geometry : SubcellPartitionContract partition)
    (reconstruction : ReconstructionContract samples traces exterior K time u)
    (boundary : BoundaryContract exterior K) (dt : ℝ) (nonnegDt : 0 ≤ dt)
    (positiveVolume : 0 < m.measure cell) (j : Fin (samples.count cell))
    (positiveWeight : 0 < samples.weight cell j)
    (cfl : dt * partition.rateSum cell traces exterior rate time j ≤ samples.weight cell j * m.measure cell) :
    samples.value cell j - (dt / (samples.weight cell j * m.measure cell)) •
      partition.residual cell traces exterior flux time j ∈ K := by
  classical
  let x := samples.value cell j
  let volume := samples.weight cell j * m.measure cell
  let ratio := dt / volume
  have vp : 0 < volume := mul_pos positiveWeight positiveVolume
  have rp : 0 ≤ ratio := div_nonneg nonnegDt vp.le
  choose μ hμ v hv identity using fun e => subcell_witness partition cell transfer reconstruction boundary e
  let coefficient (e : partition.Occurrence cell) :=
    if partition.sample cell e = j then partition.multiplier cell e * μ e else 0
  have coefficients_nonneg (e : partition.Occurrence cell) : 0 ≤ coefficient e := by
    unfold coefficient
    split
    · exact mul_nonneg (multiplier_nonneg partition cell reconstruction geometry e) (hμ e).1
    · exact le_rfl
  have sum_le : (∑ e, coefficient e) ≤ partition.rateSum cell traces exterior rate time j := by
    unfold SubcellPartition.rateSum
    apply Finset.sum_le_sum
    intro e _
    unfold coefficient
    split <;> rename_i selected
    · simpa only [SubcellPartition.rateSum, selected, ite_true] using
        mul_le_mul_of_nonneg_left (hμ e).2 (multiplier_nonneg partition cell reconstruction geometry e)
    · simp
  have total : (∑ e, ratio * coefficient e) ≤ 1 := by
    rw [← Finset.mul_sum]
    change dt / volume * _ ≤ 1
    rw [div_mul_eq_mul_div, div_le_one vp]
    exact (mul_le_mul_of_nonneg_left sum_le nonnegDt).trans cfl
  have residual_eq : partition.residual cell traces exterior flux time j =
      ∑ e, coefficient e • (x - v e) := by
    unfold SubcellPartition.residual
    calc
      _ = ∑ e : partition.Occurrence cell,
        ((central • (if partition.sample cell e = j then partition.multiplier cell e •
          partition.orient cell e (model.flux (partition.area cell e) x) else 0)) +
          coefficient e • (x - v e)) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases selected : partition.sample cell e = j
        · simp only [selected, ite_true, SubcellPartition.signedTransfer, identity,
            coefficient, x, smul_add, smul_smul]
          rw [mul_comm (partition.multiplier cell e) central]
        · simp [selected, coefficient]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum,
          subcell_central_cancel model state partition geometry cell j positiveWeight,
          smul_zero, zero_add]
  rw [residual_eq, Finset.smul_sum]
  simp only [smul_smul]
  exact weighted_update_mem state.convex x (reconstruction.samples_mem cell j)
    (fun e => ratio * coefficient e) v (fun e => mul_nonneg rp (coefficients_nonneg e)) total hv

/-- Use the shared scatter and inverse-volume update for the integrated reconstructed flux. -/
def reconstructedStep (model : Model ℝ m.Area S) (cells : CellIndex m)
    (rule : FaceQuadrature m) (traces : rule.Traces (S := S))
    (exterior : ExteriorTrace (ℝ × Nat) m S) (flux : NumericalTransfer m.Area S)
    (time dt : ℝ) (u : CellField m S) : CellField m S :=
  advanceFV model
    (fvOperator model 1 (fun _ _ => scatter model cells (reconstructedTransfer rule traces exterior flux time)))
    time dt u

/-- Admissible actual samples and their local CFL preserve the domain in the reconstructed mean update. -/
theorem reconstructed_fe_mem [AddCommGroup m.Area] (cells : CellIndex m)
    (state : ModelContract model K) (transfer : FluxContract model K flux rate central)
    (mesh : MeshContract m) (boundary : BoundaryContract exterior K)
    (partition : SubcellPartition samples) (geometry : SubcellPartitionContract partition)
    (reconstruction : ReconstructionContract samples traces exterior K time u)
    (dt : ℝ) (nonnegDt : 0 ≤ dt) (cfl : ReconstructedCFL partition traces exterior rate time dt) :
    ∀ cell, reconstructedStep model cells rule traces exterior flux time dt u cell ∈ K := by
  intro cell
  let updated (j : Fin (samples.count cell)) :=
    samples.value cell j - (dt / (samples.weight cell j * m.measure cell)) •
      partition.residual cell traces exterior flux time j
  have membership (j : Fin (samples.count cell)) : updated j ∈ K := by
    rcases (reconstruction.weights_nonneg cell j).lt_or_eq with positive | zero
    · exact subcell_flux_mem partition cell state transfer geometry reconstruction boundary dt
        nonnegDt (mesh.positive cell) j positive (cfl cell j positive)
    · have h := subcell_residual_zero partition geometry traces exterior flux time cell j zero.symm
      simpa only [updated, h, smul_zero, sub_zero] using reconstruction.samples_mem cell j
  have avg := subcell_average_mem state.convex (samples.weight cell) updated
    (reconstruction.weights_nonneg cell) (reconstruction.weights_sum cell) membership
  have exactUpdate :
      (∑ j, samples.weight cell j • updated j) =
        reconstructedStep model cells rule traces exterior flux time dt u cell := by
    change (∑ j, samples.weight cell j • (samples.value cell j -
      (dt / (samples.weight cell j * m.measure cell)) •
        partition.residual cell traces exterior flux time j)) = _
    rw [subcell_update_average (samples.weight cell) (samples.value cell)
        (partition.residual cell traces exterior flux time) dt (m.measure cell)
        (mesh.positive cell) (fun j => subcell_residual_zero partition geometry traces exterior flux time cell j),
      reconstruction.mean, subcell_residual_sum]
    simp only [reconstructedStep, advanceFV, fvOperator, state.ops.scale, state.ops.sub]
    rw [scatter_eq_signedSum cells model state.ops.zero state.ops.add state.ops.sub]
  rwa [exactUpdate] at avg

end CFDLean.Exec.FV.Contracts.Blocks

end

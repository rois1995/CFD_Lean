import CFDLean.Exec.FV.Contracts.Blocks.HO.Chains
import CFDLean.Exec.FV.Contracts.Blocks.HO.ExecutedTransfers
import CFDLean.Exec.FV.Contracts.Blocks.Instances.PeriodicLine

open scoped BigOperators
noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Periodic1D

variable {n : ℕ} (width : Fin n → ℝ)

private theorem side_mem (cell : Fin n) (incoming : Bool) :
    periodicSide width 1 (if incoming then prevIdx cell else cell) incoming ∈ contrib (mesh width 1) cell := by
  classical
  have index (f : Fin n) : (periodicSide width 1 f incoming).face = f :=
    (cellIndex width 1).cell_at_slot f
  simp only [contrib, Finset.mem_filter, Finset.mem_univ, true_and]
  have idx := index (if incoming then prevIdx cell else cell)
  cases incoming
  · change some ((periodicSide width 1 cell false).face) = some cell
    exact congrArg some idx
  · change some (nextIdx (periodicSide width 1 (prevIdx cell) true).face) = some cell
    rw [index, nextIdx_prevIdx]

private def lineOccurrence (cell : Fin n) (side : Bool) :
    ExternalOccurrence (pointQuadrature (mesh width 1)) cell :=
  ⟨⟨periodicSide width 1 (if side then prevIdx cell else cell) side, side_mem width cell side⟩, 0⟩

private theorem lineOccurrence_all (cell : Fin n)
    (e : ExternalOccurrence (pointQuadrature (mesh width 1)) cell) :
    lineOccurrence width cell e.1.val.2 = e := by
  classical
  obtain ⟨⟨⟨ord, side⟩, h⟩, q⟩ := e
  have incidence : Contribution.cell (m := mesh width 1) (ord, side) = some cell := by
    simpa only [contrib, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have right : (mesh width 1).orderedFaces[ord] = if side then prevIdx cell else cell := by
    cases side
    · change some (mesh width 1).orderedFaces[ord] = some cell at incidence
      exact Option.some.inj incidence
    · change some (nextIdx (mesh width 1).orderedFaces[ord]) = some cell at incidence
      simp only [ite_true]
      rw [← Option.some.inj incidence, prevIdx_nextIdx]
  have ordEq := congrArg (cellIndex width 1).slot right
  change _ = (cellIndex width 1).slot _ at ordEq
  have round := (cellIndex width 1).slot_of_cell ord
  change (cellIndex width 1).slot (mesh width 1).orderedFaces[ord] = ord at round
  rw [round] at ordEq
  have hEdge :
      (⟨periodicSide width 1 (if side then prevIdx cell else cell) side, side_mem width cell side⟩ :
        contrib (mesh width 1) cell) = ⟨(ord, side), h⟩ := by
    apply Subtype.ext
    exact Prod.ext ordEq.symm rfl
  apply Sigma.ext hEdge
  have q0 : q = 0 := Subsingleton.elim _ _
  subst q
  exact heq_of_eq rfl

/-- The bijection uses the two occurrence slots, even on a periodic one-cell mesh. -/
abbrev periodicBoundaryLines : BoundaryLines (pointQuadrature (mesh width 1)) where
  count := 1
  identify cell :=
    { toFun := fun e => (0, e.1.val.2)
      invFun := fun p => lineOccurrence width cell p.2
      left_inv := lineOccurrence_all width cell
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }
  area := fun _ _ => 1
  multiplier := fun _ _ => 1
  side_eq := fun _ _ => rfl
  area_eq := fun _ _ => rfl
  multiplier_eq := fun _ _ => rfl
  multiplier_nonneg := fun _ _ => zero_le_one

variable {S : Type} [AddCommGroup S] [Module ℝ S]

def periodicChainStage (nodes : ChainNodes) (traces : (Fin n × Bool) → S)
    (point : Fin n → Fin nodes.count → S) :
    ReconstructionStage (pointQuadrature (mesh width 1)) (S := S) where
  samples := chainSamples (periodicBoundaryLines width) nodes (fun c _ => point c) (fun _ _ => 1)
  traces := fun _ _ => traces
  partition := chainPartition (periodicBoundaryLines width) nodes (fun c _ => point c) (fun _ _ => 1)

omit [AddCommGroup S] [Module ℝ S] in
theorem periodicChain_partition (nodes : ChainNodes) (traces : (Fin n × Bool) → S)
    (point : Fin n → Fin nodes.count → S) :
    SubcellPartitionContract (periodicChainStage width nodes traces point).partition :=
  chain_partitionContract (periodicBoundaryLines width) nodes _ _ (fun _ _ => zero_lt_one)

abbrev periodicChainExterior : ExteriorTrace (ℝ × Nat) (mesh width 1) S :=
  fun _ _ tag _ => nomatch tag

theorem periodicChain_reconstruction (nodes : ChainNodes) (traces : (Fin n × Bool) → S)
    (point : Fin n → Fin nodes.count → S) (K : Set S) (time : ℝ) (u : Fin n → S)
    (mean : ∀ c, (∑ j, nodes.localWeight j • point c j) = u c)
    (members : ∀ c j, point c j ∈ K)
    (ends : ∀ c side, point c (nodes.boundary side) = traces (c, !side)) :
    ReconstructionContract (periodicChainStage width nodes traces point).samples
      (periodicChainStage width nodes traces point).traces (periodicChainExterior width) K time u := by
  refine chain_reconstructionContract (periodicBoundaryLines width) nodes _ _ _ _ K time u
    (fun _ _ => zero_lt_one) (fun _ => Nat.zero_lt_succ _) (fun _ _ => zero_le_one)
    (by intro c; simp) (by intro c; simpa using mean c) (fun c _ j => members c j) ?_
  intro c e
  obtain ⟨⟨⟨i, side⟩, hit⟩, _⟩ := e
  have selected : Contribution.cell (m := mesh width 1) (i, side) = some c := by
    simpa only [contrib, Finset.mem_filter, Finset.mem_univ, true_and] using hit
  cases side
  · change some (mesh width 1).orderedFaces[i] = some c at selected
    change point c (nodes.boundary false) = traces ((mesh width 1).orderedFaces[i], true)
    rw [Option.some.inj selected]
    exact ends c false
  · change some (nextIdx (mesh width 1).orderedFaces[i]) = some c at selected
    change point c (nodes.boundary true) = traces (nextIdx (mesh width 1).orderedFaces[i], false)
    rw [Option.some.inj selected]
    exact ends c true

end CFDLean.Exec.FV.Contracts.Blocks

end

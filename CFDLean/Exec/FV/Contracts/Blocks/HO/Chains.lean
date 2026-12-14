import CFDLean.Exec.FV.Contracts.Blocks.HO.Tableau
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

/-- A MUSCL segment has two samples. A WENO segment adds the Lobatto midpoint. -/
inductive ChainNodes where
  | endpoints
  | lobatto

abbrev ChainNodes.edges : ChainNodes → ℕ
  | .endpoints => 1
  | .lobatto => 2

abbrev ChainNodes.count (nodes : ChainNodes) : ℕ := nodes.edges + 1

/-- The Boolean identifies the orientation of the exterior occurrence, which is incoming on the left. -/
def ChainNodes.boundary (nodes : ChainNodes) (incoming : Bool) : Fin nodes.count :=
  if incoming then ⟨0, Nat.zero_lt_succ _⟩ else ⟨nodes.edges, Nat.lt_succ_self _⟩

def ChainNodes.localWeight : (nodes : ChainNodes) → Fin nodes.count → ℝ
  | .endpoints, _ => 1/2
  | .lobatto, k => if k.val = 1 then 2/3 else 1/6

def ChainNodes.auxiliaryNode (nodes : ChainNodes) (edge : Fin nodes.edges) (incoming : Bool) :
    Fin nodes.count :=
  if incoming then edge.succ else edge.castSucc

variable {m : Mesh ℝ} {rule : FaceQuadrature m} {S : Type} [AddCommGroup S] [Module ℝ S]

/-- Every line identifies the two actual scatter occurrences and their common full oriented area. -/
structure BoundaryLines (rule : FaceQuadrature m) where
  count : ℕ
  identify : ∀ cell, ExternalOccurrence rule cell ≃ Fin count × Bool
  area : m.Cell → Fin count → m.Area
  multiplier : m.Cell → Fin count → ℝ
  side_eq : ∀ cell e, (identify cell e).2 = e.1.val.2
  area_eq : ∀ cell e, area cell (identify cell e).1 = m.area e.1.val.face
  multiplier_eq : ∀ cell e, multiplier cell (identify cell e).1 = rule.multiplier e.1.val.face e.2
  multiplier_nonneg : ∀ cell l, 0 ≤ multiplier cell l

variable (lines : BoundaryLines rule) (nodes : ChainNodes)
variable (point : m.Cell → Fin lines.count → Fin nodes.count → S)
variable (lineWeight : m.Cell → Fin lines.count → ℝ)

abbrev chainSamples : ReconstructionSamples rule S where
  count := fun _ => lines.count * nodes.count
  value := fun c j =>
    let (line, k) := finProdFinEquiv.symm j
    point c line k
  weight := fun c j =>
    let (line, k) := finProdFinEquiv.symm j
    lineWeight c line * nodes.localWeight k
  boundary := fun c e =>
    let (line, incoming) := lines.identify c e
    finProdFinEquiv (line, nodes.boundary incoming)

abbrev chainPartition : SubcellPartition (chainSamples lines nodes point lineWeight) where
  auxiliaryCount := fun _ => lines.count * nodes.edges
  auxiliary := fun cell e =>
    let (line, edge) := finProdFinEquiv.symm e
    ⟨finProdFinEquiv (line, nodes.auxiliaryNode edge false),
      finProdFinEquiv (line, nodes.auxiliaryNode edge true),
      lines.area cell line, lines.multiplier cell line⟩
  groupCount := fun _ => lines.count
  group := fun cell edge => match edge with
    | .inl e => (lines.identify cell e).1
    | .inr (e, _) => (finProdFinEquiv.symm e).1
  groupMultiplier := lines.multiplier

private theorem chainNodes_weight_pos (k : Fin nodes.count) : 0 < nodes.localWeight k := by
  cases nodes
  · norm_num [ChainNodes.localWeight]
  · change 0 < (if k.val = 1 then 2/3 else 1/6 : ℝ)
    split <;> norm_num

private theorem chainNodes_weight_sum : (∑ k : Fin nodes.count, nodes.localWeight k) = 1 := by
  cases nodes
  · norm_num [ChainNodes.count, ChainNodes.edges, ChainNodes.localWeight, Fin.sum_univ_two]
  · change (∑ k : Fin 3, if k.val = 1 then (2/3 : ℝ) else 1/6) = 1
    rw [Fin.sum_univ_three]
    norm_num

/-- Positive line masses and normalized line means yield the checkpoint on actual traces. -/
theorem chain_reconstructionContract (traces : rule.Traces (S := S))
    (exterior : ExteriorTrace (ℝ × Nat) m S) (K : Set S) (time : ℝ) (u : CellField m S)
    (positive : ∀ c l, 0 < lineWeight c l) (nonempty : ∀ f, 0 < rule.count f)
    (nonneg : ∀ f j, 0 ≤ rule.multiplier f j)
    (total : ∀ c, ∑ l, lineWeight c l = 1)
    (mean : ∀ c, (∑ l, lineWeight c l • ∑ j, nodes.localWeight j • point c l j) = u c)
    (members : ∀ c l j, point c l j ∈ K)
    (selected : ∀ c e, let (l, incoming) := lines.identify c e
      let pair := rule.pair traces exterior time e.1.val.face e.2
      point c l (nodes.boundary incoming) = if incoming then pair.2 else pair.1) :
    ReconstructionContract (chainSamples lines nodes point lineWeight) traces exterior K time u := by
  refine ⟨?_, ?_, ?_, ?_, nonempty, ?_, ?_⟩
  · intro c k
    exact (mul_pos (positive c _) (chainNodes_weight_pos nodes _)).le
  · intro c
    change (∑ k : Fin (lines.count * nodes.count), _) = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ← Finset.mul_sum,
      chainNodes_weight_sum, mul_one, total]
  · intro c
    change (∑ k : Fin (lines.count * nodes.count), _) = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, mul_smul, ← Finset.smul_sum, mean]
  · intro c k
    exact members c _ _
  · exact nonneg
  · intro c e
    simp only [Equiv.symm_apply_apply]
    rw [← lines.side_eq c e]
    simpa only [Prod.eta] using selected c e

private theorem isolate_line {L I X : Type} [Fintype L] [DecidableEq L] [Fintype I] [AddCommMonoid X]
    (group : L) (condition : I → Prop) [DecidablePred condition] (value : L → I → X) :
    (∑ l, ∑ i, if l = group ∧ condition i then value l i else 0) =
      ∑ i, if condition i then value group i else 0 := by
  classical
  calc
    _ = ∑ l, if l = group then (∑ i, if condition i then value l i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hg : l = group <;> simp [hg]
    _ = _ := by simp

omit [AddCommGroup S] [Module ℝ S] in
private theorem chainPartition_sample_aux (c : m.Cell) (line : Fin lines.count) (edge : Fin nodes.edges)
    (side : Bool) :
    (chainPartition lines nodes point lineWeight).sample c (.inr (finProdFinEquiv (line, edge), side)) =
      finProdFinEquiv (line, nodes.auxiliaryNode edge side) := by
  cases side <;> simp [SubcellPartition.sample]

private theorem chainNode_balance {X : Type} [AddCommGroup X] (node : Fin nodes.count) (area : X) :
    (∑ side : Bool, if nodes.boundary side = node then (if side then -area else area) else 0) +
      (∑ e : Fin nodes.edges, ∑ side : Bool,
        if nodes.auxiliaryNode e side = node then (if side then -area else area) else 0) = 0 := by
  cases nodes
  · change Fin 2 at node
    fin_cases node <;> simp only [Fin.sum_univ_one, Fintype.sum_bool] <;> first
      | change -area + 0 + (0 + area) = 0; simp
      | change 0 + area + (-area + 0) = 0; simp
  · change Fin 3 at node
    fin_cases node <;> simp only [Fin.sum_univ_two, Fintype.sum_bool] <;> first
      | change -area + 0 + (0 + area + (0 + 0)) = 0; simp
      | change 0 + 0 + (-area + 0 + (0 + area)) = 0; simp
      | change 0 + area + (0 + 0 + (-area + 0)) = 0; simp

omit [AddCommGroup S] [Module ℝ S] in
/-- Each sample sees one incoming and one outgoing occurrence with the same full area. -/
theorem chain_partitionContract [AddCommGroup m.Area] (positive : ∀ c l, 0 < lineWeight c l) :
    SubcellPartitionContract (chainPartition lines nodes point lineWeight) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c k
    exact lines.multiplier_nonneg c _
  · intro c e
    cases e with
    | inl e => exact (lines.multiplier_eq c e).symm
    | inr e => rfl
  · intro c e impossible
    let j := (chainPartition lines nodes point lineWeight).sample c e
    have pos : 0 < (chainSamples lines nodes point lineWeight).weight c j :=
      mul_pos (positive c _) (chainNodes_weight_pos nodes _)
    exact (pos.ne' impossible).elim
  · classical
    intro c sample _ group
    change Fin lines.count at group
    change Fin (lines.count * nodes.count) at sample
    generalize h : finProdFinEquiv.symm sample = pair
    obtain ⟨l, k⟩ := pair
    have sample_eq : finProdFinEquiv (l, k) = sample := by
      rw [← h, Equiv.apply_symm_apply]
    subst sample
    by_cases same : l = group
    · subst l
      have external :
          (∑ e : ExternalOccurrence rule c,
            if (chainPartition lines nodes point lineWeight).sample c (.inl e) = finProdFinEquiv (group,k) ∧
              (chainPartition lines nodes point lineWeight).group c (.inl e) = group then
                (chainPartition lines nodes point lineWeight).orient c (.inl e)
                  ((chainPartition lines nodes point lineWeight).area c (.inl e)) else 0) =
            ∑ side : Bool, if nodes.boundary side = k then
              (if side then -lines.area c group else lines.area c group) else 0 := by
        rw [← Equiv.sum_comp (lines.identify c).symm, Fintype.sum_prod_type]
        simp only [SubcellPartition.sample, SubcellPartition.area, SubcellPartition.orient,
          SubcellPartition.incoming, chainSamples, chainPartition, Equiv.apply_symm_apply,
          Equiv.apply_eq_iff_eq, Prod.mk.injEq,
          ← lines.side_eq c ((lines.identify c).symm _), ← lines.area_eq c ((lines.identify c).symm _)]
        have fit (l : Fin lines.count) (side : Bool) :
            (l = group ∧ nodes.boundary side = k) ∧ l = group ↔ l = group ∧ nodes.boundary side = k := by
          tauto
        simp_rw [fit]
        exact isolate_line (X := m.Area) group (fun side : Bool => nodes.boundary side = k)
          (fun line side => if side then -lines.area c line else lines.area c line)
      have internal :
          (∑ e : Fin (lines.count * nodes.edges) × Bool,
            if (chainPartition lines nodes point lineWeight).sample c (.inr e) = finProdFinEquiv (group,k) ∧
              (chainPartition lines nodes point lineWeight).group c (.inr e) = group then
                (chainPartition lines nodes point lineWeight).orient c (.inr e)
                  ((chainPartition lines nodes point lineWeight).area c (.inr e)) else 0) =
            ∑ e : Fin nodes.edges, ∑ side : Bool, if nodes.auxiliaryNode e side = k then
              (if side then -lines.area c group else lines.area c group) else 0 := by
        let flatten : Fin lines.count × Fin nodes.edges ≃ Fin (lines.count * nodes.edges) :=
          finProdFinEquiv
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp flatten, Fintype.sum_prod_type]
        dsimp only [flatten]
        simp only [SubcellPartition.area, SubcellPartition.orient, SubcellPartition.incoming, Equiv.symm_apply_apply]
        calc
          _ = ∑ line, ∑ edge : Fin nodes.edges, ∑ side : Bool,
              if line = group ∧ nodes.auxiliaryNode edge side = k then
                (if side then -lines.area c line else lines.area c line) else 0 := by
            apply Finset.sum_congr rfl
            intro line _
            apply Finset.sum_congr rfl
            intro edge _
            apply Finset.sum_congr rfl
            intro side _
            rw [chainPartition_sample_aux lines nodes point lineWeight c line edge side]
            simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
            have guard : (line = group ∧ nodes.auxiliaryNode edge side = k) ∧ line = group ↔
                line = group ∧ nodes.auxiliaryNode edge side = k := by tauto
            simp only [guard]
          _ = _ := by
            have factor := isolate_line (X := m.Area) group
              (fun e : Fin nodes.edges × Bool => nodes.auxiliaryNode e.1 e.2 = k)
              (fun line e => if e.2 then -lines.area c line else lines.area c line)
            simpa only [Fintype.sum_prod_type] using factor
      rw [Fintype.sum_sum_type, external, internal]
      exact chainNode_balance nodes k (lines.area c group)
    · have off (e : (chainPartition lines nodes point lineWeight).Occurrence c)
          (hit : (chainPartition lines nodes point lineWeight).sample c e = finProdFinEquiv (l,k)) :
          (chainPartition lines nodes point lineWeight).group c e ≠ group := by
        cases e with
        | inl e =>
          have eq := congrArg (Prod.fst ∘ finProdFinEquiv.symm) hit
          simp [SubcellPartition.sample] at eq
          simpa [chainPartition, eq] using same
        | inr e =>
          obtain ⟨edge, side⟩ := e
          have eq := congrArg (Prod.fst ∘ finProdFinEquiv.symm) hit
          cases side <;> simp [SubcellPartition.sample] at eq <;>
            simpa [chainPartition, eq] using same
      apply Finset.sum_eq_zero
      intro e _
      exact ite_eq_right (fun h => off _ h.1 h.2)

end CFDLean.Exec.FV.Contracts.Blocks

end

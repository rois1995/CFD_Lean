import CFDLean.Exec.FV.Contracts.Blocks.Interfaces
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! Reconstruction samples and the subcell partition of the actual finite-volume residual. -/

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

/-- Each face owns the indices and transfer multipliers used by its integrated flux rule. -/
structure FaceQuadrature {α : Type} (m : Mesh α) where
  count : m.Face → Nat
  multiplier : (face : m.Face) → Fin (count face) → α

/-- An external sample retains both the ordered scatter occurrence and the quadrature index. -/
abbrev ExternalOccurrence {α : Type} {m : Mesh α} (rule : FaceQuadrature m) (cell : m.Cell) :=
  Σ occurrence : (contrib m cell), Fin (rule.count occurrence.val.face)

namespace FaceQuadrature

variable {α S : Type} {m : Mesh α} (rule : FaceQuadrature m)

/-- The selected conserved traces for a quadrature point on a face. -/
abbrev Traces :=
  (face : m.Face) → Fin (rule.count face) → m.Incidence → S

/-- Select the actual pair by using the kernel's incidence and exterior lookup. -/
def pair (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (α × Nat) m S)
    (time : α) (face : m.Face) (point : Fin (rule.count face)) : S × S :=
  facePair exterior (time, point.val) (traces face point) face

end FaceQuadrature

/-- The selected conserved samples and their weights on one actual stage input. -/
structure ReconstructionSamples {α : Type} {m : Mesh α} (rule : FaceQuadrature m) (S : Type) where
  count : m.Cell → Nat
  value : (cell : m.Cell) → Fin (count cell) → S
  weight : (cell : m.Cell) → Fin (count cell) → α
  boundary : (cell : m.Cell) → ExternalOccurrence rule cell → Fin (count cell)

variable {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}

/-- The samples reproduce the mean and bind the local side of every external occurrence. -/
structure ReconstructionContract {rule : FaceQuadrature m} (samples : ReconstructionSamples rule S)
    (traces : rule.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (K : Set S) (time : ℝ) (u : CellField m S) : Prop where
  weights_nonneg : ∀ cell j, 0 ≤ samples.weight cell j
  weights_sum : ∀ cell, ∑ j, samples.weight cell j = 1
  mean : ∀ cell, ∑ j, samples.weight cell j • samples.value cell j = u cell
  samples_mem : ∀ cell j, samples.value cell j ∈ K
  count_pos : ∀ face, 0 < rule.count face
  multipliers_nonneg : ∀ face q, 0 ≤ rule.multiplier face q
  selected : ∀ cell (occurrence : ExternalOccurrence rule cell),
    let k := occurrence.1.val
    let pair := rule.pair traces exterior time k.face occurrence.2
    samples.value cell (samples.boundary cell occurrence) = if k.2 then pair.2 else pair.1

/-- The selected samples bound any convex functional of their conservative mean. -/
theorem ReconstructionContract.convex_le_sampleMean
    {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ} {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} {traces : rule.Traces (S := S)}
    {exterior : ExteriorTrace (ℝ × Nat) m S} {K : Set S} {time : ℝ} {u : CellField m S}
    (h : ReconstructionContract samples traces exterior K time u)
    {f : S → ℝ} (convex : ConvexOn ℝ K f) (cell : m.Cell) :
    f (u cell) ≤ ∑ j, samples.weight cell j * f (samples.value cell j) := by
  rw [← h.mean cell]
  exact convex.map_sum_le (fun j _ => h.weights_nonneg cell j) (h.weights_sum cell)
    (fun j _ => h.samples_mem cell j)

/-- Radial scaling at one common factor preserves a normalized conservative mean. -/
theorem radial_sample_mean {I S : Type} [Fintype I] [AddCommGroup S] [Module ℝ S]
    (weight : I → ℝ) (value : I → S) (mean : S) (factor : ℝ)
    (total : (∑ i, weight i) = 1) (conservative : (∑ i, weight i • value i) = mean) :
    (∑ i, weight i • (mean + factor • (value i - mean))) = mean := by
  calc
    _ = ∑ i, (weight i • mean + factor • (weight i • value i - weight i • mean)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_add, smul_comm (weight i) factor, smul_sub]
    _ = mean := by
      simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_smul, total, one_smul, conservative, sub_self, smul_zero, add_zero]

/-- One oriented internal transfer, shared by its owner and neighbor samples. -/
structure AuxiliaryTransfer {α : Type} (Area : Type) (count : Nat) where
  owner : Fin count
  neighbor : Fin count
  area : Area
  multiplier : α

/-- Every internal transfer has an owner and a neighbor occurrence, including coincident endpoints. -/
abbrev SubcellOccurrence {α : Type} {m : Mesh α} (rule : FaceQuadrature m)
    (cell : m.Cell) (auxiliaryCount : Nat) :=
  ExternalOccurrence rule cell ⊕ (Fin auxiliaryCount × Bool)

/-- Choose the auxiliary transfers and the geometry groups at every cell. -/
structure SubcellPartition {α S : Type} {m : Mesh α} {rule : FaceQuadrature m}
    (samples : ReconstructionSamples rule S) where
  auxiliaryCount : m.Cell → Nat
  auxiliary : (cell : m.Cell) → Fin (auxiliaryCount cell) →
    AuxiliaryTransfer (α := α) m.Area (samples.count cell)
  groupCount : m.Cell → Nat
  group : (cell : m.Cell) → SubcellOccurrence rule cell (auxiliaryCount cell) → Fin (groupCount cell)
  groupMultiplier : (cell : m.Cell) → Fin (groupCount cell) → α

namespace SubcellPartition

variable {α X : Type} {mesh : Mesh α} {rule : FaceQuadrature mesh}
variable {samples : ReconstructionSamples rule X} (partition : SubcellPartition samples)
variable (cell : mesh.Cell)

abbrev Occurrence := SubcellOccurrence rule cell (partition.auxiliaryCount cell)

def sample : partition.Occurrence cell → Fin (samples.count cell)
  | .inl edge => samples.boundary cell edge
  | .inr (edge, incoming) =>
    let transfer := partition.auxiliary cell edge
    if incoming then transfer.neighbor else transfer.owner

def area : partition.Occurrence cell → mesh.Area
  | .inl edge => mesh.area edge.1.val.face
  | .inr (edge, _) => (partition.auxiliary cell edge).area

def incoming : partition.Occurrence cell → Bool
  | .inl edge => edge.1.val.2
  | .inr (_, incoming) => incoming

def multiplier : partition.Occurrence cell → α
  | .inl edge => rule.multiplier edge.1.val.face edge.2
  | .inr (edge, _) => (partition.auxiliary cell edge).multiplier

def orient {Y : Type} [Neg Y] (edge : partition.Occurrence cell) (value : Y) : Y :=
  if partition.incoming cell edge then -value else value

end SubcellPartition

noncomputable section

/-- The external sum is exactly the scatter-occurrence sum followed by the face quadrature sum. -/
theorem sum_externalOccurrences {rule : FaceQuadrature m} {Y : Type} [AddCommMonoid Y]
    (cell : m.Cell) (value : ∀ k : Contribution m, Fin (rule.count k.face) → Y) :
    (∑ e : ExternalOccurrence rule cell, value e.1.val e.2) =
      ∑ k ∈ contrib m cell, ∑ j, value k j := by
  classical
  rw [Fintype.sum_sigma]
  change ∑ k ∈ (contrib m cell).attach, ∑ j, value k.val j = _
  exact Finset.sum_attach (contrib m cell)
    (fun k : Contribution m => ∑ j : Fin (rule.count k.face), value k j)

/-- A geometric partition has balanced signed full areas within each equal-multiplier group. -/
structure SubcellPartitionContract [AddCommGroup m.Area] {rule : FaceQuadrature m}
    {samples : ReconstructionSamples rule S} (partition : SubcellPartition samples) : Prop where
  auxiliary_nonneg : ∀ cell k, 0 ≤ (partition.auxiliary cell k).multiplier
  same_multiplier : ∀ cell edge,
    partition.multiplier cell edge = partition.groupMultiplier cell (partition.group cell edge)
  zero_weight : ∀ cell edge, samples.weight cell (partition.sample cell edge) = 0 →
    partition.multiplier cell edge = 0
  closed : ∀ cell j, 0 < samples.weight cell j → ∀ g,
    (∑ e : partition.Occurrence cell,
      if partition.sample cell e = j ∧ partition.group cell e = g
      then partition.orient cell e (partition.area cell e) else 0) = 0

end

end CFDLean.Exec.FV.Contracts.Blocks

import CFDLean.Exec.FV.Contracts.Blocks.HO.Tableau
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Fluxes
import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO

/-! Exact controls applying the same occurrence sum and WENO reconstruction as the contracts. -/
noncomputable section

namespace CFDLean.ReviewCases.BlockHOInstances

open Exec Exec.FV Exec.FV.Contracts.Blocks
open scoped BigOperators

private abbrev repeatedMesh (α : Type) [Neg α] [OfNat α 1] : Mesh α where
  Cell := Unit
  Face := Bool
  Edge := Empty
  Node := Empty
  Incidence := Bool
  Point := Unit
  Area := α
  BoundaryTag := Unit
  cells := #[()]
  orderedFaces := #[false, true, false, true, false, true]
  nodePosition := fun x => nomatch x
  cellNodes := fun _ => #[]
  faceEdges := fun _ => #[]
  measure := fun _ => 1
  area := fun f => if f then 1 else -1
  incidentCell := fun _ => ()
  incidences := fun _ => #[false, true]
  owner := id
  neighbor := fun _ => .inr ()

private abbrev repeated : Mesh ℝ := repeatedMesh ℝ

private abbrev one : FaceQuadrature repeated where
  count := fun _ => 1
  multiplier := fun _ _ => 1

private abbrev values : ReconstructionSamples one ℝ where
  count := fun _ => 2
  value := fun _ j => if j.val = 0 then 0 else 1
  weight := fun _ _ => 1/2
  boundary := fun _ e => if e.1.val.face then 1 else 0

private abbrev partition : SubcellPartition values where
  auxiliaryCount := fun _ => 3
  auxiliary := fun _ _ => ⟨0, 1, 1, 1⟩
  groupCount := fun _ => 1
  group := fun _ _ => 0
  groupMultiplier := fun _ _ => 1

private def traces : one.Traces (S := ℝ) :=
  fun _ _ inc => if inc then 1 else 0

private def exterior : ExteriorTrace (ℝ × Nat) repeated ℝ := fun _ _ _ _ => 0

set_option maxHeartbeats 1200000 in
private theorem rates (j : Fin 2) :
    partition.rateSum () traces exterior (fun a _ _ => |a|) 0 j = 6 := by
  classical
  unfold SubcellPartition.rateSum
  rw [Fintype.sum_sum_type]
  have external :
      (∑ e : ExternalOccurrence one (), if partition.sample () (.inl e) = j then
        partition.multiplier () (.inl e) * |partition.area () (.inl e)| else 0) = 3 := by
    change (∑ e : ExternalOccurrence one (),
      if (if e.1.val.face then (1 : Fin 2) else 0) = j
      then one.multiplier e.1.val.face e.2 * |repeated.area e.1.val.face| else 0) = 3
    rw [sum_externalOccurrences (rule := one) () (fun edge q =>
      if (if edge.face then (1 : Fin 2) else 0) = j
      then one.multiplier edge.face q * |repeated.area edge.face| else 0)]
    simp only [one, Fin.sum_univ_one, one_mul, contrib, Finset.sum_filter,
      Fintype.sum_prod_type, Fintype.sum_bool]
    have owner (i : Fin 6) : Contribution.cell (m := repeated) (i, false) = some () := rfl
    have noNeighbor (i : Fin 6) : Contribution.cell (m := repeated) (i, true) = none := rfl
    simp only [owner, noNeighbor, reduceCtorEq, ite_false, ite_true, zero_add]
    have face (i : Fin 6) : Contribution.face (m := repeated) (i, false) = (i.val % 2 == 1) := by fin_cases i <;> decide
    simp only [face]
    change (∑ i : Fin 6, if (if i.val % 2 == 1 then (1 : Fin 2) else 0) = j then
      |(if i.val % 2 == 1 then (1 : ℝ) else -1)| else 0) = 3
    fin_cases j <;> rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] <;> norm_num

  change _ + (∑ e : Fin 3 × Bool, if (if e.2 then (1 : Fin 2) else 0) = j then (1 : ℝ) * |1| else 0) = 6
  rw [external, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  fin_cases j <;> norm_num [Fin.sum_univ_three]

example : ¬ ReconstructedCFL partition traces exterior (fun a _ _ => |a|) 0 (1/4) := by
  intro impossible
  have bound := impossible () (0 : Fin 2) (by norm_num [values])
  rw [rates] at bound
  norm_num [values, repeated] at bound

example : ReconstructedCFL partition traces exterior (fun a _ _ => |a|) 0 (1/12) := by
  intro cell j _
  cases cell
  rw [rates]
  norm_num [values, repeated]

private local instance : Scalar Rat where
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def repeatedUpdate (dt : Rat) : Rat :=
  let mesh := repeatedMesh Rat
  let cells : CellIndex mesh :=
    { slot := fun _ => 0
      cell_at_slot := by intro c; cases c; rfl
      slot_of_cell := by intro i; change (0 : Fin 1) = i; exact Subsingleton.elim _ _ }
  let model := Instances.advection (1 : Rat)
  let pairValues (side : mesh.Incidence) : Rat := if side then 1 else 0
  let ordered := transfers (m := mesh) (upwind id) (fun (_ : Unit) _ _ _ => 0) () pairValues
  let op := fvOperator (m := mesh) model 1 (fun _ _ => scatter model cells ordered)
  advanceFV model op 0 dt (fun _ => 1/2) ()

#guard repeatedUpdate (1/4) == -1/4
#guard repeatedUpdate (1/12) == 1/4

private def stepMean (c : Fin 8) : Rat := if c.val < 4 then 0 else 1

private def stepRaw (c : Fin 8) : Rat × Rat × Rat :=
  let trace side := Periodic1D.wenoJS5 (width := fun _ => 1) (unitArea := 1) (1/100 : Rat) stepMean c (c, side)
  (trace false, HighOrderSamples.lobattoMiddle (stepMean c) (trace false) (trace true), trace true)

private def stepScaled (c : Fin 8) : Rat × (Rat × Rat × Rat) :=
  let (l, m, r) := stepRaw c
  let center := stepMean c
  let θ := HighOrderSamples.scaleFactor 0 1 center (min l (min m r)) (max l (max m r))
  let scale := HighOrderSamples.scaleSample center θ
  (θ, scale l, scale m, scale r)

private def stepTransfer (c : Fin 8) : Rat :=
  Scalar.rusanov (stepScaled c).2.2.2 (stepScaled (nextIdx c)).2.1

private def guardedWenoCell (c : Fin 8) : Bool :=
  let (l, m, r) := (stepScaled c).2
  let rate (l r : Rat) := max (Scalar.abs l) (Scalar.abs r)
  let lExt := rate (stepScaled (prevIdx c)).2.2.2 l
  let rExt := rate r (stepScaled (nextIdx c)).2.1
  let lAux := rate l m
  let rAux := rate m r
  let dt : Rat := 1/16
  decide (0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
    dt * (lExt + lAux) ≤ 1/6 ∧ dt * (lAux + rAux) ≤ 2/3 ∧ dt * (rAux + rExt) ≤ 1/6)

#guard (List.finRange 8).all guardedWenoCell
#guard stepRaw 2 == (1/487230, 211129/443141531760, -9/2273780)
#guard stepScaled 2 == (0, 0, 0, 0)
#guard stepTransfer 1 == 0 && stepTransfer 2 == 0
#guard stepMean 2 - (1/16) * (stepTransfer 2 - stepTransfer 1) == 0

end CFDLean.ReviewCases.BlockHOInstances

end

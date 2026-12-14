import CFDLean.Exec.FV.Contracts.Blocks.Interfaces
import CFDLean.Exec.FV.CellRates
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! First-order invariant domains from the residual actually assembled by the kernel. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

section Scatter

variable {α S : Type} {m : Mesh α} [AddCommMonoid S]
variable (indices : CellIndex m) (onNeighbor : S → S)

private theorem slot_val_eq {a b : m.Cell} :
    (indices.slot a).val = (indices.slot b).val ↔ a = b := by
  constructor
  · intro equality
    have same := congrArg (fun j : Fin m.cells.size => m.cells[j]) (Fin.ext equality)
    simpa only [indices.cell_at_slot] using same
  · rintro rfl
    rfl

private noncomputable def faceAt (onNeighbor : S → S) (c : m.Cell) (f : m.Face) (value : S) : S :=
  open Classical in
  (if m.incidentCell (m.owner f) = c then value else 0) +
    (if (m.neighbor f).getLeft?.map m.incidentCell = some c then onNeighbor value else 0)

private theorem addFaceAt
    (acc : Vector S m.cells.size) (c : m.Cell) (f : m.Face) (value : S) :
    (Internal.updateIncidentCells (· + ·) (fun old x => old + onNeighbor x) indices acc f value)[indices.slot c] =
      acc[indices.slot c] + faceAt onNeighbor c f value := by
  classical
  unfold Internal.updateIncidentCells faceAt
  cases h : m.neighbor f with
  | inl i =>
    by_cases howner : m.incidentCell (m.owner f) = c <;>
      by_cases hneighbor : m.incidentCell i = c <;>
      simp [Vector.getElem_set, slot_val_eq indices, howner, hneighbor, add_assoc]
  | inr tag =>
    by_cases howner : m.incidentCell (m.owner f) = c <;>
      simp [slot_val_eq indices, howner]

private theorem foldAddFaceAt
    (faces : List m.Face) (acc : Vector S m.cells.size) (c : m.Cell) (flux : m.Face → S) :
    (faces.foldl (fun v f => Internal.updateIncidentCells (· + ·)
      (fun old x => old + onNeighbor x) indices v f (flux f)) acc)[indices.slot c] =
      acc[indices.slot c] + (faces.map fun f => faceAt onNeighbor c f (flux f)).sum := by
  induction faces generalizing acc with
  | nil => simp
  | cons f rest ih =>
    rw [List.foldl_cons, ih, addFaceAt indices onNeighbor]
    simp [add_assoc]

/-- The kernel incidence fold counts both sides of a self-face and every repeated occurrence. -/
theorem orderedIncidenceFold_eq_sum (value : m.Face → S) (c : m.Cell) :
    (m.orderedFaces.foldl (fun acc f => Internal.updateIncidentCells (· + ·)
      (fun old x => old + onNeighbor x) indices acc f (value f))
      (Vector.replicate _ 0))[indices.slot c] =
      ∑ k ∈ contrib m c, if k.2 then onNeighbor (value k.face) else value k.face := by
  classical
  rw [← Array.foldl_toList, foldAddFaceAt indices onNeighbor]
  change (Vector.replicate m.cells.size (0 : S))[(indices.slot c).val] + _ = _
  simp only [Vector.getElem_replicate, zero_add]
  have listed : m.orderedFaces.toList =
      (List.finRange m.orderedFaces.size).map (fun j => m.orderedFaces[j]) := by
    rw [← List.ofFn_eq_map, ← Array.toList_ofFn]
    exact (congrArg Array.toList (Array.ofFn_getElem (xs := m.orderedFaces))).symm
  rw [listed, List.map_map]
  simp only [Function.comp_def, contrib, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Fin.sum_univ_def]
  apply congrArg List.sum
  apply congrArg (fun f => (List.finRange m.orderedFaces.size).map f)
  funext j
  simp only [faceAt, Contribution.cell, Contribution.face,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  exact add_comm _ _

end Scatter

section Reduction

variable {α S : Type} {m : Mesh α} (indices : CellIndex m)

/-- Sum the signed transfers on the contributions used for closure and the CFL. -/
theorem scatter_eq_signedSum [AddCommGroup S] (model : Model α m.Area S)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (flux : m.Face → S) (c : m.Cell) :
    scatter model indices flux c = ∑ k ∈ contrib m c, k.orient (flux k.face) := by
  simpa only [scatter, scatterSlots, Internal.addFace, hZero, hAdd, hSub, sub_eq_add_neg,
    Contribution.orient] using orderedIncidenceFold_eq_sum indices Neg.neg flux c

/-- The computable CFL reduction counts the same occurrences as the exact sum. -/
theorem cellRateSums_eq_contrib [AddCommMonoid α] (rate : m.Face → α) (c : m.Cell) :
    (cellRateSums indices rate)[indices.slot c] = ∑ k ∈ contrib m c, rate k.face := by
  simpa only [cellRateSums_eq_fold, id, ite_self] using orderedIncidenceFold_eq_sum indices id rate c

end Reduction

variable {S : Type} [AddCommGroup S] [Module ℝ S]

section Traces

variable {α X : Type} {m : Mesh α}
variable (model : Model α m.Area X) (components : Components α X)
variable (stencil : m.Cell → Array m.Cell)

/-- The coordinate round trip is required only on the selected view and its present mean. -/
def SelectedRoundTripAt (u : CellField m X) (c : m.Cell) : Prop :=
  let view := match model.variableMap with
    | none => components
    | some atCell => atCell ((stencil c).map u) (u c)
  view.pack (view.unpack (u c)) = u c

theorem lift_firstOrder_at (cells : CellIndex m) (incidences : IncidenceIndex m)
    (u : CellField m X) (i : m.Incidence)
    (roundTrip : SelectedRoundTripAt model components stencil u (m.incidentCell i)) :
    lift model components firstOrder stencil cells incidences u i = u (m.incidentCell i) := by
  rw [lift_apply]
  unfold Internal.cellTraces Internal.cellTracesWithComponents SelectedRoundTripAt at *
  revert roundTrip
  cases model.variableMap <;> intro roundTrip <;> dsimp only [firstOrder] <;> split <;>
    simp [Vector.get, roundTrip]

end Traces

section FirstOrder

variable {m : Mesh ℝ} (model : Model ℝ m.Area S) (components : Components ℝ S)
variable (stencil : m.Cell → Array m.Cell) (cells : CellIndex m) (incidences : IncidenceIndex m)
variable (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace ℝ m S)

def firstOrderPair (time : ℝ) (u : CellField m S) (f : m.Face) : S × S :=
  facePair exterior time (lift model components firstOrder stencil cells incidences u) f

def firstOrderStep (time dt : ℝ) (u : CellField m S) : CellField m S :=
  advanceFV model
    (fvOperator model 1 (fvResidual model cells
      (lift model components firstOrder stencil cells incidences) flux exterior)) time dt u

omit [AddCommGroup S] [Module ℝ S] in
private theorem contribution_trace_eq_mean (time : ℝ) (u : CellField m S) (c : m.Cell)
    (roundTrip : SelectedRoundTripAt model components stencil u c)
    (k : Contribution m) (hk : k ∈ contrib m c) :
    (if k.2 then (firstOrderPair model components stencil cells incidences exterior time u k.face).2
      else (firstOrderPair model components stencil cells incidences exterior time u k.face).1) = u c := by
  classical
  have hit : k.cell = some c := (Finset.mem_filter.mp hk).2
  rcases k with ⟨index, incoming⟩
  cases incoming
  case false =>
    have same : m.incidentCell (m.owner (Contribution.face (m := m) (index, false))) = c := by
      simpa [Contribution.cell] using hit
    simp only [firstOrderPair, facePair, Bool.false_eq_true, ↓reduceIte]
    rw [lift_firstOrder_at _ _ _ _ _ _ _ (by rwa [same]), same]
  case true =>
    cases h : m.neighbor (Contribution.face (m := m) (index, true)) with
    | inl i =>
      have same : m.incidentCell i = c := by
        simpa [Contribution.cell, h] using hit
      simp only [firstOrderPair, facePair, h, ↓reduceIte]
      rw [lift_firstOrder_at _ _ _ _ _ _ _ (by rwa [same]), same]
    | inr tag =>
      simp [Contribution.cell, h] at hit

/-- The pointwise, signed form of one side of the flux contract at the actual face pair. -/
def Witness (time : ℝ) (u : CellField m S) (central : ℝ)
    (k : Contribution m) (μ : ℝ) (w : S) : Prop :=
  let a := m.area k.face
  let (L, R) := firstOrderPair model components stencil cells incidences exterior time u k.face
  let X := if k.2 then R else L
  k.orient (flux a L R) = central • k.orient (model.flux a X) + μ • (X - w)

/-- Under the local CFL, the first-order kernel takes a convex combination of the
concluded cell mean and one witness per scatter occurrence incident to it. -/
theorem firstOrder_decomposition (ops : StateOps model) (time dt : ℝ)
    (u : CellField m S) (c : m.Cell) (central : ℝ)
    (μ : Contribution m → ℝ) (w : Contribution m → S)
    (positive : 0 < m.measure c) (nonnegDt : 0 ≤ dt)
    (cancel : ∑ k ∈ contrib m c, k.orient (model.flux (m.area k.face) (u c)) = 0)
    (roundTrip : SelectedRoundTripAt model components stencil u c)
    (witness : ∀ k ∈ contrib m c, 0 ≤ μ k ∧
      Witness model components stencil cells incidences flux exterior time u central k (μ k) (w k))
    (cfl : dt * (∑ k ∈ contrib m c, μ k) ≤ m.measure c) :
    let ratio := dt / m.measure c
    let total := ∑ k ∈ contrib m c, μ k
    let stay := 1 - ratio * total
    firstOrderStep model components stencil cells incidences flux exterior time dt u c =
        stay • u c + ∑ k ∈ contrib m c, (ratio * μ k) • w k ∧
      0 ≤ stay ∧ (∀ k ∈ contrib m c, 0 ≤ ratio * μ k) ∧
      stay + (∑ k ∈ contrib m c, ratio * μ k) = 1 := by
  dsimp only
  let ratio := dt / m.measure c
  let total := ∑ k ∈ contrib m c, μ k
  have hratio : 0 ≤ ratio := div_nonneg nonnegDt positive.le
  have bound : ratio * total ≤ 1 := by
    dsimp only [ratio, total]
    rwa [div_mul_eq_mul_div, div_le_one positive]
  have factor : (∑ k ∈ contrib m c, ratio * μ k) = ratio * total := by rw [Finset.mul_sum]
  have residual : fvResidual model cells
      (lift model components firstOrder stencil cells incidences) flux exterior time u c =
      ∑ k ∈ contrib m c, μ k • (u c - w k) := by
    unfold fvResidual Internal.assemble
    rw [scatter_eq_signedSum cells model ops.zero ops.add ops.sub]
    calc
      _ = ∑ k ∈ contrib m c, (central • k.orient (model.flux (m.area k.face) (u c)) +
          μ k • (u c - w k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h := (witness k hk).2
        dsimp only [Witness] at h
        rw [contribution_trace_eq_mean model components stencil cells incidences exterior time u c roundTrip k hk] at h
        exact h
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.smul_sum, cancel, smul_zero, zero_add]
  refine ⟨?_, sub_nonneg.mpr bound, fun k hk => mul_nonneg hratio (witness k hk).1, ?_⟩
  · unfold firstOrderStep advanceFV fvOperator
    simp only [ops.sub, ops.scale, residual]
    change u c - ratio • (∑ k ∈ contrib m c, μ k • (u c - w k)) = _
    simp only [Finset.smul_sum, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    module
  · change 1 - ratio * total + (∑ k ∈ contrib m c, ratio * μ k) = 1
    rw [factor]
    ring

theorem firstOrder_cell_mem {K : Set S} (ops : StateOps model) (convex : Convex ℝ K)
    (time dt : ℝ) (u : CellField m S) (c : m.Cell) (central : ℝ)
    (μ : Contribution m → ℝ) (w : Contribution m → S)
    (positive : 0 < m.measure c) (nonnegDt : 0 ≤ dt) (old : u c ∈ K)
    (cancel : ∑ k ∈ contrib m c, k.orient (model.flux (m.area k.face) (u c)) = 0)
    (roundTrip : SelectedRoundTripAt model components stencil u c)
    (witness : ∀ k ∈ contrib m c, 0 ≤ μ k ∧ w k ∈ K ∧
      Witness model components stencil cells incidences flux exterior time u central k (μ k) (w k))
    (cfl : dt * (∑ k ∈ contrib m c, μ k) ≤ m.measure c) :
    firstOrderStep model components stencil cells incidences flux exterior time dt u c ∈ K := by
  obtain ⟨step, stay_nonneg, weights_nonneg, total⟩ :=
    firstOrder_decomposition model components stencil cells incidences flux exterior ops time dt u c
      central μ w positive nonnegDt cancel roundTrip
      (fun k hk => ⟨(witness k hk).1, (witness k hk).2.2⟩) cfl
  let ratio := dt / m.measure c
  let weight : Option (Contribution m) → ℝ
    | none => 1 - ratio * ∑ k ∈ contrib m c, μ k
    | some k => ratio * μ k
  let points : Option (Contribution m) → S
    | none => u c
    | some k => w k
  have nonneg : ∀ i ∈ (contrib m c).insertNone, 0 ≤ weight i := by
    rw [Finset.forall_mem_insertNone]
    exact ⟨stay_nonneg, weights_nonneg⟩
  have unit : ∑ i ∈ (contrib m c).insertNone, weight i = 1 := by
    rw [Finset.sum_insertNone]
    exact total
  have members : ∀ i ∈ (contrib m c).insertNone, points i ∈ K := by
    rw [Finset.forall_mem_insertNone]
    exact ⟨old, fun k hk => (witness k hk).2.1⟩
  rw [step]
  simpa only [Finset.sum_insertNone] using convex.sum_mem nonneg unit members

/-- The CFL uses the same oriented occurrences as the first-order residual. -/
def FirstOrderCFL (rate : m.Area → S → S → ℝ) (time dt : ℝ) (u : CellField m S) : Prop :=
  ∀ c, dt * (∑ k ∈ contrib m c,
    let (L, R) := firstOrderPair model components stencil cells incidences exterior time u k.face
    rate (m.area k.face) L R) ≤ m.measure c

omit [AddCommGroup S] [Module ℝ S] in
private theorem firstOrderPair_mem {K : Set S} (boundary : BoundaryContract exterior K)
    (time : ℝ) (u : CellField m S) (old : ∀ c, u c ∈ K)
    (roundTrip : ∀ c, SelectedRoundTripAt model components stencil u c) (f : m.Face) :
    let (L, R) := firstOrderPair model components stencil cells incidences exterior time u f
    L ∈ K ∧ R ∈ K := by
  have trace_mem (i : m.Incidence) :
      lift model components firstOrder stencil cells incidences u i ∈ K := by
    rw [lift_firstOrder_at _ _ _ _ _ _ _ (roundTrip _)]
    exact old _
  dsimp only [firstOrderPair, facePair]
  refine ⟨trace_mem _, ?_⟩
  cases h : m.neighbor f with
  | inl i => exact trace_mem i
  | inr tag => exact boundary.inK time f tag (trace_mem _)

theorem firstOrder_mem [AddCommGroup m.Area] {K : Set S} {rate : m.Area → S → S → ℝ}
    {central : ℝ} (state : ModelContract model K) (transfer : FluxContract model K flux rate central)
    (geometry : MeshContract m) (boundary : BoundaryContract exterior K)
    (time dt : ℝ) (u : CellField m S) (nonnegDt : 0 ≤ dt) (old : ∀ c, u c ∈ K)
    (roundTrip : ∀ c, SelectedRoundTripAt model components stencil u c)
    (cfl : FirstOrderCFL model components stencil cells incidences exterior rate time dt u) :
    ∀ c, firstOrderStep model components stencil cells incidences flux exterior time dt u c ∈ K := by
  classical
  intro c
  let physical : m.Area →+ S := AddMonoidHom.mk' (fun a => model.flux a (u c))
    (fun a b => state.fluxAdd a b (u c))
  have oriented (k : Contribution m) :
      k.orient (model.flux (m.area k.face) (u c)) = physical (k.orient (m.area k.face)) := by
    change k.orient (physical (m.area k.face)) = _
    cases h : k.2 <;> simp [Contribution.orient, h]
  have cancel : ∑ k ∈ contrib m c, k.orient (model.flux (m.area k.face) (u c)) = 0 := by
    simp only [oriented, ← map_sum physical, geometry.closed, map_zero]
  let rateAt (k : Contribution m) :=
    let (L, R) := firstOrderPair model components stencil cells incidences exterior time u k.face
    rate (m.area k.face) L R
  have faceWitness (k : Contribution m) : ∃ μ w, k ∈ contrib m c →
      μ ∈ Set.Icc 0 (rateAt k) ∧ w ∈ K ∧
        Witness model components stencil cells incidences flux exterior time u central k μ w := by
    by_cases hk : k ∈ contrib m c
    · let pair := firstOrderPair model components stencil cells incidences exterior time u k.face
      obtain ⟨left, right⟩ : pair.1 ∈ K ∧ pair.2 ∈ K :=
        firstOrderPair_mem model components stencil cells incidences exterior boundary time u old roundTrip k.face
      cases side : k.2
      · obtain ⟨μ, hμ, w, hw, identity⟩ := transfer.owner (m.area k.face) left right
        refine ⟨μ, w, fun _ => ⟨hμ, hw, ?_⟩⟩
        simpa [Witness, Contribution.orient, side, pair] using identity
      · obtain ⟨μ, hμ, w, hw, identity⟩ := transfer.neighbor (m.area k.face) left right
        refine ⟨μ, w, fun _ => ⟨hμ, hw, ?_⟩⟩
        simp only [Witness, Contribution.orient, side, ↓reduceIte]
        change -(flux (m.area k.face) pair.1 pair.2) = _
        rw [identity]
        module
    · exact ⟨0, u c, fun hc => (hk hc).elim⟩
  choose μ w witnesses using faceWitness
  apply firstOrder_cell_mem model components stencil cells incidences flux exterior state.ops
    state.convex time dt u c central μ w (geometry.positive c) nonnegDt (old c) cancel (roundTrip c)
  · intro k hk
    have h := witnesses k hk
    exact ⟨h.1.1, h.2⟩
  · have bound : (∑ k ∈ contrib m c, μ k) ≤ ∑ k ∈ contrib m c, rateAt k :=
      Finset.sum_le_sum fun k hk => (witnesses k hk).1.2
    exact (mul_le_mul_of_nonneg_left bound nonnegDt).trans (cfl c)

end FirstOrder

end CFDLean.Exec.FV.Contracts.Blocks

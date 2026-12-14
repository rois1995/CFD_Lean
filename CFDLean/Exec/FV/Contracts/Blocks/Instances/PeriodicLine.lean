import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.FV.PeriodicRefinement
import CFDLean.Exec.NonuniformRefinement

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Periodic1D
open scoped BigOperators

variable {n : ℕ} (width : Fin n → ℝ) (area : ℝ)

/-- Identify an ordered occurrence and its side on the periodic line. -/
def periodicSide (f : Fin n) (incoming : Bool) : Contribution (mesh width area) :=
  ((cellIndex width area).slot f, incoming)

@[simp] private theorem periodicSide_face (f : Fin n) (incoming : Bool) :
    (periodicSide width area f incoming).face = f :=
  (cellIndex width area).cell_at_slot f

private theorem periodic_contrib (c : Fin n) :
    contrib (mesh width area) c =
      {periodicSide width area c false, periodicSide width area (prevIdx c) true} := by
  classical
  ext k
  obtain ⟨index, incoming⟩ := k
  let f := (mesh width area).orderedFaces[index]
  have slot : (cellIndex width area).slot f = index := (cellIndex width area).slot_of_cell index
  have owner_eq (i : Fin n) : index = (cellIndex width area).slot i ↔ f = i := by
    rw [← slot]
    constructor
    · intro h
      simpa only [(cellIndex width area).cell_at_slot] using
        congrArg (fun j => (mesh width area).cells[j]) h
    · intro h
      rw [h]
  have neighbor_eq : nextIdx f = c ↔ f = prevIdx c := by
    constructor
    · intro h
      rw [← h, prevIdx_nextIdx]
    · intro h
      rw [h, nextIdx_prevIdx]
  cases incoming
  · have cell : Contribution.cell (m := mesh width area) (index, false) = some f := rfl
    simp only [contrib, Finset.mem_filter, Finset.mem_univ, true_and, cell, Option.some.injEq,
      Finset.mem_insert, Finset.mem_singleton, periodicSide, Prod.mk.injEq, Bool.false_eq_true,
      and_false, or_false, and_true]
    exact (owner_eq c).symm
  · have cell : Contribution.cell (m := mesh width area) (index, true) = some (nextIdx f) := rfl
    simp only [contrib, Finset.mem_filter, Finset.mem_univ, true_and, cell, Option.some.injEq,
      Finset.mem_insert, Finset.mem_singleton, periodicSide, Prod.mk.injEq, Bool.true_eq_false,
      and_false, false_or, and_true]
    exact neighbor_eq.trans (owner_eq (prevIdx c)).symm

theorem periodic_sum_contrib {X : Type} [AddCommMonoid X] (c : Fin n)
    (z : Contribution (mesh width area) → X) :
    ∑ k ∈ contrib (mesh width area) c, z k =
      z (periodicSide width area c false) + z (periodicSide width area (prevIdx c) true) := by
  classical
  rw [periodic_contrib]
  exact Finset.sum_pair (by simp [periodicSide])

theorem periodic_signed_sum {X : Type} [AddCommGroup X] (flux : Fin n → X) (c : Fin n) :
    ∑ k ∈ contrib (mesh width area) c, k.orient (flux k.face) = flux c - flux (prevIdx c) := by
  rw [periodic_sum_contrib]
  change flux (periodicSide width area c false).face +
    -(flux (periodicSide width area (prevIdx c) true).face) = _
  simp only [periodicSide_face, sub_eq_add_neg]

theorem periodic_scatter_agrees {X : Type} [AddCommGroup X] (flux : Fin n → X) (c : Fin n) :
    gather (· - ·) flux c = ∑ k ∈ contrib (mesh width area) c, k.orient (flux k.face) := by
  rw [periodic_signed_sum, gather_apply]

variable {S : Type} [AddCommGroup S] [Module ℝ S] (model : Model ℝ ℝ S)
variable (components : Components ℝ S) (stencil : Fin n → Array (Fin n))

private def periodicExterior : ExteriorTrace ℝ (mesh width area) S := fun _ _ tag _ => nomatch tag

omit [AddCommGroup S] [Module ℝ S] in
private theorem periodic_pair (time : ℝ) (u : Fin n → S) (f : Fin n)
    (roundTrip : ∀ c, SelectedRoundTripAt (m := mesh width area) model components stencil u c) :
    firstOrderPair model components stencil (cellIndex width area) (incidenceIndex width area)
      (periodicExterior width area) time u f = (u f, u (nextIdx f)) := by
  change (lift model components firstOrder stencil (cellIndex width area)
    (incidenceIndex width area) u (f, true),
    lift model components firstOrder stencil (cellIndex width area)
      (incidenceIndex width area) u (nextIdx f, false)) = _
  rw [lift_firstOrder_at _ _ _ _ _ _ _ (roundTrip f),
    lift_firstOrder_at _ _ _ _ _ _ _ (roundTrip (nextIdx f))]

theorem periodic_mem_of_witnesses {K : Set S} (ops : StateOps model) (convex : Convex ℝ K)
    (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S)
    (roundTrip : ∀ c, SelectedRoundTripAt (m := mesh width area) model components stencil u c)
    (c : Fin n) (positive : 0 < width c) (nonnegDt : 0 ≤ dt) (old : u c ∈ K)
    (central μout μin : ℝ) (wout win : S)
    (rateOut : 0 ≤ μout) (rateIn : 0 ≤ μin) (memOut : wout ∈ K) (memIn : win ∈ K)
    (owner : flux area (u c) (u (nextIdx c)) = central • model.flux area (u c) + μout • (u c - wout))
    (neighbor : flux area (u (prevIdx c)) (u c) = central • model.flux area (u c) - μin • (u c - win))
    (cfl : dt * (μout + μin) ≤ width c) :
    (advancePeriodic width area model components firstOrder stencil flux time dt u).get c ∈ K := by
  classical
  let μ : Contribution (mesh width area) → ℝ := fun k => if k.2 then μin else μout
  let w : Contribution (mesh width area) → S := fun k => if k.2 then win else wout
  rw [advancePeriodic_get]
  change firstOrderStep model components stencil (cellIndex width area) (incidenceIndex width area)
    flux (periodicExterior width area) time dt u c ∈ K
  have cancel : ∑ k ∈ contrib (mesh width area) c,
      k.orient (model.flux area (u c)) = 0 := by
    rw [periodic_signed_sum width area (fun _ => model.flux area (u c)), sub_self]
  refine firstOrder_cell_mem model components stencil _ _ flux (periodicExterior width area) ops convex
    time dt u c central μ w positive nonnegDt old cancel (roundTrip c) ?_ ?_
  · intro k hk
    rw [periodic_contrib] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · refine ⟨rateOut, memOut, ?_⟩
      unfold Witness
      rw [periodicSide_face, periodic_pair width area model components stencil time u c roundTrip]
      exact owner
    · obtain rfl := Finset.mem_singleton.mp hk
      refine ⟨rateIn, memIn, ?_⟩
      unfold Witness
      rw [periodicSide_face, periodic_pair width area model components stencil time u (prevIdx c) roundTrip,
        nextIdx_prevIdx]
      change -(flux area (u (prevIdx c)) (u c)) = central • (-(model.flux area (u c))) + μin • (u c - win)
      rw [neighbor]
      module
  · rw [periodic_sum_contrib]
    exact cfl

end CFDLean.Exec.FV.Contracts.Blocks

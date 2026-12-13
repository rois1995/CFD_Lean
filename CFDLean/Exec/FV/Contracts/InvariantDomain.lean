import CFDLean.Exec.FV.Contracts.Blocks.Instances.PeriodicLine
import CFDLean.Exec.FV.Contracts.Rusanov
import CFDLean.Exec.FV.PeriodicConservation
import CFDLean.Exec.NonuniformRefinement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ}
variable (width : Fin n → ℝ) (model : Model ℝ ℝ S)
variable (coordinates : Components ℝ S) (stencil : Fin n → Array (Fin n))

/-- The selected coordinate view must recover the mean on both sides of a first-order cell. -/
def SelectedRoundTrip (u : Fin n → S) : Prop :=
  ∀ c, let view := match model.variableMap with
    | none => coordinates
    | some atCell => atCell ((stencil c).map u) (u c)
  view.pack (view.unpack (u c)) = u c

omit [AddCommGroup S] [Module ℝ S] in
private theorem selectedRoundTrip_at (u : Fin n → S)
    (roundTrip : SelectedRoundTrip model coordinates stencil u) (c : Fin n) :
    Blocks.SelectedRoundTripAt (m := mesh width 1) model coordinates stencil u c := by
  have localRoundTrip := roundTrip c
  dsimp only at localRoundTrip
  dsimp only [Blocks.SelectedRoundTripAt]
  cases h : model.variableMap <;> rw [h] at localRoundTrip <;> exact localRoundTrip

variable {coordinates stencil} in
omit [AddCommGroup S] [Module ℝ S] in
theorem lift_mean (u : Fin n → S) (roundTrip : SelectedRoundTrip model coordinates stencil u)
    (i : (mesh width 1).Incidence) :
    lift model coordinates firstOrder stencil (cellIndex width 1) (incidenceIndex width 1) u i = u i.1 := by
  exact Blocks.lift_firstOrder_at _ _ _ _ _ _ _ (selectedRoundTrip_at width model coordinates stencil u roundTrip i.1)

variable (ops : RealStateOps model)
include ops
variable {coordinates stencil} in
theorem advance_firstOrder (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S)
    (roundTrip : SelectedRoundTrip model coordinates stencil u) (c : Fin n) :
    (advancePeriodic width 1 model coordinates firstOrder stencil flux time dt u).get c =
      u c - (dt / width c) • (flux 1 (u c) (u (nextIdx c)) - flux 1 (u (prevIdx c)) (u c)) := by
  simp only [advancePeriodic_get, advanceFV, periodicOperator, Internal.periodicOperator, fvOperator,
    Internal.fvResidualProfile, fvResidual, Internal.assemble,
    scatter_eq_gather width 1 model ops.zero ops.add ops.sub, gather_apply, transfers, facePair,
    lift_mean width model u roundTrip, mesh, nextIdx_prevIdx, ops.sub, ops.scale]

variable {coordinates stencil} in
omit ops in
theorem advance_mem_of_decomposition {K : Set S} (convex : Convex ℝ K)
    (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S) (c : Fin n)
    {ι : Type} (t : Finset ι) (w : ι → ℝ) (z : ι → S)
    (decomposition : (advancePeriodic width 1 model coordinates firstOrder stencil flux time dt u).get c =
      ∑ i ∈ t, w i • z i) (nonneg : ∀ i ∈ t, 0 ≤ w i) (total : ∑ i ∈ t, w i = 1)
    (members : ∀ i ∈ t, z i ∈ K) :
    (advancePeriodic width 1 model coordinates firstOrder stencil flux time dt u).get c ∈ K := by
  rw [decomposition]
  exact convex.sum_mem nonneg total members

theorem rusanov_cell (s : ℝ) (L C R : S)
    (leftZero : model.speed 1 L C = 0 → model.flux 1 L = model.flux 1 C)
    (rightZero : model.speed 1 C R = 0 → model.flux 1 C = model.flux 1 R) :
    let a := model.speed 1 L C
    let b := model.speed 1 C R
    C - s • (rusanov model (1/2) 1 C R - rusanov model (1/2) 1 L C) =
      (1-s*(a+b)) • C + (s*a) • barState model 1 L C + (s*b) • barState model 1 C R := by
  dsimp only
  rw [(rusanov_face model ops 1 C R rightZero).1, (rusanov_face model ops 1 L C leftZero).2]
  module

variable {coordinates stencil} in
theorem advance_rusanov_mem {K : Set S} (convex : Convex ℝ K)
    (time dt : ℝ) (u : Fin n → S) (roundTrip : SelectedRoundTrip model coordinates stencil u)
    (c : Fin n) (hw : 0 < width c) (hdt : 0 ≤ dt) (old : ∀ i, u i ∈ K)
    (rate : ∀ i, 0 ≤ model.speed 1 (u i) (u (nextIdx i)))
    (compatible : ∀ i, model.speed 1 (u i) (u (nextIdx i)) = 0 →
      model.flux 1 (u i) = model.flux 1 (u (nextIdx i)))
    (bars : ∀ i, 0 < model.speed 1 (u i) (u (nextIdx i)) →
      barState model 1 (u i) (u (nextIdx i)) ∈ K)
    (cfl : dt * (model.speed 1 (u (prevIdx c)) (u c) + model.speed 1 (u c) (u (nextIdx c))) ≤ width c) :
    (advancePeriodic width 1 model coordinates firstOrder stencil (rusanov model (1/2)) time dt u).get c ∈ K := by
  have faceMem (i : Fin n) : barState model 1 (u i) (u (nextIdx i)) ∈ K := by
    rcases (rate i).eq_or_lt with h | h
    · simpa [barState, h.symm] using old i
    · exact bars i h
  have leftZero := compatible (prevIdx c)
  rw [nextIdx_prevIdx] at leftZero
  have leftRate : 0 ≤ model.speed 1 (u (prevIdx c)) (u c) := by
    simpa only [nextIdx_prevIdx] using rate (prevIdx c)
  have leftMem : barState model 1 (u (prevIdx c)) (u c) ∈ K := by
    simpa only [nextIdx_prevIdx] using faceMem (prevIdx c)
  exact Blocks.periodic_mem_of_witnesses width 1 model coordinates stencil
    ⟨ops.zero, ops.add, ops.sub, ops.scale⟩ convex (rusanov model (1/2)) time dt u
    (selectedRoundTrip_at width model coordinates stencil u roundTrip)
    c hw hdt (old c) 1 (model.speed 1 (u c) (u (nextIdx c))) (model.speed 1 (u (prevIdx c)) (u c))
    (barState model 1 (u c) (u (nextIdx c))) (barState model 1 (u (prevIdx c)) (u c))
    (rate c) leftRate (faceMem c) leftMem
    (by simpa only [one_smul] using (rusanov_face model ops 1 (u c) (u (nextIdx c)) (compatible c)).1)
    (by simpa only [one_smul] using (rusanov_face model ops 1 (u (prevIdx c)) (u c) leftZero).2)
    (by simpa only [add_comm] using cfl)

end CFDLean.Exec.FV.Contracts

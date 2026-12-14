import CFDLean.Exec.FV.Contracts.InvariantDomain
import CFDLean.Exec.FV.Contracts.Blocks.HO.Local

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ}
variable (width : Fin n → ℝ) (model : Model ℝ ℝ S) (coordinates : Components ℝ S)
variable (reconstruct : ScalarReconstruction (mesh width 1)) (stencil : Fin n → Array (Fin n))
variable (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S) (c : Fin n)

abbrev reconstructedTrace :=
  lift (m := mesh width 1) model coordinates reconstruct stencil
    (cellIndex width 1) (incidenceIndex width 1) u

/-- A three-state flux difference with the supplied ratio of timestep to cell width. -/
abbrev localUpdate (H : S → S → S) (s : ℝ) (l m r : S) : S := m - s • (H m r - H l m)

theorem advance_reconstructed_cell (ops : RealStateOps model) :
    let t := reconstructedTrace width model coordinates reconstruct stencil u
    (advancePeriodic width 1 model coordinates reconstruct stencil flux time dt u).get c =
      u c - (dt/width c) • (flux 1 (t (c,true)) (t (nextIdx c,false)) -
                             flux 1 (t (prevIdx c,true)) (t (c,false))) := by
  simp only [reconstructedTrace, advancePeriodic_get, advanceFV, periodicOperator, Internal.periodicOperator,
    fvOperator, Internal.fvResidualProfile, fvResidual, Internal.assemble,
    scatter_eq_gather width 1 model ops.zero ops.add ops.sub, gather_apply, transfers, facePair,
    mesh, nextIdx_prevIdx, ops.sub, ops.scale]

variable (ops : RealStateOps model)
include ops

/-- The internal transfer cancels between two subcell updates of half the owner's width. -/
theorem advance_reconstructed_halves
    (mean : let t := reconstructedTrace width model coordinates reconstruct stencil u
      (1/2 : ℝ) • (t (c,false) + t (c,true)) = u c) :
    let t := reconstructedTrace width model coordinates reconstruct stencil u
    let s := 2*dt/width c
    let left := localUpdate (flux 1) s (t (prevIdx c,true)) (t (c,false)) (t (c,true))
    let right := localUpdate (flux 1) s (t (c,false)) (t (c,true)) (t (nextIdx c,false))
    (advancePeriodic width 1 model coordinates reconstruct stencil flux time dt u).get c =
      (1/2 : ℝ) • left + (1/2 : ℝ) • right := by
  rw [advance_reconstructed_cell _ _ _ _ _ _ _ _ _ _ ops]
  dsimp only [localUpdate] at mean ⊢
  linear_combination (norm := module) -mean

theorem advance_reconstructed_mem {K : Set S} (convex : Convex ℝ K)
    (mean : let t := reconstructedTrace width model coordinates reconstruct stencil u
      (1/2 : ℝ) • (t (c,false) + t (c,true)) = u c)
    (left : let t := reconstructedTrace width model coordinates reconstruct stencil u
      localUpdate (flux 1) (2*dt/width c) (t (prevIdx c,true)) (t (c,false)) (t (c,true)) ∈ K)
    (right : let t := reconstructedTrace width model coordinates reconstruct stencil u
      localUpdate (flux 1) (2*dt/width c) (t (c,false)) (t (c,true)) (t (nextIdx c,false)) ∈ K) :
    (advancePeriodic width 1 model coordinates reconstruct stencil flux time dt u).get c ∈ K := by
  rw [advance_reconstructed_halves _ _ _ _ _ _ _ _ _ _ ops mean]
  let t := reconstructedTrace width model coordinates reconstruct stencil u
  let s := 2 * dt / width c
  let first := localUpdate (flux 1) s (t (prevIdx c,true)) (t (c,false)) (t (c,true))
  let second := localUpdate (flux 1) s (t (c,false)) (t (c,true)) (t (nextIdx c,false))
  have recovered := Blocks.subcell_average_mem (I := Bool) convex (fun _ => (1/2 : ℝ))
    (fun b => if b then first else second) (fun _ => by norm_num) (by norm_num [Fintype.sum_bool])
    (fun b => by cases b <;> (first | exact right | exact left))
  simpa only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, first, second, t, s]
    using recovered

end CFDLean.Exec.FV.Contracts

import CFDLean.Exec.FV.Contracts.Multidimensional.TrajectoryRecord

/-! Composition of bounded replay segments over the existing trajectory checker. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Multidimensional
open Mesh2D (Values)

variable {State Exact : Type}

/-- Check each batch from the enclosure returned by its predecessor. -/
def certifySegments (accept : State → ObservedStep → Except Refusal (TrajectoryStep State)) :
    State → List (List ObservedStep) → Except Refusal (TrajectoryReport State)
  | initial, [] => .ok ⟨initial, []⟩
  | initial, segment :: remaining => do
    let current ← certifyTrajectory accept initial segment
    let following ← certifySegments accept current.enclosure remaining
    return ⟨following.enclosure, current.reports ++ following.reports⟩

private theorem certifyTrajectory_append
    (accept : State → ObservedStep → Except Refusal (TrajectoryStep State))
    {initial : State} {segment remaining : List ObservedStep}
    {current following : TrajectoryReport State}
    (checked : certifyTrajectory accept initial segment = .ok current)
    (continued : certifyTrajectory accept current.enclosure remaining = .ok following) :
    certifyTrajectory accept initial (segment ++ remaining) =
      .ok ⟨following.enclosure, current.reports ++ following.reports⟩ := by
  induction segment generalizing initial current with
  | nil =>
    cases checked
    simpa using continued
  | cons obs tail ih =>
    cases step : accept initial obs with
    | error problem =>
      simp [certifyTrajectory, step, bind, Except.bind] at checked
    | ok first =>
      cases suffix : certifyTrajectory accept first.enclosure tail with
      | error problem =>
        simp [certifyTrajectory, step, suffix, bind, Except.bind] at checked
      | ok rest =>
        have current_eq : current = ⟨rest.enclosure, (first.dt, first.reports) :: rest.reports⟩ := by
          simpa [certifyTrajectory, step, suffix, bind, Except.bind, pure, Except.pure] using checked.symm
        subst current
        have flat := ih suffix continued
        simp [certifyTrajectory, step, flat, bind, Except.bind, pure, Except.pure]

/-- A successful segmented replay checks the same ordered observations and
returns exactly the report of the unsplit mathematical replay. -/
theorem certifySegments_flatten
    (accept : State → ObservedStep → Except Refusal (TrajectoryStep State))
    {initial : State} {segments : List (List ObservedStep)} {out : TrajectoryReport State}
    (checked : certifySegments accept initial segments = .ok out) :
    certifyTrajectory accept initial segments.flatten = .ok out := by
  induction segments generalizing initial out with
  | nil => exact checked
  | cons segment remaining ih =>
    cases head : certifyTrajectory accept initial segment with
    | error problem =>
      simp [certifySegments, head, bind, Except.bind] at checked
    | ok current =>
      cases tail : certifySegments accept current.enclosure remaining with
      | error problem =>
        simp [certifySegments, head, tail, bind, Except.bind] at checked
      | ok following =>
        have out_eq : out = ⟨following.enclosure, current.reports ++ following.reports⟩ := by
          simpa [certifySegments, head, tail, bind, Except.bind, pure, Except.pure] using checked.symm
        subst out
        simpa using certifyTrajectory_append accept head (ih tail)

private theorem decodedTimes {observations : List ObservedStep}
    {reports : List (ℚ × Array SlotBounds)}
    (timeWords : List.Forall₂ (fun observed report =>
      E1.value observed.timestep = some report.1 ∧ 0 < report.1) observations reports) :
    observations.mapM (fun (observation : ObservedStep) => E1.value observation.timestep) =
      some (reports.map Prod.fst) := by
  induction timeWords with
  | nil => rfl
  | cons valid _ ih =>
    simp [valid.1, ih]

/-- Every checked slot and the final enclosure belong to a single trajectory
from the caller's original enclosed state. The decoded timestep sequence is
unchanged by segmentation, so its sum defines the same exact elapsed time. -/
theorem flattenSegments_sound (volume : ℚ)
    (accept : State → ObservedStep → Except Refusal (TrajectoryStep State))
    (step : ℚ → Exact → Values Exact 6) (pack : Exact → Array ℝ) (rel : State → Exact → Prop)
    (advance : ∀ {u v obs out}, rel u v → accept u obs = .ok out →
      E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧ rel out.enclosure (step out.dt v)[5] ∧
      ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
        SlotSound volume obs.slots[i] (pack (step out.dt v)[i]) bound)
    {initial : State} {reference : Exact} (held : rel initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport State}
    (checked : certifySegments accept initial segments = .ok out) :
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (observation : ObservedStep) => E1.value observation.timestep) = some times ∧
    rel out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots volume step pack reference segments.flatten out.reports := by
  obtain ⟨words, enclosure, slots⟩ :=
    certifyTrajectory_sound volume accept step pack rel advance held (certifySegments_flatten accept checked)
  exact ⟨decodedTimes words, enclosure, slots⟩

end CFDLean.Exec.FV.Contracts.LongHorizon

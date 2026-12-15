import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersRecord

/-! Common slot and prefix accounting for the ordered Euler certificates. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values)

variable {p : Nat} {State Exact : Type}

structure TrajectoryReport (State : Type) where
  enclosure : State
  reports : List (ℚ × Array SlotBounds)

structure TrajectoryStep (State : Type) where
  dt : ℚ
  enclosure : State
  reports : Array SlotBounds

def certifyTrajectory (accept : State → ObservedStep → Except Refusal (TrajectoryStep State)) :
    State → List ObservedStep → Except Refusal (TrajectoryReport State)
  | u, [] => .ok ⟨u, []⟩
  | u, obs :: rest => do
    let current ← accept u obs
    let following ← certifyTrajectory accept current.enclosure rest
    return ⟨following.enclosure, (current.dt, current.reports) :: following.reports⟩

def exactTrajectory (step : ℚ → Exact → Values Exact 6) : Exact → List ℚ → Exact
  | u, [] => u
  | u, dt :: rest => exactTrajectory step (step dt u)[5] rest

def trajectorySlots (volume : ℚ) (step : ℚ → Exact → Values Exact 6) (pack : Exact → Array ℝ) :
    Exact → List ObservedStep → List (ℚ × Array SlotBounds) → Prop
  | _, [], [] => True
  | u, obs :: rest, (dt, bounds) :: reports =>
    let slots := step dt u
    (∀ i : Fin 6, ∃ bound, bounds[i.val]? = some bound ∧ SlotSound volume obs.slots[i] (pack slots[i]) bound) ∧
    trajectorySlots volume step pack slots[5] rest reports
  | _, _, _ => False

theorem certifyTrajectory_sound (volume : ℚ)
    (accept : State → ObservedStep → Except Refusal (TrajectoryStep State))
    (step : ℚ → Exact → Values Exact 6) (pack : Exact → Array ℝ) (rel : State → Exact → Prop)
    (advance : ∀ {u v obs out}, rel u v → accept u obs = .ok out →
      E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧ rel out.enclosure (step out.dt v)[5] ∧
      ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
        SlotSound volume obs.slots[i] (pack (step out.dt v)[i]) bound)
    {u : State} {v : Exact} (held : rel u v) {observations : List ObservedStep}
    {out : TrajectoryReport State} (accepted : certifyTrajectory accept u observations = .ok out) :
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    rel out.enclosure (exactTrajectory step v (out.reports.map Prod.fst)) ∧
    trajectorySlots volume step pack v observations out.reports := by
  induction observations generalizing u v out with
  | nil =>
    cases accepted
    exact ⟨List.Forall₂.nil, held, trivial⟩
  | cons obs rest ih =>
    cases checked : accept u obs with
    | error msg => simp [certifyTrajectory, checked, bind, Except.bind] at accepted
    | ok current =>
      cases following : certifyTrajectory accept current.enclosure rest with
      | error msg => simp [certifyTrajectory, checked, following, bind, Except.bind] at accepted
      | ok tail =>
        simp only [certifyTrajectory, checked, following, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at accepted
        cases accepted
        obtain ⟨word, time, held, slots⟩ := advance held checked
        have rest := ih held following
        exact ⟨rest.1.cons ⟨word, time⟩, rest.2.1, slots, rest.2.2⟩

end CFDLean.Exec.FV.Contracts.Multidimensional

import CFDLean.Exec.FV.Contracts.LongHorizon.BurgersLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.EulerLineReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.CartesianReplay
import CFDLean.Exec.FV.Contracts.LongHorizon.Segments
import FV1DUnifiedDriver

/-! Connect the installed per-stage checks to the exact ordered segment theorem. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Multidimensional CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Mesh2D (Values)

variable {State Exact : Type}

def trajectoryCheck (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State))
    (previous : State) (observed : ObservedStep) : Except Refusal (TrajectoryStep State) :=
  match check previous observed with
  | .error _ => .error .nativeProvenance
  | .ok outcome => .ok ⟨outcome.dt, outcome.enclosure, outcome.slots.map (·.bounds.legacySummary)⟩

private theorem trajectoryCheck_spec (volume : ℚ)
    (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State))
    (step : ℚ → Exact → Values Exact 6) (pack : Exact → Array ℝ) (rel : State → Exact → Prop)
    (sound : ∀ {previous reference observed outcome}, rel previous reference →
      check previous observed = .ok outcome →
      E1.value observed.timestep = some outcome.dt ∧ 0 < outcome.dt ∧
        rel outcome.enclosure (step outcome.dt reference)[5] ∧
        ∀ i : Fin 6, ∃ slot, outcome.slots[i.val]? = some slot ∧
          FrameSound volume observed.slots[i] (pack (step outcome.dt reference)[i]) slot.bounds)
    {previous : State} {reference : Exact} (held : rel previous reference)
    {observed : ObservedStep} {outcome : TrajectoryStep State}
    (accepted : trajectoryCheck check previous observed = .ok outcome) :
    E1.value observed.timestep = some outcome.dt ∧ 0 < outcome.dt ∧
      rel outcome.enclosure (step outcome.dt reference)[5] ∧
      ∀ i : Fin 6, ∃ slot, outcome.reports[i.val]? = some slot ∧
        SlotSound volume observed.slots[i] (pack (step outcome.dt reference)[i]) slot := by
  cases checked : check previous observed with
  | error problem => simp [trajectoryCheck, checked] at accepted
  | ok arithmetic =>
    simp [trajectoryCheck, checked] at accepted
    subst outcome
    obtain ⟨time, positive, final, slots⟩ := sound held checked
    refine ⟨time, positive, final, fun i => ?_⟩
    obtain ⟨slot, here, bound⟩ := slots i
    exact ⟨slot.bounds.legacySummary, by simp [here], bound.toSlotSound⟩

theorem certifyNativeSegments_sound (volume : ℚ)
    (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State))
    (step : ℚ → Exact → Values Exact 6) (pack : Exact → Array ℝ) (rel : State → Exact → Prop)
    (sound : ∀ {previous reference observed outcome}, rel previous reference →
      check previous observed = .ok outcome →
      E1.value observed.timestep = some outcome.dt ∧ 0 < outcome.dt ∧
        rel outcome.enclosure (step outcome.dt reference)[5] ∧
        ∀ i : Fin 6, ∃ slot, outcome.slots[i.val]? = some slot ∧
          FrameSound volume observed.slots[i] (pack (step outcome.dt reference)[i]) slot.bounds)
    {initial : State} {reference : Exact} (held : rel initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport State}
    (accepted : certifySegments (trajectoryCheck check) initial segments = .ok out) :
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (observation : ObservedStep) => E1.value observation.timestep) = some times ∧
    rel out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots volume step pack reference segments.flatten out.reports :=
  flattenSegments_sound volume (trajectoryCheck check) step pack rel
    (fun h ok => trajectoryCheck_spec volume check step pack rel sound h ok) held accepted

theorem certifyBurgersLineSegments_sound {p : Nat} (config : BurgersLineReplay)
    {initial : Array (Eval p)} {reference : Array ℝ} (held : EvalArray initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (Eval p))}
    (accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out) :
    let step := exactBurgersLineSlots config.reconstruction config.width config.epsilon
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    EvalArray out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots config.width step id reference segments.flatten out.reports :=
  certifyNativeSegments_sound config.width config.check _ id EvalArray
    (fun h good => config.check_sound h good) held accepted

theorem certifyEulerLineSegments_sound {p : Nat} (config : EulerLineReplay)
    {initial : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    (held : ArrayRel EulerFits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out) :
    let step := exactEulerLineSlots config.method config.width config.gamma config.epsilon
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    ArrayRel EulerFits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots config.width step packEuler reference segments.flatten out.reports := by
  apply certifyNativeSegments_sound config.width config.check _ packEuler (ArrayRel EulerFits) _ held accepted
  intro _ _ _ _ initial checked
  obtain ⟨time, positive, final, slots⟩ := config.check_sound initial checked
  exact ⟨time, positive, final, fun i => by
    obtain ⟨slot, recorded, bound, _⟩ := slots i
    exact ⟨slot, recorded, bound⟩⟩

theorem certifyBurgersCartesianSegments_sound {p n : Nat} (h : 2 ≤ n)
    (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {initial : Values (Eval p) (n * n)} {reference : Values ℝ (n * n)}
    (held : RelatedValues Eval.Fits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Values (Eval p) (n * n))}
    (accepted : certifySegments (trajectoryCheck (checkBurgersCartesian h method epsilon)) initial segments = .ok out) :
    let step := fun (dt : ℚ) => stages (realBurgersForward h method (epsilon : ℝ) (dt : ℝ)) vectorBlend
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    RelatedValues Eval.Fits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots (squareCellVolume n) step (·.toArray) reference segments.flatten out.reports := by
  let step (dt : ℚ) := stages (realBurgersForward h method (epsilon : ℝ) (dt : ℝ)) vectorBlend
  refine certifyNativeSegments_sound (State := Values (Eval p) (n * n)) (Exact := Values ℝ (n * n))
    (squareCellVolume n) (checkBurgersCartesian h method epsilon) step (·.toArray)
    (RelatedValues Eval.Fits) ?_ held accepted
  intro _ _ _ _ initial checked
  exact checkBurgersCartesian_sound h method epsilon initial checked

theorem certifyEulerCartesianSegments_sound {p n : Nat} (h : 2 ≤ n)
    (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {initial : Values (CartesianEuler.State (Eval p)) (n * n)}
    {reference : Values (CartesianEuler.State ℝ) (n * n)}
    (held : RelatedValues EulerCartesianFits initial reference)
    {segments : List (List ObservedStep)}
    {out : TrajectoryReport (Values (CartesianEuler.State (Eval p)) (n * n))}
    (accepted : certifySegments (trajectoryCheck (checkEulerCartesian h method gamma epsilon)) initial segments = .ok out) :
    let step := fun (dt : ℚ) => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ)
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    RelatedValues EulerCartesianFits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots (squareCellVolume n) step packEulerCartesian reference segments.flatten out.reports := by
  apply certifyNativeSegments_sound (squareCellVolume n) (checkEulerCartesian h method gamma epsilon)
    _ packEulerCartesian (RelatedValues EulerCartesianFits) _ held accepted
  intro _ _ _ _ initial checked
  obtain ⟨time, positive, final, slots⟩ := checkEulerCartesian_sound h method gamma epsilon initial checked
  exact ⟨time, positive, final, fun i => by
    obtain ⟨slot, picked, bounds, _⟩ := slots i
    exact ⟨slot, picked, bounds⟩⟩

def stagesSatisfy (step : ℚ → Exact → Values Exact 6) (property : Exact → Prop) :
    Exact → List ℚ → Prop
  | _, [] => True
  | state, dt :: remaining =>
    let slots := step dt state
    (∀ i : Fin 6, property slots[i]) ∧ stagesSatisfy step property slots[5] remaining

private theorem trajectoryProperty_sound
    (check : State → ObservedStep → Except ArithmeticRefusal (ArithmeticStep State))
    (step : ℚ → Exact → Values Exact 6) (rel : State → Exact → Prop) (property : Exact → Prop)
    (sound : ∀ {previous reference observed arithmetic}, rel previous reference →
      check previous observed = .ok arithmetic →
      rel arithmetic.enclosure (step arithmetic.dt reference)[5] ∧
        ∀ i : Fin 6, property (step arithmetic.dt reference)[i])
    {initial : State} {reference : Exact} (held : rel initial reference)
    {observations : List ObservedStep} {out : TrajectoryReport State}
    (accepted : certifyTrajectory (trajectoryCheck check) initial observations = .ok out) :
    stagesSatisfy step property reference (out.reports.map Prod.fst) := by
  induction observations generalizing initial reference out with
  | nil =>
    cases accepted
    trivial
  | cons observed tail ih =>
    cases checked : check initial observed with
    | error problem => simp [certifyTrajectory, trajectoryCheck, checked, bind, Except.bind] at accepted
    | ok arithmetic =>
      cases continued : certifyTrajectory (trajectoryCheck check) arithmetic.enclosure tail with
      | error problem =>
        simp [certifyTrajectory, trajectoryCheck, checked, continued, bind, Except.bind] at accepted
      | ok next =>
        simp [certifyTrajectory, trajectoryCheck, checked, continued, bind, Except.bind,
          pure, Except.pure] at accepted
        subst out
        obtain ⟨nextState, properties⟩ := sound held checked
        exact ⟨properties, ih nextState continued⟩

theorem eulerLineSegmentMargins_sound {p : Nat} (config : EulerLineReplay)
    {initial : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    (held : ArrayRel EulerFits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out) :
    stagesSatisfy (exactEulerLineSlots config.method config.width config.gamma config.epsilon)
      (fun state => ∀ j (hj : j < state.size), HasEulerMargins config.gamma state[j]) reference
      (out.reports.map Prod.fst) := by
  apply trajectoryProperty_sound config.check _ (ArrayRel EulerFits) _ _ held
    (certifySegments_flatten _ accepted)
  intro _ _ _ _ relation checked
  obtain ⟨_, _, final, slots⟩ := config.check_sound relation checked
  exact ⟨final, fun i => by
    obtain ⟨_, _, _, margins⟩ := slots i
    exact margins⟩

theorem eulerCartesianSegmentMargins_sound {p n : Nat} (h : 2 ≤ n)
    (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {initial : Values (CartesianEuler.State (Eval p)) (n * n)}
    {reference : Values (CartesianEuler.State ℝ) (n * n)}
    (held : RelatedValues EulerCartesianFits initial reference)
    {segments : List (List ObservedStep)}
    {out : TrajectoryReport (Values (CartesianEuler.State (Eval p)) (n * n))}
    (accepted : certifySegments (trajectoryCheck (checkEulerCartesian h method gamma epsilon)) initial segments = .ok out) :
    stagesSatisfy (fun dt => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ))
      (fun state => ∀ j, HasEulerCartesianMargins (gamma : ℝ) (state.get j)) reference
      (out.reports.map Prod.fst) := by
  apply trajectoryProperty_sound (checkEulerCartesian h method gamma epsilon) _
    (RelatedValues EulerCartesianFits) _ _ held (certifySegments_flatten _ accepted)
  intro _ _ _ _ relation checked
  obtain ⟨_, _, final, slots⟩ := checkEulerCartesian_sound h method gamma epsilon relation checked
  exact ⟨final, fun i => by
    obtain ⟨_, _, _, margins⟩ := slots i
    exact margins⟩

theorem nativeResume_append {M : Type → Type} [Monad M] [LawfulMonad M] {S : Type}
    (advance : FV1DDriver.FixedCursor S → M (FV1DDriver.FixedCursor S))
    (first remaining : Nat) (cursor : FV1DDriver.FixedCursor S) :
    FV1DDriver.evolveFixedFrom advance (first + remaining) cursor =
      (FV1DDriver.evolveFixedFrom advance first cursor >>= FV1DDriver.evolveFixedFrom advance remaining) :=
  FV1DDriver.evolveFixedFrom_append advance first remaining cursor

end CFDLean.Exec.FV.Contracts.LongHorizon

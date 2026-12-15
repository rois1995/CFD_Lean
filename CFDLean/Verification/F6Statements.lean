import CFDLean.Exec.FV.Contracts.LongHorizon.NativeBindings

/-! Trusted statements for the F6 recursive replay obligations. -/

namespace CFDLean.Verification.F6Statements

open CFDLean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Contracts.Multidimensional Contracts.LongHorizon
open Mesh2D (Values)

def BurgersLineSegments : Prop :=
  ∀ {p : Nat} (config : BurgersLineReplay)
    {initial : Array (Eval p)} {reference : Array ℝ} (_held : EvalArray initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (Eval p))}
    (_accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out),
    let step := exactBurgersLineSlots config.reconstruction config.width config.epsilon
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    EvalArray out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots config.width step id reference segments.flatten out.reports

def EulerLineSegments : Prop :=
  ∀ {p : Nat} (config : EulerLineReplay)
    {initial : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    (_held : ArrayRel EulerFits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (_accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out),
    let step := exactEulerLineSlots config.method config.width config.gamma config.epsilon
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    ArrayRel EulerFits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots config.width step packEuler reference segments.flatten out.reports

def BurgersCartesianSegments : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n)
    (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {initial : Values (Eval p) (n * n)} {reference : Values ℝ (n * n)}
    (_held : RelatedValues Eval.Fits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Values (Eval p) (n * n))}
    (_accepted : certifySegments (trajectoryCheck (checkBurgersCartesian h method epsilon)) initial segments = .ok out),
    let step := fun (dt : ℚ) => stages (realBurgersForward h method (epsilon : ℝ) (dt : ℝ)) vectorBlend
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    RelatedValues Eval.Fits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots (squareCellVolume n) step (·.toArray) reference segments.flatten out.reports

def EulerCartesianSegments : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n)
    (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {initial : Values (CartesianEuler.State (Eval p)) (n * n)}
    {reference : Values (CartesianEuler.State ℝ) (n * n)}
    (_held : RelatedValues EulerCartesianFits initial reference)
    {segments : List (List ObservedStep)}
    {out : TrajectoryReport (Values (CartesianEuler.State (Eval p)) (n * n))}
    (_accepted : certifySegments (trajectoryCheck (checkEulerCartesian h method gamma epsilon)) initial segments = .ok out),
    let step := fun (dt : ℚ) => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ)
    let times := out.reports.map Prod.fst
    segments.flatten.mapM (fun (obs : ObservedStep) => E1.value obs.timestep) = some times ∧
    RelatedValues EulerCartesianFits out.enclosure (exactTrajectory step reference times) ∧
    trajectorySlots (squareCellVolume n) step packEulerCartesian reference segments.flatten out.reports

def EulerLineSegmentMargins : Prop :=
  ∀ {p : Nat} (config : EulerLineReplay)
    {initial : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    (_held : ArrayRel EulerFits initial reference)
    {segments : List (List ObservedStep)} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (_accepted : certifySegments (trajectoryCheck config.check) initial segments = .ok out),
    stagesSatisfy (exactEulerLineSlots config.method config.width config.gamma config.epsilon)
      (fun state => ∀ j (hj : j < state.size), HasEulerMargins config.gamma state[j]) reference
      (out.reports.map Prod.fst)

def EulerCartesianSegmentMargins : Prop :=
  ∀ {p n : Nat} (h : 2 ≤ n)
    (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {initial : Values (CartesianEuler.State (Eval p)) (n * n)}
    {reference : Values (CartesianEuler.State ℝ) (n * n)}
    (_held : RelatedValues EulerCartesianFits initial reference)
    {segments : List (List ObservedStep)}
    {out : TrajectoryReport (Values (CartesianEuler.State (Eval p)) (n * n))}
    (_accepted : certifySegments (trajectoryCheck (checkEulerCartesian h method gamma epsilon)) initial segments = .ok out),
    stagesSatisfy (fun dt => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ))
      (fun state => ∀ j, HasEulerCartesianMargins (gamma : ℝ) (state.get j)) reference
      (out.reports.map Prod.fst)

end CFDLean.Verification.F6Statements

import CFDLean.Exec.FV.Contracts.LongHorizon.NativeBindings
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowReplay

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

open Contracts.HighOrderBinary64 in
def BurgersLegacyStages : Prop :=
  ∀ (cfg : Parameters) (step : ℚ)
    {initial : IntervalState cfg.method.workingPrecision} {native : Frame}
    {after : StageAudit cfg.method.workingPrecision} {legacy : EnclosedStages cfg step initial}
    {frame : IntervalFrame cfg.method.workingPrecision},
    native[0].size = initial.size →
    (∀ q ∈ [cfg.width, cfg.epsilon, step], ∃ point, singleton q = .ok point) →
    (match method : cfg.method with
      | .musclVanLeer => musclBackend cfg method
      | .wenoJS5 => wenoBackend cfg method) step initial native after = .ok legacy →
    (let reconstruction : CaseFile.Reconstruction := match cfg.method with
      | .musclVanLeer => .muscl "van-leer"
      | .wenoJS5 => .weno cfg.epsilonWord
     burgersLineIntervalFrame reconstruction cfg.width cfg.epsilon step native initial = .ok frame) →
    ∀ i : Fin 6, frame[i] = legacy.frame[i] ∧
      boundSlot cfg.width cfg.budgets native[i] frame[i] =
        boundSlot cfg.width cfg.budgets native[i] legacy.frame[i]

def BurgersShadowSegments : Prop :=
  ∀ (p : Nat) (dxWord : Float) (initial : Array Float)
    (observations : Array ObservedStep) {out : ShadowComparison},
    checkBurgersShadow p dxWord initial observations = .ok out →
    ∃ (dx : ℚ) (n : Nat) (nonzero : NeZero n) (first : E1.Restart.Frame n initial),
      E1.value dxWord = some dx ∧ initial.mapM E1.value = some first.rats ∧
      @ShadowFramesSound n nonzero dx (E1.Restart.real first.vec) observations.toList out.steps.toList

end CFDLean.Verification.F6Statements

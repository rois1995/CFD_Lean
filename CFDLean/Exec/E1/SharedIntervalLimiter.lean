import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.E1.SharedLimiter

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open CFDLean.Exec.FV1D (TimeIntegrator burgersStep burgersStep_dispatch)
open CFDLean.Exec.Scalar

def sharedMusclStep {σ : Type} [Scalar σ] [ScalarSign σ] (L : Limiter)
    (method : TimeIntegrator) (dx dt : σ) (u : Array σ) : Array σ :=
  runLegacySchedule method (E1M.sharedLimiterStep L dx dt) axpby u

def sharedAuditedStep {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : Except Failure (Array (Eval p)) :=
  -- The autonomous actions ignore the tableau's stage-time offsets.
  let tab := match method with
    | .forwardEuler => FV.feTableau
    | .ssprk2 => FV.ssprk2Tableau (@Zero.zero (Eval p) Scalar.toZero)
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero (Eval p) Scalar.toZero)
  FV.runTableau tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ v => do
      let _ ← audit L v
      return E1M.sharedLimiterStep L dx dt v)
    (fun _ a v b w => pure (axpby a v b w)) () () u

theorem sharedMusclStep_eq {σ : Type} [Scalar σ] [ScalarSign σ] [∀ n, OfNat σ n]
    (L : Limiter) (method : TimeIntegrator) (dx dt : σ) (u : Array σ) :
    sharedMusclStep L method dx dt u = burgersStep (.muscl L) method (.uniform dx) dt u := by
  have fe : E1M.sharedLimiterStep L dx dt = limiterEulerStepArray L dx dt :=
    funext (E1M.sharedLimiterStep_eq L dx dt)
  rw [burgersStep_dispatch]
  cases method <;>
    simp only [sharedMusclStep, runLegacySchedule, runAutonomous_fe, fe,
      limiterSsprk2StepArray_eqTableau, limiterSsprk3StepArray_eqTableau]

theorem sharedAuditedStep_eq {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : sharedAuditedStep L method dx dt u = auditedStep L method dx dt u := by
  have fe : E1M.sharedLimiterStep L dx dt = limiterEulerStepArray L dx dt :=
    funext (E1M.sharedLimiterStep_eq L dx dt)
  let stage (v : Array (Eval p)) : Except Failure (Array (Eval p)) := do
    let _ ← audit L v
    return limiterEulerStepArray L dx dt v
  unfold sharedAuditedStep
  simp only [fe]
  cases method
  · change FV.runTableau (FV.feTableau (α := Eval p)) (T := Unit)
      (fun _ _ _ => ()) (fun _ _ _ => stage)
      (fun _ a v b w => pure (axpby a v b w)) () () u = (stage u >>= pure)
    simp [FV.runTableau, FV.runTableau.evaluate, FV.feTableau, Fin.cases, Fin.induction, Fin.induction.go]
    change id <$> stage u = stage u
    simp
  · change FV.runTableau (FV.ssprk2Tableau (@Zero.zero (Eval p) Scalar.toZero))
      (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => stage)
      (fun _ a v b w => pure (axpby a v b w)) () () u = (do
        let first ← stage u
        let second ← stage first
        pure (axpby half u half second))
    simp [FV.runTableau, FV.runTableau.evaluate, FV.ssprk2Tableau, Fin.cases, Fin.induction, Fin.induction.go]
    rfl
  · change FV.runTableau (FV.ssprk3Tableau (@Zero.zero (Eval p) Scalar.toZero))
      (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => stage)
      (fun _ a v b w => pure (axpby a v b w)) () () u = (do
        let first ← stage u
        let second ← stage first
        let thirdStage ← stage (axpby threeQuarters u quarter second)
        pure (axpby third u twoThirds thirdStage))
    rw [FV.ssprk3Tableau_autonomousM]
    simp

theorem sharedAuditedStep_fits {p : Nat} {L : Limiter} {method : TimeIntegrator}
    {dx dt : Eval p} {x t : ℝ} {u out : Array (Eval p)} {v : Array ℝ}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : sharedAuditedStep L method dx dt u = .ok out) :
    EvalArray out (sharedMusclStep L method x t v) := by
  rw [sharedAuditedStep_eq] at success
  rw [sharedMusclStep_eq]
  exact auditedStep_fits hdx hdt h success

def sharedMusclAdapter (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) : Adapter where
  native := sharedMusclStep L method dx
  enclose := fun dt box => do
    let xBox ← singleton x
    let tBox ← singleton dt
    let out ← sharedAuditedStep L method (Eval.mk (p := musclPrecision) (.ok xBox)) (Eval.mk (.ok tBox))
      (box.map (fun d => Eval.mk (.ok d)))
    collect out

noncomputable def sharedMusclExact (L : Limiter) (method : TimeIntegrator) (dx dt : ℚ)
    (u : Array ℝ) : Array ℝ :=
  sharedMusclStep L method (dx : ℝ) (dt : ℝ) u

def checkSharedMuscl (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  -- Mirror the pinned coefficient and width checks in IntervalLimiter.lean.
  let coefficients := match method with
    | .forwardEuler => true
    | .ssprk2 => (half : Float).toBits == 0x3fe0000000000000
    | .ssprk3 => E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords
  let checked : Except Rejection ℚ := match decode dx with
    | .error e => .error ⟨e, 0⟩
    | .ok x =>
      if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
      else if coefficients then .ok x
      else .error ⟨.wordBinding, 0⟩
  let x ← checked
  check (sharedMusclAdapter L method dx x) musclPrecision count limits initial steps

theorem sharedMusclAdapter_eq (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) :
    sharedMusclAdapter L method dx x = musclAdapter L method dx x := by
  have native : sharedMusclStep L method dx = burgersStep (.muscl L) method (.uniform dx) :=
    funext fun dt => funext (sharedMusclStep_eq L method dx dt)
  unfold sharedMusclAdapter
  simp only [native, sharedAuditedStep_eq]
  rfl

theorem sharedMusclExact_eq (L : Limiter) (method : TimeIntegrator) (x : ℚ) :
    sharedMusclExact L method x = musclExact L method x :=
  funext fun dt => funext (sharedMusclStep_eq L method (x : ℝ) (dt : ℝ))

theorem checkSharedMuscl_eq (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) :
    checkSharedMuscl L method count limits dx initial steps = checkMuscl L method count limits dx initial steps := by
  unfold checkSharedMuscl checkMuscl
  simp only [sharedMusclAdapter_eq]
  rfl

theorem checkSharedMuscl_sound {L : Limiter} {method : TimeIntegrator} {count : Nat} {limits : Limits}
    {dx : Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkSharedMuscl L method count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (sharedMusclAdapter L method dx x) (sharedMusclExact L method x) limits initial exactInitial
          box steps.toList rest := by
  rw [checkSharedMuscl_eq] at accepted
  simpa only [sharedMusclAdapter_eq, sharedMusclExact_eq] using checkMuscl_sound accepted

end CFDLean.Exec.E1.Interval

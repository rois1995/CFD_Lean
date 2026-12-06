import CFDLean.Exec.E1.IntervalTrajectory
import CFDLean.Exec.FV.SpatialCompatibility

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility

def Method.sharedStep {σ : Type} [Scalar σ] (method : Method) (dx dt : σ)
    (old : Array σ) : Array σ :=
  runLegacySchedule (match method with
    | .forwardEuler => .forwardEuler
    | .ssprk3 => .ssprk3) (uniformBurgersFirstOrder dx dt) axpby old

/-- Assemble each indexed trace and transfer once in native execution. -/
private def indexedFirstOrder {σ : Type} [Scalar σ] (dx dt : σ) (u : Array σ) : Array σ :=
  let width (_ : Fin u.size) := dx
  let model : FV.Model σ σ σ := legacyBurgers
  let coordinates := FV.scalarComponents σ
  (FV.Internal.advanceIndexedProfile .uniformBurgers width 0 model coordinates FV.firstOrder
    (fun i => #[i]) (FV.Internal.rusanovProfile .uniformBurgers model coordinates Scalar.half)
    0 dt (fun i => u[i])).toArray

private theorem indexedFirstOrder_eq {σ : Type} [Scalar σ] (dx dt : σ) (u : Array σ) :
    uniformBurgersFirstOrder dx dt u = indexedFirstOrder dx dt u := by
  unfold uniformBurgersFirstOrder indexedFirstOrder
  rw [← FV.Periodic1D.advanceIndexedProfile_get]
  apply Array.ext <;> simp [Vector.get]

private def indexedSharedStep {σ : Type} [Scalar σ] (method : Method) (dx dt : σ)
    (old : Array σ) : Array σ :=
  runLegacySchedule (match method with
    | .forwardEuler => .forwardEuler
    | .ssprk3 => .ssprk3) (indexedFirstOrder dx dt) axpby old

@[csimp] theorem Method.sharedStep_compiled : @Method.sharedStep = @indexedSharedStep := by
  funext σ scalar method dx dt old
  unfold Method.sharedStep indexedSharedStep
  rw [funext (indexedFirstOrder_eq dx dt)]

theorem Method.sharedStep_eq {σ : Type} [Scalar σ] (method : Method) (dx dt : σ)
    (old : Array σ) : method.sharedStep dx dt old = method.step dx dt old := by
  have fe : eulerStepArray dx dt = uniformBurgersFirstOrder dx dt :=
    funext (eulerStepArray_eqGeneric dx dt)
  cases method <;>
    simp only [Method.sharedStep, Method.step, runLegacySchedule, runAutonomous_fe,
      ← fe, ssprk3StepArray_eqTableau]

def sharedBurgersAdapter (method : Method) (p : Nat) (dx : Float) (x : ℚ) : Adapter where
  native := method.sharedStep dx
  enclose := fun dt box => do
    let xBox ← singleton x
    let tBox ← singleton dt
    collect (method.sharedStep (Eval.mk (p := p) (.ok xBox)) (Eval.mk (.ok tBox))
      (box.map (fun i => Eval.mk (.ok i))))

noncomputable def sharedBurgersExact (method : Method) (x dt : ℚ) (state : Array ℝ) : Array ℝ :=
  method.sharedStep (x : ℝ) (dt : ℝ) state

def checkSharedBurgers (method : Method) (p count : Nat) (limits : Limits) (dx : Float)
    (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  -- Mirror the pinned checkWidth in IntervalTrajectory.lean.
  let checked : Except Rejection ℚ := match decode dx with
    | .error e => .error ⟨e, 0⟩
    | .ok x =>
      if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
      else if method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords then
        .error ⟨.wordBinding, 0⟩
      else .ok x
  let x ← checked
  check (sharedBurgersAdapter method p dx x) p count limits initial steps

theorem sharedBurgersAdapter_eq (method : Method) (p : Nat) (dx : Float) (x : ℚ) :
    sharedBurgersAdapter method p dx x = burgersAdapter method p dx x := by
  have native : method.sharedStep dx = method.step dx := by
    funext dt u
    exact method.sharedStep_eq dx dt u
  unfold sharedBurgersAdapter
  simp only [native, Method.sharedStep_eq]
  rfl

theorem checkSharedBurgers_eq (method : Method) (p count : Nat) (limits : Limits) (dx : Float)
    (initial : Array Float) (steps : Array Step) :
    checkSharedBurgers method p count limits dx initial steps = checkBurgers method p count limits dx initial steps := by
  unfold checkSharedBurgers checkBurgers
  simp only [sharedBurgersAdapter_eq]
  rfl

theorem sharedBurgersExact_eq (method : Method) (x dt : ℚ) (state : Array ℝ) :
    sharedBurgersExact method x dt state = burgersExact method x dt state :=
  method.sharedStep_eq (x : ℝ) (dt : ℝ) state

theorem checkSharedBurgers_sound {method : Method} {p count : Nat} {limits : Limits} {dx : Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkSharedBurgers method p count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (sharedBurgersAdapter method p dx x) (sharedBurgersExact method x)
          limits initial exactInitial box steps.toList rest := by
  rw [checkSharedBurgers_eq] at accepted
  have exactEq (x : ℚ) : sharedBurgersExact method x = burgersExact method x :=
    funext fun dt => funext (sharedBurgersExact_eq method x dt)
  simpa only [sharedBurgersAdapter_eq, exactEq] using checkBurgers_sound accepted

end CFDLean.Exec.E1.Interval

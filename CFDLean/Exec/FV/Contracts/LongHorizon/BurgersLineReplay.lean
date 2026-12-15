import CFDLean.Exec.E1.SharedInterval
import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.NativeChecks
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.WenoInterval

/-! Replay the scalar shared SSPRK3 tableau with segment-independent interval state. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV1D.Compatibility
open scoped CFDLean.Exec.E1.Interval

structure BurgersLineReplay where
  reconstruction : CaseFile.Reconstruction
  width : ℚ
  epsilon : ℚ

def BurgersLineReplay.initial {p : Nat} (cells : Nat) (data : Json) : Except String (Array (Eval p)) := do
  let native ← NativeReplay.nativeRow 1 data
  unless native.size == cells do throw "shape"
  native.mapM fun word => do return constant p (← NativeReplay.floatValue word)

private def intervalFailure (failure : HighOrderBinary64.StageFailure) : ArithmeticRefusal :=
  let problem := match failure.reason with
    | .interval error => ArithmeticRefusal.interval error
    | .branchMismatch => ⟨.numerical, "native-branch-mismatch", none⟩
    | .certificateCfl => ⟨.inconclusive, "interval-inconclusive", none⟩
  { problem with slot := some failure.slot }

private def intervalForward {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon dt : Eval p)
    (native : HighOrderBinary64.Frame) : HighOrderBinary64.IntervalAction p :=
  match method with
  | .firstOrder => fun _ state => .ok (Method.sharedStep .forwardEuler dx dt state)
  | .muscl _ => HighOrderBinary64.musclIntervalFE dx dt (fun _ _ => .ok ()) (HighOrderBinary64.branchAudit native)
  | .weno _ => HighOrderBinary64.wenoIntervalFE epsilon dx dt native[0].size (fun _ _ => .ok ())

noncomputable def exactBurgersLineSlots (method : CaseFile.Reconstruction)
    (dx epsilon dt : ℚ) (u : Array ℝ) : _root_.Vector (Array ℝ) 6 :=
  match method with
  | .firstOrder => Multidimensional.stages (Method.sharedStep .forwardEuler (dx : ℝ) (dt : ℝ)) axpby u
  | .muscl _ => HighOrderBinary64.stages .musclVanLeer (epsilon : ℝ) (dx : ℝ) (dt : ℝ) u
  | .weno _ => HighOrderBinary64.stages .wenoJS5 (epsilon : ℝ) (dx : ℝ) (dt : ℝ) u

private theorem intervalSlots_sound {p : Nat} (method : CaseFile.Reconstruction)
    (dx epsilon dt : ℚ) {native : HighOrderBinary64.Frame}
    {initial : Array (Eval p)} {exact : Array ℝ} (held : EvalArray initial exact)
    (shape : native[0].size = initial.size) {out : _root_.Vector (Array (Eval p)) 6}
    (accepted : HighOrderBinary64.intervalStages
      (intervalForward method (constant p dx) (constant p epsilon) (constant p dt) native)
      (fun _ _ => .ok ()) initial = .ok out) (i : Fin 6) :
    EvalArray out[i] (exactBurgersLineSlots method dx epsilon dt exact)[i] := by
  cases method with
  | firstOrder =>
    let step := Method.sharedStep .forwardEuler (constant p dx) (constant p dt)
    have h : auditedStages (ε := HighOrderBinary64.StageFailure)
        (fun _ u => .ok (step u)) (fun _ a l b r => .ok (axpby a l b r)) initial = .ok out := by
      exact accepted
    apply auditedStages_related _ _ EvalArray held _ _ h i
    · intro _ _ _ _ related success
      cases success
      exact uniformBurgersFirstOrder_related (constant_fits p dx) (constant_fits p dt) related
    · intro _ _ _ _ _ _ _ _ _ _ hl hr hleft hright ok
      cases ok
      exact intervalBlend_related hl hr hleft hright
  | muscl limiter =>
    exact HighOrderBinary64.muscl_stages_related (constant_fits p dx) (constant_fits p dt) held accepted i
  | weno word =>
    have checked : HighOrderBinary64.intervalStages
        (HighOrderBinary64.wenoIntervalFE (constant p epsilon) (constant p dx) (constant p dt)
          initial.size (fun _ _ => .ok ())) (fun _ _ => .ok ()) initial = .ok out := by
      simpa only [intervalForward, shape] using accepted
    exact HighOrderBinary64.weno_stages_related (constant_fits p epsilon) (constant_fits p dx)
      (constant_fits p dt) held checked i

private def faceTraces {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon : Eval p)
    (state : Array (Eval p)) (i : Fin state.size) : Eval p × Eval p :=
  let width (_ : Fin state.size) := dx
  let reconstruct : ScalarReconstruction (Periodic1D.mesh width (1 : Eval p)) :=
    match method with
    | .firstOrder => firstOrder
    | .muscl _ => Internal.muscl1D .uniformBurgers (limiterSlope .vanLeer)
    | .weno _ => Periodic1D.wenoJS5 epsilon
  (reconstruct (fun j => state[j]) i (i, false), reconstruct (fun j => state[j]) i (i, true))

private def stageCfl {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon dt : Eval p)
    (states : _root_.Vector (Array (Eval p)) 6) : Except ArithmeticRefusal ℚ := do
  let inputSlots : _root_.Vector (Fin 6) 3 := #v[0, 1, 3]
  let mut greatest : ℚ := 0
  for visit in List.finRange 3 do
    let index := inputSlots[visit]
    let state := states[index]
    for i in List.finRange state.size do
      let (left, right) := faceTraces method dx epsilon state i
      let speed := CFDLean.Exec.Scalar.max (CFDLean.Exec.Scalar.abs left) (CFDLean.Exec.Scalar.abs right)
      let cfl ← fromEval (dt * speed / dx)
      greatest := max greatest (← requireUpper cfl (1/2) "cfl" index.val)
  return greatest

def BurgersLineReplay.check {p : Nat} (config : BurgersLineReplay)
    (previous : Array (Eval p)) (observed : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Array (Eval p))) := do
  let dt ← (decode observed.timestep).mapError ArithmeticRefusal.interval
  unless 0 < config.width && 0 < dt do throw ⟨.invalid, "invalid-parameters", none⟩
  unless observed.slots[0].size = previous.size do throw ⟨.invalid, "shape", none⟩
  let dx := constant p config.width
  let eps := constant p config.epsilon
  let time := constant p dt
  let states ← (HighOrderBinary64.intervalStages
    (intervalForward config.reconstruction dx eps time observed.slots) (fun _ _ => .ok ()) previous)
    |>.mapError intervalFailure
  let cfl ← stageCfl config.reconstruction dx eps time states
  let slots ← auditEvery fun i => do
    let bounds ← checkedFrame config.width i.val observed.slots[i] states[i]
    return ({ bounds } : ArithmeticSlot)
  return ⟨dt, states[5], slots, cfl, none, none⟩

theorem BurgersLineReplay.check_sound {p : Nat} (config : BurgersLineReplay)
    {previous : Array (Eval p)} {reference : Array ℝ} (held : EvalArray previous reference)
    {observed : ObservedStep} {out : ArithmeticStep (Array (Eval p))}
    (accepted : config.check previous observed = .ok out) :
    let exact := exactBurgersLineSlots config.reconstruction config.width config.epsilon out.dt reference
    E1.value observed.timestep = some out.dt ∧ 0 < out.dt ∧ EvalArray out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ slot, out.slots[i.val]? = some slot ∧
      FrameSound config.width observed.slots[i] exact[i] slot.bounds := by
  cases hd : decode observed.timestep with
  | error problem => simp [BurgersLineReplay.check, hd, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases parameters : 0 < config.width ∧ 0 < dt
    · by_cases shape : observed.slots[0].size = previous.size
      · let dx := constant p config.width
        let e := constant p config.epsilon
        let t := constant p dt
        cases hStates : HighOrderBinary64.intervalStages
            (intervalForward config.reconstruction dx e t observed.slots) (fun _ _ => .ok ()) previous with
        | error problem =>
          simp [BurgersLineReplay.check, hd, parameters, shape, dx, e, t, hStates, Except.mapError,
            bind, Except.bind] at accepted
        | ok states =>
          cases hc : stageCfl config.reconstruction dx e t states with
          | error problem =>
            simp [BurgersLineReplay.check, hd, parameters, shape, dx, e, t, hStates, hc, Except.mapError,
              bind, Except.bind] at accepted
          | ok cfl =>
            let audits := auditEvery fun i : Fin 6 => do
              let bounds ← checkedFrame config.width i.val observed.slots[i] states[i]
              return ({ bounds } : ArithmeticSlot)
            have outcome : (do
                let slots ← audits
                return (⟨dt, states[5], slots, cfl, none, none⟩ : ArithmeticStep (Array (Eval p)))) = .ok out := by
              simpa [BurgersLineReplay.check, hd, parameters, shape, dx, e, t, hStates, hc, audits,
                Except.mapError, bind, Except.bind] using accepted
            cases checked : audits with
            | error problem => simp [checked, bind, Except.bind] at outcome
            | ok slots =>
              simp only [checked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at outcome
              subst out
              have fit := intervalSlots_sound config.reconstruction config.width config.epsilon dt held shape hStates
              refine ⟨decode_sound hd, parameters.2, fit 5, ?_⟩
              intro i
              have allFrames := mapM_sound checked
              have inside : i.val < (Array.ofFn fun j : Fin 6 => do
                  let bounds ← checkedFrame config.width j.val observed.slots[j] states[j]
                  return ({ bounds } : ArithmeticSlot)).size := by simp
              have index : i.val < slots.size := allFrames.size_eq ▸ inside
              have stored := allFrames.cell i.val inside index
              simp only [id_eq, Array.getElem_ofFn] at stored
              change (do
                let bounds ← checkedFrame config.width i.val observed.slots[i] states[i]
                pure ({ bounds } : ArithmeticSlot)) = .ok slots[i.val] at stored
              refine ⟨slots[i.val], by simp [index], ?_⟩
              cases frame : checkedFrame config.width i.val observed.slots[i] states[i] with
              | error problem => simp [frame, bind, Except.bind] at stored
              | ok bounds =>
                simp [frame, bind, Except.bind, pure, Except.pure] at stored
                rw [← stored]
                exact checkedFrame_sound parameters.1.le (fit i) frame
      · simp [BurgersLineReplay.check, hd, parameters, shape, Except.mapError, bind, Except.bind, throw] at accepted
    · simp [BurgersLineReplay.check, hd, parameters, Except.mapError, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon

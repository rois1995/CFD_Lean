import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineRecord

/-! The segmented Euler line checker reuses the established interval tableau and face selections. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

structure EulerLineReplay where
  method : EulerLineMethod
  width : ℚ
  gamma : ℚ
  epsilon : ℚ

def EulerLineReplay.initial {p : Nat} (cells : Nat) (data : Json) :
    Except String (Array (EulerState (Eval p))) := do
  let entries ← data.getArr?
  unless entries.size == cells do throw "shape"
  let states ← entries.mapM fun row => do
    let words ← NativeReplay.nativeRow 3 (.arr #[row])
    let components ← words.mapM NativeReplay.floatValue
    return triple (constant p components[0]!) (constant p components[1]!) (constant p components[2]!)
  return materializeEulerArray states

private def intervalMargins {p : Nat} (gamma : Eval p) (index : Nat)
    (state : EulerState (Eval p)) : Except ArithmeticRefusal (ℚ × ℚ) := do
  let rho ← requireLower (← fromEval (state 0)) eulerMargin "density-margin" index
  let gasPressure ← requireLower (← fromEval (pressure 1 Scalar.two gamma state)) eulerMargin
    "pressure-margin" index
  return (rho, gasPressure)

private theorem intervalMargins_sound {p : Nat} {gamma : Eval p} {g : ℝ} {index : Nat}
    {state : EulerState (Eval p)} {exact : EulerState ℝ} {margins : ℚ × ℚ}
    (gas : gamma.Fits g) (held : EulerFits state exact)
    (accepted : intervalMargins gamma index state = .ok margins) : HasEulerMargins g exact := by
  cases hDensity : fromEval (state 0) with
  | error problem => simp [intervalMargins, hDensity, bind, Except.bind] at accepted
  | ok density =>
    cases hRho : requireLower density eulerMargin "density-margin" index with
    | error problem => simp [intervalMargins, hDensity, hRho, bind, Except.bind] at accepted
    | ok rho =>
      cases hPressure : fromEval (pressure 1 Scalar.two gamma state) with
      | error problem => simp [intervalMargins, hDensity, hRho, hPressure, bind, Except.bind] at accepted
      | ok pressureBounds =>
        cases hGas : requireLower pressureBounds eulerMargin "pressure-margin" index with
        | error problem =>
          simp [intervalMargins, hDensity, hRho, hPressure, hGas, bind, Except.bind] at accepted
        | ok pressureLower =>
          have realRho := requireLower_sound (fromEval_sound (held 0) hDensity) hRho
          have realP := requireLower_sound (fromEval_sound (conservedEulerPressure_fits gas held) hPressure) hGas
          exact ⟨(Rat.cast_le.mpr realRho.1).trans realRho.2, (Rat.cast_le.mpr realP.1).trans realP.2⟩

private def intervalSlot {p : Nat} (volume : ℚ) (gamma : Eval p) (index : Nat)
    (observed : Array Float) (state : Array (EulerState (Eval p))) : Except ArithmeticRefusal ArithmeticSlot := do
  let margins ← state.mapM (intervalMargins gamma index)
  let bounds ← checkedFrame volume index observed (packEuler state)
  return ⟨bounds, (margins.map Prod.fst).min?, (margins.map Prod.snd).min?⟩

private theorem intervalSlot_sound {p : Nat} {volume : ℚ} {gamma : Eval p} {g : ℝ} {index : Nat}
    {observed : Array Float} {state : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    {out : ArithmeticSlot} (positive : 0 ≤ volume) (gas : gamma.Fits g)
    (held : ArrayRel EulerFits state reference)
    (accepted : intervalSlot volume gamma index observed state = .ok out) :
    FrameSound volume observed (packEuler reference) out.bounds ∧
      ∀ i (hi : i < reference.size), HasEulerMargins g reference[i] := by
  cases hm : state.mapM (intervalMargins gamma index) with
  | error problem => simp [intervalSlot, hm, bind, Except.bind] at accepted
  | ok margins =>
    cases hb : checkedFrame volume index observed (packEuler state) with
    | error problem => simp [intervalSlot, hm, hb, bind, Except.bind] at accepted
    | ok bounds =>
      simp [intervalSlot, hm, hb, bind, Except.bind, pure, Except.pure] at accepted
      subst out
      refine ⟨checkedFrame_sound positive (packEuler_fits held) hb, ?_⟩
      intro i hi
      have hs : i < state.size := held.size_eq.symm ▸ hi
      have audited := mapM_sound hm
      exact intervalMargins_sound gas (held.cell i hs hi) (audited.cell i hs (audited.size_eq ▸ hs))

private def stageCfl {p : Nat} (method : EulerLineMethod) (dx gamma epsilon dt : Eval p)
    (observed : Values Json 3) (slots : Values (Array (EulerState (Eval p))) 6) :
    Except ArithmeticRefusal ℚ := do
  let inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]
  let mut greatest : ℚ := 0
  for visit in List.finRange 3 do
    let index := inputSlots[visit]
    let input := slots[index]
    let valid := intervalEulerValid gamma
    unless observed[visit] == eulerLineBranches method dx epsilon valid input do
      throw ⟨.numerical, "native-branch-mismatch", some index.val⟩
    let used := eulerLineSelect valid input (eulerLineRawPairs method dx epsilon input)
    for face in List.finRange input.size do
      let cfl ← fromEval (dt * eulerLineRate dx gamma evalSqrt used face)
      greatest := max greatest (← requireUpper cfl (1/2) "cfl" index.val)
  return greatest

/-- The MD64 step reports a one-sided refusal. Revisit only that failed
stage so an overlapping interval is distinguished from a proved failure. -/
private def diagnoseEulerLine {p : Nat} (method : EulerLineMethod) (dx gamma epsilon dt : Eval p)
    (previous : Array (EulerState (Eval p))) (failure : Refusal) : ArithmeticRefusal :=
  let check (label : Fin 5) (state : Array (EulerState (Eval p))) :
      Except ArithmeticRefusal (Array (EulerState (Eval p))) := do
    match intervalEulerLineForward method dx gamma epsilon dt state with
    | .ok next => return next
    | .error reason =>
      match reason with
      | .densityMargin | .pressureMargin =>
        let _ ← state.mapM (intervalMargins gamma label.val)
        let raw := eulerLineRawPairs method dx epsilon state
        let used := eulerLineSelect (intervalEulerValid gamma) state raw
        for traces in used.toArray do
          let _ ← intervalMargins gamma label.val traces.1
          let _ ← intervalMargins gamma label.val traces.2
      | .cfl =>
        let used := eulerLineSelect (intervalEulerValid gamma) state (eulerLineRawPairs method dx epsilon state)
        for i in List.finRange state.size do
          let _ ← requireUpper (← fromEval (dt * eulerLineRate dx gamma evalSqrt used i)) (1/2) "cfl" label.val
      | _ => pure ()
      throw { ArithmeticRefusal.inherited reason with slot := some label.val }
  match failure with
  | .densityMargin | .pressureMargin | .cfl =>
    match auditedStages check (fun _ a l b r => .ok (materializeEulerArray (eulerBlend a l b r))) previous with
    | .error diagnostic => diagnostic
    | .ok _ => ArithmeticRefusal.inherited failure
  | _ => ArithmeticRefusal.inherited failure

def EulerLineReplay.check {p : Nat} (config : EulerLineReplay)
    (previous : Array (EulerState (Eval p))) (observed : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Array (EulerState (Eval p)))) := do
  let dt ← (decode observed.timestep).mapError ArithmeticRefusal.interval
  unless 0 < config.width && 1 < config.gamma && 0 < dt do
    throw ⟨.invalid, "invalid-parameters", none⟩
  let dx := constant p config.width
  let gamma := constant p config.gamma
  let epsilon := constant p config.epsilon
  let intervalDt := constant p dt
  let slots ← (intervalEulerLineStages config.method dx gamma epsilon intervalDt previous).mapError
    (diagnoseEulerLine config.method dx gamma epsilon intervalDt previous)
  let cfl ← stageCfl config.method dx gamma epsilon intervalDt observed.branches slots
  let reports ← auditEvery fun i => intervalSlot config.width gamma i.val observed.slots[i] slots[i]
  return ⟨dt, slots[5], reports, cfl, none, none⟩

theorem EulerLineReplay.check_sound {p : Nat} (config : EulerLineReplay)
    {previous : Array (EulerState (Eval p))} {reference : Array (EulerState ℝ)}
    (held : ArrayRel EulerFits previous reference) {observed : ObservedStep}
    {out : ArithmeticStep (Array (EulerState (Eval p)))}
    (accepted : config.check previous observed = .ok out) :
    let exact := exactEulerLineSlots config.method config.width config.gamma config.epsilon out.dt reference
    E1.value observed.timestep = some out.dt ∧ 0 < out.dt ∧
    ArrayRel EulerFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ slot, out.slots[i.val]? = some slot ∧
      FrameSound config.width observed.slots[i] (packEuler exact[i]) slot.bounds ∧
      ∀ j (hj : j < exact[i].size), HasEulerMargins config.gamma exact[i][j] := by
  cases hdt : decode observed.timestep with
  | error problem => simp [EulerLineReplay.check, hdt, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases valid : 0 < config.width ∧ 1 < config.gamma ∧ 0 < dt
    · let dx := constant p config.width
      let g := constant p config.gamma
      let eps := constant p config.epsilon
      let time := constant p dt
      cases hStages : intervalEulerLineStages config.method dx g eps time previous with
      | error problem =>
        simp [EulerLineReplay.check, hdt, valid, dx, g, eps, time, hStages,
          Except.mapError, bind, Except.bind] at accepted
      | ok slots =>
        cases hCfl : stageCfl config.method dx g eps time observed.branches slots with
        | error problem =>
          simp [EulerLineReplay.check, hdt, valid, dx, g, eps, time, hStages, hCfl,
            Except.mapError, bind, Except.bind] at accepted
        | ok cfl =>
          let checks := auditEvery fun i : Fin 6 => intervalSlot config.width g i.val observed.slots[i] slots[i]
          have result : (do
            let reports ← checks
            pure (⟨dt, slots[5], reports, cfl, none, none⟩ : ArithmeticStep (Array (EulerState (Eval p))))) = .ok out := by
            simpa [EulerLineReplay.check, hdt, valid, dx, g, eps, time, hStages, hCfl, checks,
              Except.mapError, bind, Except.bind] using accepted
          cases hChecks : checks with
          | error problem => simp [hChecks, bind, Except.bind] at result
          | ok reports =>
            simp only [hChecks, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
            subst out
            have fit := intervalEulerLineStages_sound config.method (constant_fits p config.width)
              (constant_fits p config.gamma) (constant_fits p config.epsilon) (constant_fits p dt) held hStages
            refine ⟨decode_sound hdt, valid.2.2, fit 5, ?_⟩
            intro i
            have audit := mapM_sound hChecks
            have before : i.val < (Array.ofFn fun j : Fin 6 =>
                intervalSlot config.width g j.val observed.slots[j] slots[j]).size := by simp
            have after : i.val < reports.size := audit.size_eq ▸ before
            refine ⟨reports[i.val], by simp [after], ?_⟩
            have good := audit.cell i.val before after
            simp only [id_eq, Array.getElem_ofFn] at good
            exact intervalSlot_sound valid.1.le (constant_fits p config.gamma) (fit i) good
    · simp [EulerLineReplay.check, hdt, and_assoc, valid, Except.mapError, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon

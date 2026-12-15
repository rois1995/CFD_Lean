import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianRecord

/-! Segmented replay for the two existing square Cartesian state representations. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

def cartesianBurgersInitial (size : Nat) (data : Json) : Except String (Values (Eval p) size) := do
  let native ← NativeReplay.nativeRow 1 data
  let values ← native.mapM NativeReplay.floatValue
  NativeReplay.fitSize size (values.map (constant p))

def cartesianEulerInitial (size : Nat) (data : Json) :
    Except String (Values (CartesianEuler.State (Eval p)) size) := do
  let cells ← data.getArr?
  let points ← cells.mapM fun row => do
    let native ← NativeReplay.nativeRow 4 (.arr #[row])
    let values ← native.mapM NativeReplay.floatValue
    NativeReplay.fitSize 4 (values.map (constant p))
  NativeReplay.fitSize size points

private def inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]

private def checkCfls (dt : Eval p) (index : Nat) (rate : Values (Eval p) (n * n)) :
    Except ArithmeticRefusal ℚ := do
  let results ← rate.toArray.mapM fun r => do
    requireUpper (← fromEval (dt * r)) (1/2) "cfl" index
  return results.max?.getD 0

private def burgersTags (method : CartesianBurgers.Reconstruction) (u : Values (Eval p) (n * n)) : Json :=
  match method with
  | .firstOrder => .null
  | .weno => toJson "all-weno-points-used"
  | .vanLeer => toJson (Array.ofFn fun f : Fin (2 * (n * n)) =>
    let (_, cell) := (PeriodicMesh2D.faceIndex n).symm f
    let owner := PeriodicMesh2D.cellIndex n cell
    let (before, after) := Reconstruction2D.directionalNeighbors owner f
    CFDLean.Exec.ScalarSign.isPos ((u[owner] - u[before]) * (u[after] - u[owner])))

private def scalarSlot (volume : ℚ) (index : Nat) (words : Array Float)
    (state : Array (Eval p)) : Except ArithmeticRefusal ArithmeticSlot :=
  (checkedFrame volume index words state).map fun bounds => { bounds }

private theorem scalarSlot_sound {volume : ℚ} {index : Nat} {words : Array Float}
    {state : Array (Eval p)} {exact : Array ℝ} {out : ArithmeticSlot}
    (volumeNonnegative : 0 ≤ volume) (held : EvalArray state exact)
    (success : scalarSlot volume index words state = .ok out) :
    FrameSound volume words exact out.bounds := by
  cases checked : checkedFrame volume index words state with
  | error problem => simp [scalarSlot, checked, Except.map] at success
  | ok bounds =>
    simp [scalarSlot, checked, Except.map] at success
    subst out
    exact checkedFrame_sound volumeNonnegative held checked

private def burgersCourants (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : Eval p)
    (observed : Values Json 3) (stages : Values (Values (Eval p) (n * n)) 6) :
    Except ArithmeticRefusal (List ℚ) :=
  (List.finRange 3).mapM fun visit => do
    let index := inputSlots[visit]
    let stage := stages[index]
    unless burgersTags method stage == observed[visit] do
      throw ⟨.numerical, "native-branch-mismatch", some index.val⟩
    checkCfls dt index.val (intervalBurgersRates p h method epsilon stage)

private def diagnoseBurgersCartesian (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (e t : Eval p)
    (previous : Values (Eval p) (n * n)) (failure : Refusal) : ArithmeticRefusal :=
  let check (label : Fin 5) (state : Values (Eval p) (n * n)) :
      Except ArithmeticRefusal (Values (Eval p) (n * n)) := do
    match intervalBurgersForward p h method e t state with
    | .ok next => return next
    | .error reason =>
      if reason == .cfl then
        let _ ← checkCfls t label.val (intervalBurgersRates p h method e state)
      throw { ArithmeticRefusal.inherited reason with slot := some label.val }
  if failure == .cfl then
    match auditedStages check (fun _ a l b r => .ok (vectorBlend a l b r)) previous with
    | .error diagnostic => diagnostic
    | .ok _ => ArithmeticRefusal.inherited failure
  else ArithmeticRefusal.inherited failure

def checkBurgersCartesian (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    (previous : Values (Eval p) (n * n)) (obs : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Values (Eval p) (n * n))) := do
  let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
  unless 0 < dt do throw ⟨.invalid, "invalid-parameters", none⟩
  let e := constant p epsilon
  let t := constant p dt
  let stages ← (intervalBurgersStages p h method e t previous).mapError
    (diagnoseBurgersCartesian h method e t previous)
  let cfl ← burgersCourants h method e t obs.branches stages
  let slots ← auditEvery fun i => scalarSlot (squareCellVolume n) i.val obs.slots[i] stages[i].toArray
  return ⟨dt, stages[5], slots, cfl.foldl max 0, none, none⟩

theorem checkBurgersCartesian_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {previous : Values (Eval p) (n * n)} {reference : Values ℝ (n * n)}
    (held : RelatedValues Eval.Fits previous reference) {obs : ObservedStep}
    {out : ArithmeticStep (Values (Eval p) (n * n))}
    (accepted : checkBurgersCartesian h method epsilon previous obs = .ok out) :
    let exact := stages (realBurgersForward h method (epsilon : ℝ) (out.dt : ℝ)) vectorBlend reference
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧ RelatedValues Eval.Fits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ slot, out.slots[i.val]? = some slot ∧
      FrameSound (squareCellVolume n) obs.slots[i] exact[i].toArray slot.bounds := by
  cases hd : decode obs.timestep with
  | error problem => simp [checkBurgersCartesian, hd, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases parameters : 0 < dt
    · let e := constant p epsilon
      let t := constant p dt
      cases hStages : intervalBurgersStages p h method e t previous with
      | error problem =>
        simp [checkBurgersCartesian, hd, parameters, e, t, hStages, Except.mapError, bind, Except.bind] at accepted
      | ok checked =>
        cases hCfl : burgersCourants h method e t obs.branches checked with
        | error problem =>
          simp [checkBurgersCartesian, hd, parameters, e, t, hStages, hCfl,
            Except.mapError, bind, Except.bind] at accepted
        | ok courants =>
          let checks := auditEvery fun i : Fin 6 => scalarSlot (squareCellVolume n) i.val obs.slots[i] checked[i].toArray
          have result : (do
            let slots ← checks
            return (⟨dt, checked[5], slots, courants.foldl max 0, none, none⟩ :
              ArithmeticStep (Values (Eval p) (n * n)))) = .ok out := by
            simpa [checkBurgersCartesian, hd, parameters, e, t, hStages, hCfl, checks,
              Except.mapError, bind, Except.bind] using accepted
          cases hChecked : checks with
          | error problem => simp [hChecked, bind, Except.bind] at result
          | ok reports =>
            simp only [hChecked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
            subst out
            have fit := intervalBurgersStages_sound h method (constant_fits p epsilon) (constant_fits p dt) held hStages
            refine ⟨decode_sound hd, parameters, fit 5, ?_⟩
            intro i
            have audit := mapM_sound hChecked
            have before : i.val < (Array.ofFn fun j : Fin 6 =>
                scalarSlot (squareCellVolume n) j.val obs.slots[j] checked[j].toArray).size := by simp
            have after : i.val < reports.size := audit.size_eq ▸ before
            refine ⟨reports[i.val], by simp [after], ?_⟩
            have good := audit.cell i.val before after
            simp only [id_eq, Array.getElem_ofFn] at good
            refine scalarSlot_sound (by unfold squareCellVolume; positivity) ⟨by simp, ?_⟩ good
            intro j hj _
            have valid : j < n * n := by simpa using hj
            exact fit i ⟨j, valid⟩
    · simp [checkBurgersCartesian, hd, parameters, Except.mapError, bind, Except.bind, throw] at accepted

private def eulerMargins (gamma : Eval p) (index : Nat) (state : CartesianEuler.State (Eval p)) :
    Except ArithmeticRefusal (ℚ × ℚ) := do
  let rho ← requireLower (← fromEval (state.get 0)) eulerMargin "density-margin" index
  let pressure ← requireLower (← fromEval (Mesh2D.Euler.pressure gamma state.get)) eulerMargin
    "pressure-margin" index
  return (rho, pressure)

private theorem eulerMargins_sound {gamma : Eval p} {g : ℝ} {index : Nat}
    {state : CartesianEuler.State (Eval p)} {exact : CartesianEuler.State ℝ} {bounds : ℚ × ℚ}
    (gas : gamma.Fits g) (relation : EulerCartesianFits state exact)
    (accepted : eulerMargins gamma index state = .ok bounds) : HasEulerCartesianMargins g exact := by
  cases hDensity : fromEval (state.get 0) with
  | error problem => simp [eulerMargins, hDensity, bind, Except.bind] at accepted
  | ok density =>
    cases hRho : requireLower density eulerMargin "density-margin" index with
    | error problem => simp [eulerMargins, hDensity, hRho, bind, Except.bind] at accepted
    | ok rho =>
      cases hPressure : fromEval (Mesh2D.Euler.pressure gamma state.get) with
      | error problem => simp [eulerMargins, hDensity, hRho, hPressure, bind, Except.bind] at accepted
      | ok pressureBounds =>
        cases hGas : requireLower pressureBounds eulerMargin "pressure-margin" index with
        | error problem =>
          simp [eulerMargins, hDensity, hRho, hPressure, hGas, bind, Except.bind] at accepted
        | ok pressureLower =>
          have realRho := requireLower_sound (fromEval_sound (relation 0) hDensity) hRho
          have realP := requireLower_sound (fromEval_sound (eulerCartesianPressure_fits gas relation) hPressure) hGas
          exact ⟨(Rat.cast_le.mpr realRho.1).trans realRho.2, (Rat.cast_le.mpr realP.1).trans realP.2⟩

private def eulerAuditSlot (gamma : Eval p) (index : Nat) (words : Array Float)
    (stage : Values (CartesianEuler.State (Eval p)) (n * n)) : Except ArithmeticRefusal ArithmeticSlot := do
  let margins ← auditEvery fun i => eulerMargins gamma index (stage.get i)
  let bounds ← checkedFrame (squareCellVolume n) index words (packEulerCartesian stage)
  return ⟨bounds, (margins.map Prod.fst).min?, (margins.map Prod.snd).min?⟩

private theorem eulerAuditSlot_sound {gamma : Eval p} {g : ℝ} {index : Nat} {words : Array Float}
    {stage : Values (CartesianEuler.State (Eval p)) (n * n)}
    {exact : Values (CartesianEuler.State ℝ) (n * n)} {out : ArithmeticSlot}
    (gas : gamma.Fits g) (held : RelatedValues EulerCartesianFits stage exact)
    (accepted : eulerAuditSlot gamma index words stage = .ok out) :
    FrameSound (squareCellVolume n) words (packEulerCartesian exact) out.bounds ∧
      ∀ i, HasEulerCartesianMargins g (exact.get i) := by
  cases hm : auditEvery (fun (i : Fin (n * n)) => eulerMargins gamma index (stage.get i)) with
  | error problem => simp [eulerAuditSlot, hm, bind, Except.bind] at accepted
  | ok margins =>
    cases hb : checkedFrame (squareCellVolume n) index words (packEulerCartesian stage) with
    | error problem => simp [eulerAuditSlot, hm, hb, bind, Except.bind] at accepted
    | ok bounds =>
      simp [eulerAuditSlot, hm, hb, bind, Except.bind, pure, Except.pure] at accepted
      subst out
      refine ⟨checkedFrame_sound (by unfold squareCellVolume; positivity) (packEulerCartesian_fits held) hb, ?_⟩
      intro i
      obtain ⟨_, checked⟩ := auditEvery_sound hm i
      exact eulerMargins_sound gas (held i) checked

private def eulerCourants (h : 2 ≤ n) (method : CartesianEuler.Method) (g e t : Eval p)
    (observed : Values Json 3) (stages : Values (Values (CartesianEuler.State (Eval p)) (n * n)) 6) :
    Except ArithmeticRefusal (List ℚ) :=
  let grid := intervalGrid p h
  let topology := intervalTopology p n
  let seam := intervalSeam p h
  let model := intervalEulerCartesianModel g
  let quadrature := intervalRule p
  (List.finRange 3).mapM fun visit => do
    let index := inputSlots[visit]
    let stage := stages[index]
    let expected := observed[visit]
    unless eulerCartesianBranches grid topology seam method model e quadrature stage == expected do
      throw ⟨.numerical, "native-branch-mismatch", some index.val⟩
    let points ← (intervalEulerCartesianPoints grid topology seam method g e quadrature stage
      (some expected)).mapError ArithmeticRefusal.inherited
    checkCfls t index.val (eulerCartesianRates grid topology method model points)

private def diagnoseEulerCartesian (h : 2 ≤ n) (method : CartesianEuler.Method) (g e t : Eval p)
    (previous : Values (CartesianEuler.State (Eval p)) (n * n)) (observed : Values Json 3)
    (failure : Refusal) : ArithmeticRefusal :=
  let grid := intervalGrid p h
  let topology := intervalTopology p n
  let seam := intervalSeam p h
  let model := intervalEulerCartesianModel g
  let rule := intervalRule p
  let check (label : Fin 5) (state : Values (CartesianEuler.State (Eval p)) (n * n)) :
      Except ArithmeticRefusal (Values (CartesianEuler.State (Eval p)) (n * n)) := do
    let branch := some (observed.get (if label.val = 0 then 0 else if label.val = 1 then 1 else 2))
    match intervalEulerCartesianForward h method g e t state branch with
    | .ok next => return next
    | .error reason =>
      match reason with
      | .densityMargin | .pressureMargin =>
        let _ ← state.toArray.mapM (eulerMargins g label.val)
        let points ← (intervalEulerCartesianPoints grid topology seam method g e rule state branch).mapError
          ArithmeticRefusal.inherited
        for (left, right) in points.toArray do
          let _ ← left.toArray.mapM (eulerMargins g label.val)
          let _ ← right.toArray.mapM (eulerMargins g label.val)
      | .cfl =>
        let points ← (intervalEulerCartesianPoints grid topology seam method g e rule state branch).mapError
          ArithmeticRefusal.inherited
        let _ ← checkCfls t label.val (eulerCartesianRates grid topology method model points)
      | _ => pure ()
      throw { ArithmeticRefusal.inherited reason with slot := some label.val }
  match failure with
  | .densityMargin | .pressureMargin | .cfl =>
    match auditedStages check (fun _ a l b r => .ok (eulerCartesianBlend model a l b r)) previous with
    | .error diagnostic => diagnostic
    | .ok _ => ArithmeticRefusal.inherited failure
  | _ => ArithmeticRefusal.inherited failure

def checkEulerCartesian (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    (previous : Values (CartesianEuler.State (Eval p)) (n * n)) (obs : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Values (CartesianEuler.State (Eval p)) (n * n))) := do
  let dt ← (decode obs.timestep).mapError ArithmeticRefusal.interval
  unless 0 < dt && 1 < gamma do throw ⟨.invalid, "invalid-parameters", none⟩
  let g := constant p gamma
  let e := constant p epsilon
  let t := constant p dt
  let stages ←
    (intervalEulerCartesianStages h method g e t previous (some obs.branches)).mapError
      (diagnoseEulerCartesian h method g e t previous obs.branches)
  let cfl ← eulerCourants h method g e t obs.branches stages
  let slots ← auditEvery fun i => eulerAuditSlot g i.val obs.slots[i] stages[i]
  return ⟨dt, stages[5], slots, cfl.foldl max 0, none, none⟩

theorem checkEulerCartesian_sound (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {previous : Values (CartesianEuler.State (Eval p)) (n * n)}
    {reference : Values (CartesianEuler.State ℝ) (n * n)}
    (held : RelatedValues EulerCartesianFits previous reference) {obs : ObservedStep}
    {out : ArithmeticStep (Values (CartesianEuler.State (Eval p)) (n * n))}
    (accepted : checkEulerCartesian h method gamma epsilon previous obs = .ok out) :
    let exact := realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (out.dt : ℝ) reference
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧ RelatedValues EulerCartesianFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ slot, out.slots[i.val]? = some slot ∧
      FrameSound (squareCellVolume n) obs.slots[i] (packEulerCartesian exact[i]) slot.bounds ∧
      ∀ j, HasEulerCartesianMargins (gamma : ℝ) (exact[i].get j) := by
  cases hd : decode obs.timestep with
  | error problem => simp [checkEulerCartesian, hd, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases parameters : 0 < dt ∧ 1 < gamma
    · let g := constant p gamma
      let e := constant p epsilon
      let t := constant p dt
      cases hStages : intervalEulerCartesianStages h method g e t previous (some obs.branches) with
      | error problem =>
        simp [checkEulerCartesian, hd, parameters, g, e, t, hStages, Except.mapError, bind, Except.bind] at accepted
      | ok checked =>
        cases hCfl : eulerCourants h method g e t obs.branches checked with
        | error problem =>
          simp [checkEulerCartesian, hd, parameters, g, e, t, hStages, hCfl,
            Except.mapError, bind, Except.bind] at accepted
        | ok courants =>
          let checks := auditEvery fun i : Fin 6 => eulerAuditSlot g i.val obs.slots[i] checked[i]
          have result : (do
            let slots ← checks
            return (⟨dt, checked[5], slots, courants.foldl max 0, none, none⟩ :
              ArithmeticStep (Values (CartesianEuler.State (Eval p)) (n * n)))) = .ok out := by
            simpa [checkEulerCartesian, hd, parameters, g, e, t, hStages, hCfl, checks,
              Except.mapError, bind, Except.bind] using accepted
          cases hChecked : checks with
          | error problem => simp [hChecked, bind, Except.bind] at result
          | ok reports =>
            simp only [hChecked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
            subst out
            have fit := intervalEulerCartesianStages_sound h method (constant_fits p gamma)
              (constant_fits p epsilon) (constant_fits p dt) held hStages
            refine ⟨decode_sound hd, parameters.1, fit 5, ?_⟩
            intro i
            have audit := mapM_sound hChecked
            have before : i.val < (Array.ofFn fun j : Fin 6 =>
                eulerAuditSlot g j.val obs.slots[j] checked[j]).size := by simp
            have after : i.val < reports.size := audit.size_eq ▸ before
            refine ⟨reports[i.val], by simp [after], ?_⟩
            have good := audit.cell i.val before after
            simp only [id_eq, Array.getElem_ofFn] at good
            exact eulerAuditSlot_sound (constant_fits p gamma) (fit i) good
    · simp [checkEulerCartesian, hd, parameters, Except.mapError, bind, Except.bind, throw] at accepted

end CFDLean.Exec.FV.Contracts.LongHorizon

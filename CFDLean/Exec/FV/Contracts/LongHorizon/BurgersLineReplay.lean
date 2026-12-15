import CFDLean.Exec.E1.SharedInterval
import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.StepEvidence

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

/-- The legacy high-order routes used exact binary64 singletons for their
parameters. Retain them when available, with outward rounding for real inputs
that are not on the binary64 grid. -/
private def replayParameter (p : Nat) (q : ℚ) : Eval p :=
  match singleton q with
  | .ok point => ⟨.ok point⟩
  | .error _ => constant p q

private theorem replayParameter_fits (p : Nat) (q : ℚ) : (replayParameter p q).Fits (q : ℝ) := by
  cases h : singleton q with
  | ok point => simpa [replayParameter, h, Eval.Fits] using singleton_encloses q
  | error err => simpa [replayParameter, h] using constant_fits p q

private def stageParameter (method : CaseFile.Reconstruction) (p : Nat) (q : ℚ) : Eval p :=
  match method with
  | .firstOrder => constant p q
  | _ => replayParameter p q

/-- The arithmetic frame used by segmented replay, before F6 budgets are applied. -/
def burgersLineIntervalFrame {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon dt : ℚ)
    (native : HighOrderBinary64.Frame) (initial : Array (Eval p)) :
    Except HighOrderBinary64.StageFailure (HighOrderBinary64.IntervalFrame p) :=
  let parameter := stageParameter method p
  HighOrderBinary64.intervalStages
    (intervalForward method (parameter dx) (parameter epsilon) (parameter dt) native)
    (fun _ _ => .ok ()) initial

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
      (intervalForward method (stageParameter method p dx) (stageParameter method p epsilon)
        (stageParameter method p dt) native)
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
    exact HighOrderBinary64.muscl_stages_related (replayParameter_fits p dx) (replayParameter_fits p dt) held accepted i
  | weno word =>
    have checked : HighOrderBinary64.intervalStages
        (HighOrderBinary64.wenoIntervalFE (replayParameter p epsilon) (replayParameter p dx) (replayParameter p dt)
          initial.size (fun _ _ => .ok ())) (fun _ _ => .ok ()) initial = .ok out := by
      simpa only [intervalForward, stageParameter, shape] using accepted
    exact HighOrderBinary64.weno_stages_related (replayParameter_fits p epsilon) (replayParameter_fits p dx)
      (replayParameter_fits p dt) held checked i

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
  let states ← (burgersLineIntervalFrame config.reconstruction config.width config.epsilon dt
    observed.slots previous).mapError intervalFailure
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
        cases hStates : burgersLineIntervalFrame config.reconstruction config.width config.epsilon dt
            observed.slots previous with
        | error problem =>
          simp [BurgersLineReplay.check, hd, parameters, shape, hStates, Except.mapError,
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

open HighOrderBinary64 in
private theorem audit_preserves_interval_frame {p : Nat} {initial : IntervalState p}
    {fe : IntervalAction p} {after : StageAudit p} {frame : IntervalFrame p}
    (core : IntervalState p → IntervalState p)
    (feOK : ∀ label state result, fe label state = .ok result → result = core state)
    (accepted : intervalStages fe after initial = .ok frame) :
    ∀ i : Fin 6, frame[i] = (Multidimensional.stages core axpby initial)[i] := by
  let action (label : Fin 5) (proposal : Except Reason (IntervalState p)) :
      Except StageFailure (IntervalState p) :=
    (do
      let result ← proposal
      after label result
      return result).mapError fun reason => ⟨label.val + 1, reason⟩
  have succeeds {label proposal out} (good : action label proposal = .ok out) : proposal = .ok out := by
    cases proposal with
    | error err => simp [action, bind, Except.bind, Except.mapError] at good
    | ok state =>
      cases checked : after label state <;>
        simp [action, checked, bind, Except.bind, pure, Except.pure, Except.mapError] at good
      exact congrArg Except.ok good
  have auditFE {label input reference out} (related : input = reference)
      (ok : action label (fe label input) = .ok out) : out = core reference :=
    (feOK _ _ _ (succeeds ok)).trans (congrArg core related)
  have auditBlend {label a b : _} {left right x y out : IntervalState p}
      (hl : left = x) (hr : right = y)
      (ok : action label (.ok (axpby a left b right)) = .ok out) : out = axpby a x b y := by
    subst x y
    exact (Except.ok.inj (succeeds ok)).symm
  exact evaluateTableau_except_related (T := Unit) (U := Unit)
    (ssprk3Tableau (0 : Eval p)) (ssprk3Tableau (0 : Eval p))
    (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun label _ _ state => action label (fe label state)) (fun _ _ _ => core)
    (fun label a left b right => action label (.ok (axpby a left b right))) (fun _ => axpby)
    () () () () initial initial Eq rfl (by
      intro k hk _ _ _ related
      change k < 5 at hk
      have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases label with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, fun _ => auditFE (related 0)⟩
      · exact ⟨rfl, fun _ => auditFE (related 1)⟩
      · exact ⟨rfl, rfl, fun _ => auditBlend (related 0) (related 2)⟩
      · exact ⟨rfl, fun _ => auditFE (related 3)⟩
      · exact ⟨rfl, rfl, fun _ => auditBlend (related 0) (related 4)⟩)
    5 (Nat.le_refl 5) (Nat.le_refl 5) frame accepted

open HighOrderBinary64 in
private theorem common_muscl_frame {p : Nat} {width time : Eval p} {initial : IntervalState p}
    {before branches after : StageAudit p} {frame : IntervalFrame p}
    (accepted : intervalStages (musclIntervalFE width time before branches) after initial = .ok frame) :
    ∀ i : Fin 6, frame[i] = (Multidimensional.stages
      (E1.E1M.sharedLimiterStep .vanLeer width time) axpby initial)[i] := by
  apply audit_preserves_interval_frame _ _ accepted
  intro label input result ok
  cases hBefore : before label input with
  | error err => simp [musclIntervalFE, hBefore, bind, Except.bind] at ok
  | ok checked =>
    cases hAudit : audit .vanLeer input with
    | error err => simp [musclIntervalFE, hBefore, hAudit, bind, Except.bind, Except.mapError] at ok
    | ok checks =>
      cases hBranches : branches label input with
      | error err => simp [musclIntervalFE, hBefore, hAudit, hBranches, bind, Except.bind, Except.mapError] at ok
      | ok agreed =>
        simpa [musclIntervalFE, hBefore, hAudit, hBranches, bind, Except.bind, pure, Except.pure,
          Except.mapError, eq_comm] using ok

open HighOrderBinary64 in
private theorem common_weno_frame {p cells : Nat} {eps width time : Eval p} {initial : IntervalState p}
    {before after : StageAudit p} {frame : IntervalFrame p}
    (accepted : intervalStages (wenoIntervalFE eps width time cells before) after initial = .ok frame) :
    ∀ i : Fin 6, frame[i] = (Multidimensional.stages
      (CFDLean.Exec.FV1D.Compatibility.burgersWenoProfile eps time
        ((FV1D.MeshOption.uniform width).toWidths cells)) axpby initial)[i] := by
  apply audit_preserves_interval_frame _ _ accepted
  intro label input result ok
  cases hBefore : before label input with
  | error err => simp [wenoIntervalFE, hBefore, bind, Except.bind] at ok
  | ok checked => simpa [wenoIntervalFE, hBefore, bind, Except.bind, pure, Except.pure, eq_comm] using ok

open HighOrderBinary64 in
/-- On the historical method's working grid, accepting the same stage inputs
with both audit policies gives identical HO64 projections. F6's separate
sum and component budgets are not substituted for the historical statistic. -/
theorem burgersLineLegacyStageBounds_agree (cfg : Parameters) (step : ℚ)
    {initial : IntervalState cfg.method.workingPrecision} {native : Frame}
    {after : StageAudit cfg.method.workingPrecision} {legacy : EnclosedStages cfg step initial}
    {frame : IntervalFrame cfg.method.workingPrecision}
    (shape : native[0].size = initial.size)
    (operands : ∀ q ∈ [cfg.width, cfg.epsilon, step],
      ∃ point, singleton q = .ok point)
    (legacyOK : (match method : cfg.method with
      | .musclVanLeer => musclBackend cfg method
      | .wenoJS5 => wenoBackend cfg method) step initial native after = .ok legacy)
    (f6OK : let method : CaseFile.Reconstruction := match cfg.method with
      | .musclVanLeer => .muscl "van-leer"
      | .wenoJS5 => .weno cfg.epsilonWord
      burgersLineIntervalFrame method cfg.width cfg.epsilon step native initial = .ok frame) :
    ∀ i : Fin 6, frame[i] = legacy.frame[i] ∧
      boundSlot cfg.width cfg.budgets native[i] frame[i] =
        boundSlot cfg.width cfg.budgets native[i] legacy.frame[i] := by
  have parameter (q : ℚ) (member : q ∈ [cfg.width, cfg.epsilon, step]) :
      replayParameter cfg.method.workingPrecision q = ⟨singleton q⟩ := by
    obtain ⟨point, pointValue⟩ := operands q member
    simp [replayParameter, pointValue]
  have width := parameter cfg.width (by simp)
  have eps := parameter cfg.epsilon (by simp)
  have time := parameter step (by simp)
  intro i
  suffices same : frame[i] = legacy.frame[i] by exact ⟨same, congrArg _ same⟩
  rcases cfg with ⟨chosen, widthWord, epsilonWord, widthValue, epsilonValue,
    widthDecoded, epsilonDecoded, widthPositive, budgets⟩
  cases chosen with
  | musclVanLeer =>
    dsimp only at legacyOK f6OK width time
    have f6Frame := common_muscl_frame (by simpa only [burgersLineIntervalFrame, intervalForward, stageParameter, width, time] using f6OK) i
    unfold musclBackend at legacyOK
    dsimp only at legacyOK
    split at legacyOK
    · contradiction
    · rename_i old oldOK
      simp only [pure, Except.pure, Except.ok.injEq] at legacyOK
      subst legacy
      exact f6Frame.trans (common_muscl_frame oldOK i).symm
  | wenoJS5 =>
    dsimp only at legacyOK f6OK eps width time
    have f6Frame := common_weno_frame (by simpa only [burgersLineIntervalFrame, intervalForward, stageParameter, eps, width, time, shape] using f6OK) i
    unfold wenoBackend at legacyOK
    dsimp only at legacyOK
    split at legacyOK
    · contradiction
    · rename_i old oldOK
      simp only [pure, Except.pure, Except.ok.injEq] at legacyOK
      subst legacy
      -- The Euler action uses the same fixed cell count under the common shape gate.
      exact f6Frame.trans (common_weno_frame oldOK i).symm

end CFDLean.Exec.FV.Contracts.LongHorizon

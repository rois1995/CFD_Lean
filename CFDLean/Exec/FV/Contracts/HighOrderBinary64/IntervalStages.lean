import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Reference

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval FV1D.Compatibility
open CFDLean.Exec.Scalar (quarter threeQuarters third twoThirds)

inductive Reason where
  | interval (failure : Failure)
  | branchMismatch
  | certificateCfl
  deriving DecidableEq, Repr

structure StageFailure where
  slot : Nat
  reason : Reason
  deriving Repr

abbrev IntervalState (p : Nat) := Array (Eval p)
abbrev IntervalAction (p : Nat) := Fin 5 → IntervalState p → Except Reason (IntervalState p)

abbrev StageAudit (p : Nat) := Fin 5 → IntervalState p → Except Reason Unit

private def checkedAction {p : Nat} (after : StageAudit p) (label : Fin 5)
    (action : Except Reason (IntervalState p)) : Except StageFailure (IntervalState p) :=
  (do
    let state ← action
    after label state
    return state).mapError (fun reason => ⟨label.val + 1, reason⟩)

private theorem checkedAction_success {p : Nat} {after : StageAudit p} {label : Fin 5}
    {action : Except Reason (IntervalState p)} {out : IntervalState p}
    (h : checkedAction after label action = .ok out) : action = .ok out := by
  cases action with
  | error e => simp [checkedAction, bind, Except.bind, Except.mapError] at h
  | ok state =>
    cases hstate : after label state <;>
      simp [checkedAction, hstate, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    exact congrArg Except.ok h

private def checkedBlend {p : Nat} (after : StageAudit p) (label : Fin 5) (a : Eval p) (x : IntervalState p)
    (b : Eval p) (y : IntervalState p) : Except StageFailure (IntervalState p) :=
  checkedAction after label (.ok (axpby a x b y))

/-- Evaluate the five ordered instructions, refusing at the first failing output slot. -/
def intervalStages {p : Nat} (fe : IntervalAction p) (after : StageAudit p) (initial : IntervalState p) :
    Except StageFailure (_root_.Vector (IntervalState p) 6) :=
  runTableau.evaluate (ssprk3Tableau (0 : Eval p)) (T := Unit)
    (fun _ _ _ => ()) (fun label _ _ state => checkedAction after label (fe label state))
    (checkedBlend after) () () initial 5 (Nat.le_refl 5)

/-- Any successful related Euler action transports all five outputs of the existing tableau. -/
theorem intervalStages_cover {p : Nat} {method : Method} {epsilon width dt : ℝ}
    {fe : IntervalAction p} {after : StageAudit p} {initial : IntervalState p} {real : Array ℝ}
    {out : _root_.Vector (IntervalState p) 6}
    (hInitial : EvalArray initial real)
    (hFE : ∀ {label input reference result}, EvalArray input reference → fe label input = .ok result →
      EvalArray result (method.forward epsilon width dt real.size reference))
    (success : intervalStages fe after initial = .ok out) (slot : Fin 6) :
    EvalArray out[slot] (stages method epsilon width dt real)[slot] := by
  have hQuarter : (quarter : Eval p).Fits (quarter : ℝ) := by
    change (Eval.mk (p := p) (round p (1/4) (1/4))).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/4)
  have hThreeQuarters : (threeQuarters : Eval p).Fits (threeQuarters : ℝ) := by
    change (Eval.mk (p := p) (round p (3/4) (3/4))).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (3/4)
  have hThird : (third : Eval p).Fits (third : ℝ) := by
    change (Eval.mk (p := p) (round p (1/3) (1/3))).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/3)
  have hTwoThirds : (twoThirds : Eval p).Fits (twoThirds : ℝ) := by
    change (Eval.mk (p := p) (round p (2/3) (2/3))).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (2/3)
  have hBlend {label a b c d left right x y result}
      (ha : Eval.Fits (p := p) a c) (hb : Eval.Fits (p := p) b d)
      (hx : EvalArray left x) (hy : EvalArray right y)
      (ok : checkedBlend after label a left b right = .ok result) :
      EvalArray result (axpby c x d y) := by
    cases checkedAction_success ok
    exact intervalBlend_related ha hb hx hy
  exact evaluateTableau_except_related (T := Unit) (U := Unit)
    (ssprk3Tableau (0 : Eval p)) (ssprk3Tableau (@Zero.zero ℝ Scalar.toZero))
    (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun label _ _ state => checkedAction after label (fe label state))
    (fun _ _ _ => method.forward epsilon width dt real.size)
    (checkedBlend after) (fun _ => axpby) () () () () initial real EvalArray hInitial (by
      intro k hl _ _ _ slots
      change k < 5 at hl
      have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases label with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, fun _ ok => hFE (slots 0) (checkedAction_success ok)⟩
      · exact ⟨rfl, fun _ ok => hFE (slots 1) (checkedAction_success ok)⟩
      · exact ⟨rfl, rfl, fun _ => hBlend hThreeQuarters hQuarter (slots 0) (slots 2)⟩
      · exact ⟨rfl, fun _ ok => hFE (slots 3) (checkedAction_success ok)⟩
      · exact ⟨rfl, rfl, fun _ => hBlend hThird hTwoThirds (slots 0) (slots 4)⟩)
    5 (Nat.le_refl 5) (Nat.le_refl 5) out success slot

/-- van Leer uses the existing per-owner sign audit and shared uniform FE step. -/
def musclIntervalFE {p : Nat} (width dt : Eval p)
    (before branches : StageAudit p) : IntervalAction p :=
  fun label state => do
    before label state
    let _ ← (audit .vanLeer state).mapError .interval
    branches label state
    return E1.E1M.sharedLimiterStep .vanLeer width dt state

theorem muscl_stages_related {p : Nat} {dx dt : Eval p} {epsilon width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before branches after : StageAudit p}
    (hWidth : dx.Fits width) (hStep : dt.Fits step) (hInitial : EvalArray initial real)
    (success : intervalStages (musclIntervalFE dx dt before branches) after initial = .ok out) (slot : Fin 6) :
    EvalArray out[slot] (stages .musclVanLeer epsilon width step real)[slot] := by
  apply intervalStages_cover hInitial _ success slot
  intro label input reference result hInput hResult
  cases hBefore : before label input with
  | error e => simp [musclIntervalFE, hBefore, bind, Except.bind] at hResult
  | ok checked =>
    cases hAudit : audit .vanLeer input with
    | error e => simp [musclIntervalFE, hBefore, hAudit, bind, Except.bind, Except.mapError] at hResult
    | ok checks =>
      cases hBranches : branches label input with
      | error e => simp [musclIntervalFE, hBefore, hAudit, hBranches, bind, Except.bind, Except.mapError] at hResult
      | ok agreed =>
        have hRelated := auditedMusclFE_related hWidth hStep hInput hAudit
        simp only [musclIntervalFE, hBefore, hAudit, hBranches, bind, Except.bind, pure, Except.pure,
          Except.mapError, Except.ok.injEq] at hResult
        cases hResult
        simpa only [Method.forward, E1.E1M.sharedLimiterStep_eq, limiterEulerStepArray_eqGeneric] using
          hRelated

/-- A collected MUSCL slot gives actual dyadic containment, including at the final prefix. -/
theorem muscl_stage_cover {p : Nat} {dx dt : Eval p} {epsilon width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before branches after : StageAudit p} {box : Array E1.Interval.Dyadic}
    (hWidth : dx.Fits width) (hStep : dt.Fits step) (hInitial : EvalArray initial real)
    (success : intervalStages (musclIntervalFE dx dt before branches) after initial = .ok out)
    (slot : Fin 6) (collected : collect out[slot] = .ok box) :
    Enclosed box (stages .musclVanLeer epsilon width step real)[slot] :=
  collect_sound (muscl_stages_related hWidth hStep hInitial success slot) collected

end CFDLean.Exec.FV.Contracts.HighOrderBinary64

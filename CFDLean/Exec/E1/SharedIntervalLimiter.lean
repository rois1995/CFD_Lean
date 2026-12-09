import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.E1.SharedLimiter
import CFDLean.Exec.E1.BurgersIntervalRelation

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV1D.Compatibility
open CFDLean.Exec.FV1D (TimeIntegrator burgersStep burgersStep_dispatch)
open CFDLean.Exec.Scalar

def sharedMusclStep {σ : Type} [Scalar σ] [ScalarSign σ] (L : Limiter)
    (method : TimeIntegrator) (dx dt : σ) (u : Array σ) : Array σ :=
  runLegacySchedule method (E1M.sharedLimiterStep L dx dt) axpby u

private def limiterTableau {α : Type} [Scalar α] : TimeIntegrator → ShuOsherTableau α
  | .forwardEuler => feTableau
  | .ssprk2 => ssprk2Tableau (0 : α)
  | .ssprk3 => ssprk3Tableau (0 : α)

private def auditedMusclFE {p : Nat} (L : Limiter) (dx dt : Eval p)
    (u : Array (Eval p)) : Except Failure (Array (Eval p)) := do
  let _ ← audit L u
  return E1M.sharedLimiterStep L dx dt u

def directAuditedMusclStep {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : Except Failure (Array (Eval p)) :=
  runTableau (limiterTableau method) (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => auditedMusclFE L dx dt)
    (fun _ a v b w => pure (axpby a v b w)) () () u

def sharedAuditedStep {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : Except Failure (Array (Eval p)) :=
  directAuditedMusclStep L method dx dt u

theorem sharedMusclStep_eq {σ : Type} [Scalar σ] [ScalarSign σ] [∀ n, OfNat σ n]
    (L : Limiter) (method : TimeIntegrator) (dx dt : σ) (u : Array σ) :
    sharedMusclStep L method dx dt u = burgersStep (.muscl L) method (.uniform dx) dt u := by
  have fe : E1M.sharedLimiterStep L dx dt = limiterEulerStepArray L dx dt :=
    funext (E1M.sharedLimiterStep_eq L dx dt)
  rw [burgersStep_dispatch]
  cases method <;>
    simp only [sharedMusclStep, runLegacySchedule, runAutonomous_fe, fe,
      limiterSsprk2StepArray_eqTableau, limiterSsprk3StepArray_eqTableau]

theorem directAuditedMusclStep_eq {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : directAuditedMusclStep L method dx dt u = auditedStep L method dx dt u := by
  have fe : E1M.sharedLimiterStep L dx dt = limiterEulerStepArray L dx dt :=
    funext (E1M.sharedLimiterStep_eq L dx dt)
  let stage (v : Array (Eval p)) : Except Failure (Array (Eval p)) := do
    let _ ← audit L v
    return limiterEulerStepArray L dx dt v
  unfold directAuditedMusclStep auditedMusclFE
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

theorem sharedAuditedStep_eq {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : sharedAuditedStep L method dx dt u = auditedStep L method dx dt u :=
  directAuditedMusclStep_eq L method dx dt u

private theorem limitedCellFits {p : Nat} {u : Array (Eval p)} {v : Array ℝ}
    (h : EvalArray u v) (i : Fin u.size) (j : Fin v.size) (same : i.val = j.val) :
    u[i].Fits v[j] := by
  have hj : i.val < v.size := same ▸ j.isLt
  simpa only [Fin.getElem_fin, same] using h.cell i.val i.isLt hj

theorem auditedMusclFE_related {p : Nat} {L : Limiter} {dx dt : Eval p} {x t : ℝ}
    {u : Array (Eval p)} {v : Array ℝ} {checks : Array Unit}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v) (done : audit L u = .ok checks) :
    EvalArray (E1M.sharedLimiterStep L dx dt u) (E1M.sharedLimiterStep L x t v) := by
  rw [E1M.sharedLimiterStep_eq, E1M.sharedLimiterStep_eq,
    limiterEulerStepArray_eqGeneric, limiterEulerStepArray_eqGeneric]
  refine ⟨by simpa [uniformBurgersMUSCL] using h.size_eq, ?_⟩
  intro i hi hj
  simp only [uniformBurgersMUSCL, Array.size_ofFn, Array.getElem_ofFn] at hi hj ⊢
  refine periodicBurgersReconstruction_related h.size_eq dx dt x t (fun j => u[j])
    (fun j => v[j]) hdx hdt _ _ _ _
    (fun j => h.cell j.val j.isLt (Fin.cast h.size_eq j).isLt) ?_ ⟨i, hi⟩
  intro j side
  let k := Fin.cast h.size_eq j
  have center := limitedCellFits h j k rfl
  have prev := limitedCellFits h (prevIdx j) (prevIdx k) (by simp [prevIdx, k, h.size_eq])
  have next := limitedCellFits h (nextIdx j) (nextIdx k) (by simp [nextIdx, k, h.size_eq])
  have backward := Eval.fitsSub center prev
  have forward := Eval.fitsSub next center
  have slope := limiterSlope_fits (L := L) backward forward
    (fun guarded => audit_guard_agrees guarded done j backward forward)
  have twoFits : (two : Eval p).Fits (two : ℝ) := by
    change (Eval.mk (p := p) (round p 2 2)).Fits (2 : ℝ)
    simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 2
  cases side
  · exact Eval.fitsSub center (Eval.fitsDiv slope twoFits)
  · exact Eval.fitsAdd center (Eval.fitsDiv slope twoFits)

theorem directAuditedMusclStep_fits {p : Nat} {L : Limiter} {method : TimeIntegrator}
    {dx dt : Eval p} {x t : ℝ} {u out : Array (Eval p)} {v : Array ℝ}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : directAuditedMusclStep L method dx dt u = .ok out) :
    EvalArray out (sharedMusclStep L method x t v) := by
  let left : ShuOsherTableau (Eval p) := limiterTableau method
  let right : ShuOsherTableau ℝ := limiterTableau method
  let fe := auditedMusclFE L dx dt
  let refFE := E1M.sharedLimiterStep L x t
  let blendE (a : Eval p) (x : Array (Eval p)) (b : Eval p) (y : Array (Eval p)) :=
    (Except.ok (axpby a x b y) : Except Failure (Array (Eval p)))
  have feFits {xs zs : Array (Eval p)} {ys : Array ℝ} (input : EvalArray xs ys)
      (ok : fe xs = .ok zs) : EvalArray zs (refFE ys) := by
    cases checked : audit L xs with
    | error err => simp [fe, auditedMusclFE, bind, Except.bind, checked] at ok
    | ok checks =>
      simp only [fe, auditedMusclFE, bind, Except.bind, checked, pure, Except.pure,
        Except.ok.injEq] at ok
      cases ok
      exact auditedMusclFE_related hdx hdt input checked
  have blendFits {a b : Eval p} {c d : ℝ} {xs ys zs : Array (Eval p)} {vs ws : Array ℝ}
      (ha : a.Fits c) (hb : b.Fits d) (hx : EvalArray xs vs) (hy : EvalArray ys ws)
      (ok : blendE a xs b ys = .ok zs) : EvalArray zs (axpby c vs d ws) := by
    change Except.ok (axpby a xs b ys) = Except.ok zs at ok
    cases ok
    exact intervalBlend_related ha hb hx hy
  have hhalf : (half : Eval p).Fits (half : ℝ) := by
    change (Eval.mk (p := p) (round p (1/2) (1/2))).Fits (1/2 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/2)
  have hquarter : (quarter : Eval p).Fits (quarter : ℝ) := by
    change (Eval.mk (p := p) (round p (1/4) (1/4))).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/4)
  have hthree : (threeQuarters : Eval p).Fits (threeQuarters : ℝ) := by
    change (Eval.mk (p := p) (round p (3/4) (3/4))).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (3/4)
  have hthird : (third : Eval p).Fits (third : ℝ) := by
    change (Eval.mk (p := p) (round p (1/3) (1/3))).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/3)
  have htwo : (twoThirds : Eval p).Fits (twoThirds : ℝ) := by
    change (Eval.mk (p := p) (round p (2/3) (2/3))).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (2/3)
  let eval := runTableau.evaluate left (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => fe)
    (fun _ => blendE) () () u left.count (Nat.le_refl _)
  change eval.bind (fun vals => .ok vals[left.output]) = .ok out at success
  cases checked : eval with
  | error err => simp only [checked, Except.bind] at success; cases success
  | ok vals =>
    simp only [checked, Except.bind, Except.ok.injEq] at success
    subst out
    have length : left.count = right.count := by cases method <;> rfl
    have related := evaluateTableau_except_related (T := Unit) (U := Unit)
      left right (fun _ _ _ => ()) (fun _ _ _ => ())
      (fun _ _ _ => fe) (fun _ _ _ => refFE) (fun _ => blendE) (fun _ => axpby)
      () () () () u v EvalArray h (by
        intro k hl _ xs ys slots
        cases method
        · change k < 1 at hl
          have : k = 0 := by omega
          subst k
          exact ⟨rfl, fun _ => feFits (slots 0)⟩
        · change k < 3 at hl
          have label : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases label with rfl | rfl | rfl
          · exact ⟨rfl, fun _ => feFits (slots 0)⟩
          · exact ⟨rfl, fun _ => feFits (slots 1)⟩
          · exact ⟨rfl, rfl, fun _ => blendFits hhalf hhalf (slots 0) (slots 2)⟩
        · change k < 5 at hl
          have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases label with rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, fun _ => feFits (slots 0)⟩
          · exact ⟨rfl, fun _ => feFits (slots 1)⟩
          · exact ⟨rfl, rfl, fun _ => blendFits hthree hquarter (slots 0) (slots 2)⟩
          · exact ⟨rfl, fun _ => feFits (slots 3)⟩
          · exact ⟨rfl, rfl, fun _ => blendFits hthird htwo (slots 0) (slots 4)⟩)
      left.count (Nat.le_refl _) (Nat.le_of_eq length) vals checked left.output
    cases method <;> exact related

theorem sharedAuditedStep_fits {p : Nat} {L : Limiter} {method : TimeIntegrator}
    {dx dt : Eval p} {x t : ℝ} {u out : Array (Eval p)} {v : Array ℝ}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : sharedAuditedStep L method dx dt u = .ok out) :
    EvalArray out (sharedMusclStep L method x t v) :=
  directAuditedMusclStep_fits hdx hdt h success

def directMusclAdapter (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) : Adapter where
  native := sharedMusclStep L method dx
  enclose := fun dt box => do
    let xBox ← singleton x
    let tBox ← singleton dt
    let out ← directAuditedMusclStep L method (Eval.mk (p := musclPrecision) (.ok xBox)) (Eval.mk (.ok tBox))
      (box.map (fun d => Eval.mk (.ok d)))
    collect out

noncomputable def sharedMusclExact (L : Limiter) (method : TimeIntegrator) (dx dt : ℚ)
    (u : Array ℝ) : Array ℝ :=
  sharedMusclStep L method (dx : ℝ) (dt : ℝ) u

private def directMusclCoefficientWordsOK : TimeIntegrator → Bool
  | .forwardEuler => true
  | .ssprk2 => (half : Float).toBits == 0x3fe0000000000000
  | .ssprk3 => E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords

def checkDirectMuscl (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  -- Mirror the pinned coefficient and width checks in IntervalLimiter.lean.
  let checked : Except Rejection ℚ := match decode dx with
    | .error e => .error ⟨e, 0⟩
    | .ok x =>
      if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
      else if directMusclCoefficientWordsOK method then .ok x
      else .error ⟨.wordBinding, 0⟩
  let x ← checked
  check (directMusclAdapter L method dx x) musclPrecision count limits initial steps

theorem directMusclAdapter_eq (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) :
    directMusclAdapter L method dx x = musclAdapter L method dx x := by
  have native : sharedMusclStep L method dx = burgersStep (.muscl L) method (.uniform dx) :=
    funext fun dt => funext (sharedMusclStep_eq L method dx dt)
  unfold directMusclAdapter
  simp only [native, directAuditedMusclStep_eq]
  rfl

def sharedMusclAdapter (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) : Adapter :=
  directMusclAdapter L method dx x

def checkSharedMuscl (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) :=
  checkDirectMuscl L method count limits dx initial steps

theorem sharedMusclAdapter_eq (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) :
    sharedMusclAdapter L method dx x = musclAdapter L method dx x :=
  directMusclAdapter_eq L method dx x

theorem sharedMusclExact_eq (L : Limiter) (method : TimeIntegrator) (x : ℚ) :
    sharedMusclExact L method x = musclExact L method x :=
  funext fun dt => funext (sharedMusclStep_eq L method (x : ℝ) (dt : ℝ))

theorem checkDirectMuscl_eq (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) :
    checkDirectMuscl L method count limits dx initial steps = checkMuscl L method count limits dx initial steps := by
  unfold checkDirectMuscl checkMuscl
  simp only [directMusclAdapter_eq]
  rfl

theorem checkSharedMuscl_eq (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) :
    checkSharedMuscl L method count limits dx initial steps = checkMuscl L method count limits dx initial steps :=
  checkDirectMuscl_eq L method count limits dx initial steps

theorem directMusclAdapter_sound (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) :
    AdapterSound (directMusclAdapter L method dx x) (sharedMusclExact L method x) := by
  intro dt box state next contained success
  unfold directMusclAdapter at success
  cases hdx : singleton x with
  | error e => simp [hdx, bind, Except.bind] at success
  | ok dxBox =>
    cases hdt : singleton dt with
    | error e => simp [hdx, hdt, bind, Except.bind] at success
    | ok dtBox =>
      simp only [hdx, hdt, bind, Except.bind] at success
      have hx := singleton_encloses x
      have ht := singleton_encloses dt
      rw [hdx] at hx
      rw [hdt] at ht
      have hs : EvalArray (box.map (fun i => Eval.mk (p := musclPrecision) (.ok i))) state :=
        ⟨by simpa using contained.size_eq, fun i h₁ h₂ => by
          simpa [Eval.Fits, Encloses] using contained.cell i (by simpa using h₁) h₂⟩
      cases hstage : directAuditedMusclStep L method (Eval.mk (p := musclPrecision) (.ok dxBox))
          (Eval.mk (.ok dtBox)) (box.map (fun i => Eval.mk (.ok i))) with
      | error e => simp [hstage] at success
      | ok values =>
        exact collect_sound (directAuditedMusclStep_fits hx ht hs hstage) (by simpa [hstage] using success)

theorem checkDirectMuscl_sound {L : Limiter} {method : TimeIntegrator} {count : Nat} {limits : Limits}
    {dx : Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkDirectMuscl L method count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (directMusclAdapter L method dx x) (sharedMusclExact L method x) limits initial exactInitial
          box steps.toList rest := by
  unfold checkDirectMuscl at accepted
  cases hdx : decode dx with
  | error e => simp [hdx, bind, Except.bind] at accepted
  | ok x =>
    by_cases nonpositive : x ≤ 0
    · simp [hdx, nonpositive, bind, Except.bind] at accepted
    by_cases words : directMusclCoefficientWordsOK method = true
    · simp [hdx, nonpositive, words, bind, Except.bind] at accepted
      exact ⟨x, decode_sound hdx, lt_of_not_ge nonpositive,
        check_sound (directMusclAdapter_sound L method dx x) accepted⟩
    · simp [hdx, nonpositive, words, bind, Except.bind] at accepted

theorem checkSharedMuscl_sound {L : Limiter} {method : TimeIntegrator} {count : Nat} {limits : Limits}
    {dx : Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkSharedMuscl L method count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (sharedMusclAdapter L method dx x) (sharedMusclExact L method x) limits initial exactInitial
          box steps.toList rest :=
  checkDirectMuscl_sound accepted

end CFDLean.Exec.E1.Interval

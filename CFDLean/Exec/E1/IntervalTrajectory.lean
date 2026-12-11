import CFDLean.Exec.E1.BurgersIntervalRelation
import CFDLean.Exec.E1.Propagation
import CFDLean.Exec.E1.SSPRK3Checker

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec

variable {α β ε : Type*} {exactStep : ℚ → Array ℝ → Array ℝ}

structure Step where
  dt : Float
  output : Array Float
  deriving Inhabited

structure Limits where
  width : ℚ
  error : ℚ

structure Summary where
  width : ℚ
  error : ℚ
  deriving DecidableEq, Repr

structure Rejection where
  reason : Failure
  step : Nat
  deriving Repr

def decode (word : Float) : Except Failure ℚ :=
  match E1.value word with
  | some q => .ok q
  | none => .error .nonfinite

theorem decode_sound {word : Float} {q : ℚ} (h : decode word = .ok q) : E1.value word = some q := by
  unfold decode at h
  split at h <;> simp_all

def cellBound (w : ℚ) (i : Dyadic) : ℚ := max |w-i.lo| |w-i.hi|

theorem cell_error_le {i : Dyadic} {v : ℝ} {w : ℚ} (h : i.Contains v) :
    |(w : ℝ) - v| ≤ (cellBound w i : ℝ) := by
  simp only [cellBound, Rat.cast_max, Rat.cast_abs, Rat.cast_sub]
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (sub_le_sub_left h.2 _))
  · exact (sub_le_sub_left h.1 _).trans ((le_abs_self _).trans (le_max_left _ _))

private def summarize (words : Array ℚ) (box : Array Dyadic) : Summary :=
  ⟨(box.toList.map (fun i => i.hi-i.lo)).foldl max 0,
    (words.toList.zipWith cellBound box.toList).foldl max 0⟩

private theorem le_foldMax {values : List ℚ} {q : ℚ} (h : q ∈ values) (m : ℚ) :
    q ≤ values.foldl max m := by
  induction values generalizing m with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have hacc : ∀ (l : List ℚ) (a : ℚ), a ≤ l.foldl max a := by
        intro l
        induction l with
        | nil => intro a; exact le_rfl
        | cons z zs hz =>
          intro a
          exact (le_max_left a z).trans (hz (max a z))
      exact (le_max_right m q).trans (hacc xs _)
    · exact ih h _

private theorem summarize_cell (words : Array ℚ) (box : Array Dyadic) (i : Nat)
    (hw : i < words.size) (hi : i < box.size) :
    box[i].hi - box[i].lo ≤ (summarize words box).width ∧
    cellBound words[i] box[i] ≤ (summarize words box).error := by
  constructor
  · apply le_foldMax
    exact List.mem_map.mpr ⟨box[i], List.getElem_mem (l := box.toList) (by simpa using hi), rfl⟩
  · apply le_foldMax
    let l := List.zipWith cellBound words.toList box.toList
    have h : i < l.length := by simpa [l, Nat.lt_min] using And.intro hw hi
    have hm := List.getElem_mem (l := l) h
    simpa [l, List.getElem_zipWith] using hm

/-- This interface lets one trace checker bind different native and real transitions. -/
structure Adapter where
  native : Float → Array Float → Array Float
  enclose : ℚ → Array Dyadic → Except Failure (Array Dyadic)
/-- The noncomputable reference is used only by the proof of the executable adapter. -/
def AdapterSound (a : Adapter) (exactStep : ℚ → Array ℝ → Array ℝ) : Prop :=
  ∀ {dt box state next}, Enclosed box state → a.enclose dt box = .ok next →
    Enclosed next (exactStep dt state)

private def ensure (condition : Prop) [Decidable condition] (reason : ε) : Except ε Unit :=
  if condition then .ok () else .error reason

private theorem ok_bind {value : α} {next : α → Except ε β} :
    (Except.ok value).bind next = next value := rfl

private theorem error_bind {reason : ε} {next : α → Except ε β} :
    (Except.error reason).bind next = .error reason := rfl

private theorem ensure_bind_ok {condition : Prop} [Decidable condition] {reason : ε}
    {next : Unit → Except ε α} {out : α} :
    (ensure condition reason).bind next = .ok out ↔ condition ∧ next () = .ok out := by
  by_cases h : condition <;> simp [ensure, h, Except.bind]

private def checkStep (a : Adapter) (limits : Limits) (old : Array Float) (box : Array Dyadic)
    (step : Step) : Except Failure ((ℚ × Array ℚ × Array Dyadic) × Summary) := do
  let t ← decode step.dt
  ensure (0 ≤ t) .invalidParameters
  ensure (step.output.size = old.size) .shape
  let words ← step.output.mapM decode
  ensure (step.output.map Float.toBits = (a.native step.dt old).map Float.toBits) .wordBinding
  let next ← a.enclose t box
  ensure (next.size = words.size) .shape
  let report := summarize words next
  ensure (report.width ≤ limits.width) .widthBudget
  ensure (report.error ≤ limits.error) .errorBudget
  return ((t, words, next), report)

private def loop (a : Adapter) (limits : Limits) (stepIndex : Nat) (old : Array Float)
    (box : Array Dyadic) : List Step → Except Rejection (List Summary)
  | [] => .ok []
  | step :: steps =>
    match checkStep a limits old box step with
    | .error e => .error ⟨e, stepIndex⟩
    | .ok ((_, _, next), result) =>
      (loop a limits (stepIndex+1) step.output next steps).map (result :: ·)

private def boundedBudget (b : ℚ) : Prop :=
  0 ≤ b ∧ b.num.natAbs < 2 ^ (2048 : Nat) ∧ b.den < 2 ^ (2048 : Nat)

private instance (b : ℚ) : Decidable (boundedBudget b) := by unfold boundedBudget; infer_instance

/-- Check the complete recorded trace. A rejected trace carries only its first failure and step number. -/
def check (a : Adapter) (p count : Nat) (limits : Limits) (initial : Array Float) (steps : Array Step) :
    Except Rejection (List Summary) := do
  ensure (steps.size = count) (Rejection.mk .shape 0)
  ensure (16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ initial.size ≤ 4096 ∧
    0 < count ∧ count ≤ 256 ∧ initial.size * count ≤ 262144) (Rejection.mk .resourceLimit 0)
  ensure (boundedBudget limits.width ∧ boundedBudget limits.error) (Rejection.mk .invalidParameters 0)
  match initial.mapM (fun w => (decode w).bind singleton) with
  | .error e => .error ⟨e, 0⟩
  | .ok box => (loop a limits 1 initial box steps.toList).map (⟨0, 0⟩ :: ·)

inductive TraceFirstFailure (a : Adapter) (limits : Limits) :
    Nat → Array Float → Array Dyadic → List Step → Rejection → Prop where
  | here {k old box step tail reason}
      (failed : checkStep a limits old box step = .error reason) :
      TraceFirstFailure a limits k old box (step :: tail) ⟨reason, k⟩
  | later {k old box step tail dt words next report r}
      (passed : checkStep a limits old box step = .ok ((dt, words, next), report))
      (rest : TraceFirstFailure a limits (k + 1) step.output next tail r) :
      TraceFirstFailure a limits k old box (step :: tail) r

def TraceFirstRejection (a : Adapter) (p count : Nat) (limits : Limits)
    (initial : Array Float) (steps : Array Step) (r : Rejection) : Prop :=
  if steps.size ≠ count then r = ⟨.shape, 0⟩
  else if ¬ (16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ initial.size ≤ 4096 ∧
      0 < count ∧ count ≤ 256 ∧ initial.size * count ≤ 262144) then
    r = ⟨.resourceLimit, 0⟩
  else if ¬ (boundedBudget limits.width ∧ boundedBudget limits.error) then
    r = ⟨.invalidParameters, 0⟩
  else match initial.mapM (fun w => (decode w).bind singleton) with
    | .error e => r = ⟨e, 0⟩
    | .ok box => TraceFirstFailure a limits 1 initial box steps.toList r

private theorem loop_firstFailure_iff {a : Adapter} {limits : Limits} {k : Nat}
    {old : Array Float} {box : Array Dyadic} {steps : List Step} {r : Rejection} :
    loop a limits k old box steps = .error r ↔ TraceFirstFailure a limits k old box steps r := by
  induction steps generalizing k old box with
  | nil =>
    constructor
    · simp [loop]
    · intro h
      cases h
  | cons step tail ih =>
    cases hstep : checkStep a limits old box step with
    | error e =>
      constructor
      · intro h
        have hr : r = ⟨e, k⟩ := by simpa [loop, hstep, eq_comm] using h
        rw [hr]
        exact .here hstep
      · intro h
        cases h with
        | here failed =>
          rw [hstep] at failed
          cases failed
          simp [loop, hstep]
        | later passed _ =>
          simp [hstep] at passed
    | ok data =>
      obtain ⟨⟨dt, words, next⟩, report⟩ := data
      constructor
      · intro h
        have recur : loop a limits (k+1) step.output next tail = .error r := by
          simp only [loop, hstep] at h
          cases hr : loop a limits (k+1) step.output next tail <;> simp_all [Except.map]
        exact .later hstep (ih.mp recur)
      · intro h
        cases h with
        | here failed => simp [hstep] at failed
        | later passed rest =>
          rw [hstep] at passed
          cases passed
          simp [loop, hstep, ih.mpr rest, Except.map]


theorem check_firstRejection_iff {a : Adapter} {p count : Nat} {limits : Limits}
    {initial : Array Float} {steps : Array Step} {r : Rejection} :
    check a p count limits initial steps = .error r ↔
      TraceFirstRejection a p count limits initial steps r := by
  unfold check TraceFirstRejection
  by_cases shape : steps.size = count
  · have notShapeFailure : ¬ (steps.size ≠ count) := fun fail => fail shape
    by_cases size : 16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ initial.size ≤ 4096 ∧
        0 < count ∧ count ≤ 256 ∧ initial.size * count ≤ 262144
    · by_cases budget : boundedBudget limits.width ∧ boundedBudget limits.error
      · simp only [ensure, ite_eq_left shape, ite_eq_left size, ite_eq_left budget,
          ite_eq_right notShapeFailure, ite_eq_right (not_not_intro size),
          ite_eq_right (not_not_intro budget), bind, ok_bind]
        cases initial.mapM (fun w => (decode w).bind singleton) with
        | error e =>
          change Except.error ⟨e, 0⟩ = Except.error r ↔ r = ⟨e, 0⟩
          simp [eq_comm]
        | ok box =>
          change (loop a limits 1 initial box steps.toList).map (⟨0, 0⟩ :: ·) = .error r ↔
            TraceFirstFailure a limits 1 initial box steps.toList r
          rw [← loop_firstFailure_iff]
          cases loop a limits 1 initial box steps.toList <;> simp [Except.map]
      · simp only [ensure, ite_eq_left shape, ite_eq_left size, ite_eq_right budget,
          ite_eq_right notShapeFailure, ite_eq_right (not_not_intro size),
          ite_eq_left budget, bind, ok_bind, error_bind, Except.error.injEq]
        exact eq_comm
    · simp only [ensure, ite_eq_left shape, ite_eq_right size, ite_eq_right notShapeFailure,
        ite_eq_left size, bind, ok_bind, error_bind, Except.error.injEq]
      exact eq_comm
  · simp only [ensure, ite_eq_right shape, ite_eq_left shape, bind, error_bind, Except.error.injEq]
    exact eq_comm

private theorem TraceFirstFailure.step_ge {a : Adapter} {limits : Limits} {k : Nat}
    {old : Array Float} {box : Array Dyadic} {steps : List Step} {r : Rejection}
    (failure : TraceFirstFailure a limits k old box steps r) : k ≤ r.step := by
  induction failure with
  | here => exact Nat.le_refl _
  | later _ _ ih => omega

private theorem TraceFirstFailure.replaceSuffix {a : Adapter} {limits : Limits} {k : Nat}
    {old : Array Float} {box : Array Dyadic} {steps : List Step} {r : Rejection}
    (failure : TraceFirstFailure a limits k old box steps r) {replacement : List Step}
    (same : replacement.take (r.step + 1 - k) = steps.take (r.step + 1 - k)) :
    TraceFirstFailure a limits k old box replacement r := by
  induction failure generalizing replacement with
  | @here k old box step tail reason failed =>
    have n : k + 1 - k = 1 := by omega
    cases replacement with
    | nil => simp [n] at same
    | cons val rest =>
      have eq : val = step := by simpa [n] using same
      cases eq
      exact .here failed
  | @later k old box step tail dt words next report r passed failure ih =>
    have ge := failure.step_ge
    have n : r.step + 1 - k = (r.step + 1 - (k + 1)) + 1 := by omega
    cases replacement with
    | nil => simp [n] at same
    | cons val rest =>
      simp only [n, List.take_succ_cons, List.cons.injEq] at same
      obtain ⟨rfl, ht⟩ := same
      exact .later passed (ih ht)


theorem TraceFirstRejection.replaceSuffix {a : Adapter} {p count : Nat} {limits : Limits}
    {initial : Array Float} {steps : Array Step} {r : Rejection}
    (failure : TraceFirstRejection a p count limits initial steps r) (positive : 0 < r.step)
    {replacement : Array Step} (sizeReplacement : replacement.size = count)
    (same : replacement.toList.take r.step = steps.toList.take r.step) :
    TraceFirstRejection a p count limits initial replacement r := by
  unfold TraceFirstRejection at failure ⊢
  split at failure
  · subst r
    simp at positive
  · simp only [ite_eq_right (not_not_intro sizeReplacement)]
    split at failure <;> rename_i sizeOK
    · subst r
      simp at positive
    · rw [ite_eq_right sizeOK]
      split at failure <;> rename_i budgetOK
      · subst r
        simp at positive
      · rw [ite_eq_right budgetOK]
        cases hinit : initial.mapM (fun w => (decode w).bind singleton) with
        | error e =>
          simp only [hinit] at failure
          subst r
          simp at positive
        | ok box =>
          have trace : TraceFirstFailure a limits 1 initial box steps.toList r := by
            simpa only [hinit] using failure
          simpa only [hinit] using trace.replaceSuffix (by simpa using same)

/-- A node states the observed-word binding and all bounds at its prefix. Its tail starts
from the exact successor and the new enclosure, independently of the observed successor. -/
inductive TraceSound (a : Adapter) (exactStep : ℚ → Array ℝ → Array ℝ) (limits : Limits) :
    Array Float → Array ℝ → Array Dyadic → List Step → List Summary → Prop where
  | nil {old exactState box} : TraceSound a exactStep limits old exactState box [] []
  | cons {old exactState box next step steps report rest} (dt : ℚ) (words : Array ℚ) :
      E1.value step.dt = some dt → 0 ≤ dt →
      step.output = a.native step.dt old →
      ArrayRel (fun w q => E1.value w = some q) step.output words →
      a.enclose dt box = .ok next →
      Enclosed next (exactStep dt exactState) →
      next.size = words.size →
      report = summarize words next → report.width ≤ limits.width → report.error ≤ limits.error →
      (∀ i (hw : i < words.size) (hi : i < next.size) (he : i < (exactStep dt exactState).size),
        next[i].hi - next[i].lo ≤ report.width ∧ cellBound words[i] next[i] ≤ report.error ∧
        |(words[i] : ℝ) - (exactStep dt exactState)[i]| ≤ (cellBound words[i] next[i] : ℝ)) →
      TraceSound a exactStep limits step.output (exactStep dt exactState) next steps rest →
      TraceSound a exactStep limits old exactState box (step :: steps) (report :: rest)

private theorem loop_sound {a : Adapter} {limits : Limits} {stepIndex : Nat} {old : Array Float}
    {box : Array Dyadic} {exactState : Array ℝ} {steps : List Step} {reports : List Summary}
    (sound : AdapterSound a exactStep) (initial : Enclosed box exactState) (accepted : loop a limits stepIndex old box steps = .ok reports) :
    TraceSound a exactStep limits old exactState box steps reports := by
  induction steps generalizing stepIndex old box exactState reports with
  | nil =>
    simp [loop] at accepted
    subst reports
    exact .nil
  | cons step steps ih =>
    simp only [loop] at accepted
    cases hs : checkStep a limits old box step with
    | error e => simp [hs] at accepted
    | ok info =>
      obtain ⟨⟨t, words, next⟩, report⟩ := info
      simp only [hs] at accepted
      cases ht : loop a limits (stepIndex+1) step.output next steps with
      | error e => simp [ht, Except.map] at accepted
      | ok rest =>
        simp [ht, Except.map] at accepted
        subst reports
        unfold checkStep at hs
        cases hd : decode step.dt with
        | error e => simp [hd, bind, error_bind] at hs
        | ok dt =>
          cases hw : step.output.mapM decode with
          | error e => simp [hd, hw, bind, ok_bind, error_bind, ensure_bind_ok] at hs
          | ok ws =>
            cases hn : a.enclose dt box with
            | error e => simp [hd, hw, hn, bind, ok_bind, error_bind, ensure_bind_ok] at hs
            | ok enclosure =>
              simp only [hd, hw, hn, bind, ok_bind, ensure_bind_ok, pure, Except.pure] at hs
              obtain ⟨htpos, _, hbits, hsize, hwidth, herr, heq⟩ := hs
              simp only [Except.ok.injEq, Prod.mk.injEq, and_assoc] at heq
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
              have hc := sound initial hn
              have hword := (Array.map_inj_right (fun _ _ h => E1.toBits_injective h)).mp hbits
              have hdw := mapM_sound hw
              refine .cons dt ws (decode_sound hd) htpos hword
                ⟨hdw.size_eq, fun i h₁ h₂ => decode_sound (hdw.cell i h₁ h₂)⟩
                hn hc hsize rfl hwidth herr ?_ (ih hc ht)
              intro i hi hj hk
              exact ⟨(summarize_cell ws enclosure i hi hj).1,
                (summarize_cell ws enclosure i hi hj).2, cell_error_le (hc.cell i hj hk)⟩

/-- Accepted summaries contain the initial zero and a sound bound at every later prefix. -/
theorem check_sound {a : Adapter} {p count : Nat} {limits : Limits} {initial : Array Float}
    {steps : Array Step} {reports : List Summary} (sound : AdapterSound a exactStep)
    (accepted : check a p count limits initial steps = .ok reports) :
    ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
      Enclosed box exactInitial ∧
      (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
      TraceSound a exactStep limits initial exactInitial box steps.toList rest := by
  cases hinit : initial.mapM (fun word => (decode word).bind singleton) with
  | error e => simp [check, bind, ensure_bind_ok, hinit] at accepted
  | ok box =>
    cases hloop : loop a limits 1 initial box steps.toList with
    | error e => simp [check, bind, ensure_bind_ok, hinit, hloop, Except.map] at accepted
    | ok rest =>
      simp only [check, bind, ensure_bind_ok, hinit, hloop, Except.map, Except.ok.injEq] at accepted
      obtain ⟨_, _, _, rfl⟩ := accepted
      have hb := mapM_sound hinit
      let realInit := box.map fun i => (i.lo : ℝ)
      have cell (i : Nat) (hw : i < initial.size) (hi : i < box.size) :
          ∃ q : ℚ, E1.value initial[i] = some q ∧ box[i].lo = q ∧ box[i].hi = q := by
        have h := hb.cell i hw hi
        cases hd : decode initial[i] with
        | error e => simp [hd, Except.bind] at h
        | ok q =>
          have he := singleton_endpoints (by simpa [hd, Except.bind] using h)
          exact ⟨q, decode_sound hd, he⟩
      have he : Enclosed box realInit := by
        refine ⟨by simp [realInit], fun i hi _ => ?_⟩
        obtain ⟨q, _, hlow, hhigh⟩ := cell i (hb.size_eq ▸ hi) hi
        simp [realInit, Dyadic.Contains, hlow, hhigh]
      refine ⟨realInit, box, rest, ⟨by simp [realInit, hb.size_eq], ?_⟩, he, ?_, rfl, loop_sound sound he hloop⟩
      · intro i hw hi
        have hi' : i < box.size := by simpa [realInit] using hi
        obtain ⟨q, hq, hl, _⟩ := cell i hw hi'
        exact ⟨q, hq, by simp [realInit, hl]⟩
      · intro i hi
        obtain ⟨q, _, hl, hu⟩ := cell i (hb.size_eq ▸ hi) hi
        exact hl.trans hu.symm

inductive Method where
  | forwardEuler | ssprk3
  deriving DecidableEq, Repr

def Method.step {σ : Type} [Scalar σ] (method : Method) (dx dt : σ) (old : Array σ) : Array σ :=
  FV1D.Compatibility.uniformBurgersSchedule (match method with
    | .forwardEuler => .forwardEuler
    | .ssprk3 => .ssprk3) dx dt old

private def intervalStep (method : Method) (p : Nat) (dx dt : ℚ) (box : Array Dyadic) :
    Except Failure (Array Dyadic) := do
  let x ← singleton dx
  let t ← singleton dt
  collect (method.step (Eval.mk (p := p) (.ok x)) (Eval.mk (.ok t))
    (box.map (fun i => Eval.mk (.ok i))))

noncomputable def burgersExact (method : Method) (dx dt : ℚ) (state : Array ℝ) : Array ℝ :=
  method.step (dx : ℝ) (dt : ℝ) state

def burgersAdapter (method : Method) (p : Nat) (dx : Float) (x : ℚ) : Adapter where
  native := method.step dx
  enclose := intervalStep method p x

theorem burgersAdapter_sound (method : Method) (p : Nat) (dx : Float) (x : ℚ) :
    AdapterSound (burgersAdapter method p dx x) (burgersExact method x) := by
    intro dt box state next contained success
    change intervalStep method p x dt box = .ok next at success
    unfold intervalStep at success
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
        have hs : EvalArray (box.map (fun i => Eval.mk (p := p) (.ok i))) state :=
          ⟨by simpa using contained.size_eq, fun i h₁ h₂ => by
            simpa [Eval.Fits, Encloses] using contained.cell i (by simpa using h₁) h₂⟩
        cases method
        · exact collect_sound (uniformBurgersFirstOrder_related hx ht hs) success
        · exact collect_sound (uniformBurgersSSPRK3_related hx ht hs) success

private def checkWidth (method : Method) (dx : Float) : Except Rejection ℚ :=
  match decode dx with
  | .error e => .error ⟨e, 0⟩
  | .ok x =>
    if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
    else if method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords then
      .error ⟨.wordBinding, 0⟩
    else .ok x

def checkBurgers (method : Method) (p count : Nat) (limits : Limits) (dx : Float)
    (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let x ← checkWidth method dx
  check (burgersAdapter method p dx x) p count limits initial steps

theorem checkBurgers_sound {method : Method} {p count : Nat} {limits : Limits} {dx : Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkBurgers method p count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (burgersAdapter method p dx x) (burgersExact method x) limits initial exactInitial box steps.toList rest := by
  unfold checkBurgers checkWidth at accepted
  cases hdx : decode dx with
  | error e => simp [hdx, bind, Except.bind] at accepted
  | ok x =>
    by_cases h : x ≤ 0
    · simp [hdx, h, bind, Except.bind] at accepted
    by_cases hc : method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords
    · simp [hdx, h, hc, bind, Except.bind] at accepted
    simp [hdx, h, hc, bind, Except.bind] at accepted
    exact ⟨x, decode_sound hdx, lt_of_not_ge h, check_sound (burgersAdapter_sound method p dx x) accepted⟩

end CFDLean.Exec.E1.Interval

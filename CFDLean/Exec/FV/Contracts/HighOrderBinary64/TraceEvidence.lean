import CFDLean.Exec.FV.Contracts.HighOrderBinary64.StepEvidence

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval
open FV1DDriver (SavedStep)

structure TraceFailure where
  atPrefix : Nat
  stage : StageFailure
  deriving Repr

structure InitialWords (initial : Array Float) where
  values : Array ℚ
  decoded : ArrayRel (fun w q => E1.value w = some q) initial values

noncomputable def InitialWords.real {initial : Array Float} (state : InitialWords initial) : Array ℝ :=
  state.values.map (fun (q : ℚ) => (q : ℝ))

def InitialWords.enclosure {p : Nat} {initial : Array Float} (state : InitialWords initial) : IntervalState p :=
  state.values.map (fun q => ⟨singleton q⟩)

theorem InitialWords.encloses {p : Nat} {initial : Array Float} (state : InitialWords initial) :
    EvalArray (state.enclosure (p := p)) state.real := by
  refine ⟨by simp [InitialWords.enclosure, InitialWords.real], ?_⟩
  intro i hi hj
  simpa only [InitialWords.enclosure, InitialWords.real, Array.getElem_map, Eval.Fits] using
    singleton_encloses (state.values[i]'(by simpa only [InitialWords.enclosure, Array.size_map] using hi))

theorem InitialWords.zero_weighted {initial : Array Float} (state : InitialWords initial) (dx : ℝ) :
    let size : state.values.size = state.real.size := by simp [InitialWords.real]
    dx * Time.l1Distance (fun i : Fin state.values.size => (state.values[i] : ℝ))
      (fun i => state.real[i.val]'(Nat.lt_of_lt_of_eq i.isLt size)) = 0 := by
  simp [InitialWords.real, Time.l1Distance]

private def initialWords (initial : Array Float) : Except Failure (InitialWords initial) :=
  match h : initial.mapM decode with
  | .error e => .error e
  | .ok values =>
    let decoded := mapM_sound h
    .ok ⟨values, decoded.size_eq, fun i hlo hhi => decode_sound (decoded.cell i hlo hhi)⟩

/-- Carry the final interval state, and the actual saved native output, into each following step. -/
inductive CheckedTrace (cfg : Parameters) : Nat → Array Float → IntervalState cfg.method.workingPrecision →
    List (SavedStep Float) → Type where
  | done {k words enclosure} : CheckedTrace cfg k words enclosure []
  | next {k words enclosure saved rest}
      (head : CheckedStep cfg k words enclosure saved)
      (tail : CheckedTrace cfg (k + 1) saved.output head.enclosed.frame[5] rest) :
      CheckedTrace cfg k words enclosure (saved :: rest)

private def checkTrace (cfg : Parameters) (backend : StageBackend cfg) (k : Nat) (words : Array Float)
    (enclosure : IntervalState cfg.method.workingPrecision) (steps : List (SavedStep Float)) :
    Except TraceFailure (CheckedTrace cfg k words enclosure steps) :=
  match steps with
  | [] => .ok .done
  | saved :: rest => do
    let head ← (checkStep cfg backend k words enclosure saved).mapError fun e => ⟨k, e⟩
    let tail ← checkTrace cfg backend (k + 1) saved.output head.enclosed.frame[5] rest
    return .next head tail

structure RunEvidence (cfg : Parameters) (initial : Array Float) (steps : List (SavedStep Float)) where
  initialWords : InitialWords initial
  trace : CheckedTrace cfg 1 initial initialWords.enclosure steps

def checkRun (cfg : Parameters) (backend : StageBackend cfg) (maxSteps : Nat) (initial : Array Float)
    (steps : List (SavedStep Float)) : Except TraceFailure (RunEvidence cfg initial steps) := do
  if !(6 ≤ initial.size && initial.size ≤ 64 && 1 ≤ maxSteps && maxSteps ≤ 128) then
    throw ⟨0, ⟨0, .interval .resourceLimit⟩⟩
  if maxSteps < steps.length then throw ⟨maxSteps + 1, ⟨0, .interval .resourceLimit⟩⟩
  let input ← (initialWords initial).mapError fun e => ⟨0, ⟨0, .interval e⟩⟩
  let sound ← checkTrace cfg backend 1 initial input.enclosure steps
  return ⟨input, sound⟩

def checkMuscl (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (SavedStep Float)) : Except TraceFailure (RunEvidence cfg initial steps) :=
  if h : cfg.method = .musclVanLeer then checkRun cfg (musclBackend cfg h) maxSteps initial steps
  else .error ⟨0, ⟨0, .interval .invalidParameters⟩⟩

def checkWeno (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (SavedStep Float)) : Except TraceFailure (RunEvidence cfg initial steps) :=
  if h : cfg.method = .wenoJS5 then checkRun cfg (wenoBackend cfg h) maxSteps initial steps
  else .error ⟨0, ⟨0, .interval .invalidParameters⟩⟩

abbrev StageSound (cfg : Parameters) {k : Nat} {words : Array Float} {enclosure : IntervalState cfg.method.workingPrecision}
    {saved : SavedStep Float} (head : CheckedStep cfg k words enclosure saved) (real : Array ℝ) : Prop :=
  ∀ slot : Fin 5, SoundBound cfg.width cfg.budgets
    (nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input)[slot.succ]
    (stages cfg.method (cfg.epsilon : ℝ) (cfg.width : ℝ) (head.time : ℝ) real)[slot.succ]
    (head.reports.values[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt head.reports.count.symm))

/-- Starting from the decoded initial frame, every transition uses the real
SSPRK3 output of the preceding prefix with the corresponding saved timestep. -/
def CheckedTrace.Sound (cfg : Parameters) {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)}
    (trace : CheckedTrace cfg k words enclosure steps) (real : Array ℝ) : Prop :=
  match trace with
  | .done => True
  | @CheckedTrace.next _ _ _ _ saved _ head tail =>
    E1.value saved.dt = some head.time ∧ 0 < head.time ∧
      saved.input.map Float.toBits = words.map Float.toBits ∧
      (nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input)[5].map Float.toBits =
        saved.output.map Float.toBits ∧
      StageSound cfg head real ∧
      tail.Sound cfg ((stages cfg.method (cfg.epsilon : ℝ) (cfg.width : ℝ) (head.time : ℝ) real)[5])

theorem CheckedTrace.sound (cfg : Parameters) {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)}
    (trace : CheckedTrace cfg k words enclosure steps) {real : Array ℝ}
    (start : EvalArray enclosure real) : trace.Sound cfg real := by
  induction trace generalizing real with
  | done => exact True.intro
  | next head tail ih =>
    exact ⟨head.timeDecoded, head.timePositive, head.inputBinding, head.outputBinding,
      head.stage_sound start, ih (head.enclosed.encloses start 5)⟩

def CheckedTrace.times {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)} :
    CheckedTrace cfg k words enclosure steps → List ℚ
  | .done => []
  | .next head tail => head.time :: tail.times

def CheckedTrace.finalEnclosure {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)} :
    CheckedTrace cfg k words enclosure steps → IntervalState cfg.method.workingPrecision
  | .done => enclosure
  | .next _ tail => tail.finalEnclosure

def CheckedTrace.take {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)} (count : Nat)
    (trace : CheckedTrace cfg k words enclosure steps) : CheckedTrace cfg k words enclosure (steps.take count) :=
  match count, trace with
  | 0, _ => .done
  | _ + 1, .done => .done
  | n + 1, .next head tail => .next head (tail.take n)

theorem CheckedTrace.decoded_times {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)}
    (trace : CheckedTrace cfg k words enclosure steps) :
    steps.mapM (fun (saved : SavedStep Float) => E1.value saved.dt) = some trace.times := by
  induction trace with
  | done => rfl
  | next head _ ih => simp [CheckedTrace.times, head.timeDecoded, ih]

theorem CheckedTrace.final_cover {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (SavedStep Float)}
    (trace : CheckedTrace cfg k words enclosure steps) {real : Array ℝ} (start : EvalArray enclosure real) :
    EvalArray trace.finalEnclosure (realPrefix cfg.method cfg.epsilon cfg.width real trace.times) := by
  induction trace generalizing real with
  | done => exact start
  | next head _ ih => exact ih (head.enclosed.encloses start 5)

/-- Every saved step of a successful weighted MUSCL record has five checked bounds.
The final one covers the actual saved successor and is the next prefix's reference. -/
theorem muscl_check_sound (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (SavedStep Float)) {record : RunEvidence cfg initial steps}
    (accepted : checkMuscl cfg maxSteps initial steps = .ok record) :
    cfg.method = .musclVanLeer ∧ record.trace.Sound cfg record.initialWords.real := by
  have method : cfg.method = .musclVanLeer := by
    by_contra reject
    simp [checkMuscl, reject] at accepted
  exact ⟨method, record.trace.sound cfg record.initialWords.encloses⟩

theorem weno_check_sound (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (SavedStep Float)) {record : RunEvidence cfg initial steps}
    (accepted : checkWeno cfg maxSteps initial steps = .ok record) :
    cfg.method = .wenoJS5 ∧ record.trace.Sound cfg record.initialWords.real := by
  have method : cfg.method = .wenoJS5 := by
    by_contra reject
    simp [checkWeno, reject] at accepted
  exact ⟨method, record.trace.sound cfg record.initialWords.encloses⟩

end CFDLean.Exec.FV.Contracts.HighOrderBinary64

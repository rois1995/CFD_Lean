import CFDLean.Exec.FV.Contracts.HighOrderBinary64.NativeChecks
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.WenoInterval

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval
open FV1DDriver (SavedStep)

abbrev IntervalFrame (p : Nat) := _root_.Vector (IntervalState p) 6

def require (condition : Prop) [Decidable condition] (reason : Reason) : Except Reason (PLift condition) :=
  if h : condition then .ok ⟨h⟩ else .error reason

def atSlot {α : Type} (slot : Nat) (action : Except Reason α) : Except StageFailure α :=
  action.mapError fun reason => ⟨slot, reason⟩

structure EnclosedStages (cfg : Parameters) (step : ℚ) (initial : IntervalState cfg.method.workingPrecision) where
  frame : IntervalFrame cfg.method.workingPrecision
  encloses : ∀ {real : Array ℝ}, EvalArray initial real → ∀ slot : Fin 6,
    EvalArray frame[slot] (stages cfg.method (cfg.epsilon : ℝ) (cfg.width : ℝ) (step : ℝ) real)[slot]

abbrev StageBackend (cfg : Parameters) := (step : ℚ) → (initial : IntervalState cfg.method.workingPrecision) →
  Frame → StageAudit cfg.method.workingPrecision → Except StageFailure (EnclosedStages cfg step initial)

private def exactInterval {p : Nat} (q : ℚ) : Eval p := ⟨singleton q⟩

theorem exactInterval_fits {p : Nat} (q : ℚ) : (exactInterval (p := p) q).Fits (q : ℝ) := singleton_encloses q

def musclBackend (cfg : Parameters) (method : cfg.method = .musclVanLeer) : StageBackend cfg :=
  fun step initial native after => do
    let action := musclIntervalFE (exactInterval cfg.width) (exactInterval step)
      (cflAudit cfg step native) (branchAudit native)
    match h : intervalStages action after initial with
    | .error e => .error e
    | .ok frame =>
      return ⟨frame, fun contained slot => by
        simpa only [method] using muscl_stages_related (epsilon := (cfg.epsilon : ℝ))
          (exactInterval_fits cfg.width) (exactInterval_fits step) contained h slot⟩

def wenoBackend (cfg : Parameters) (method : cfg.method = .wenoJS5) : StageBackend cfg :=
  fun step initial native after => do
    let action := wenoIntervalFE (exactInterval cfg.epsilon) (exactInterval cfg.width) (exactInterval step)
      initial.size (cflAudit cfg step native)
    match h : intervalStages action after initial with
    | .error e => .error e
    | .ok frame =>
      return ⟨frame, fun contained slot => by
        simpa only [method] using weno_stages_related (exactInterval_fits cfg.epsilon)
          (exactInterval_fits cfg.width) (exactInterval_fits step) contained h slot⟩

private def slotAudit (cfg : Parameters) (native : Frame) : StageAudit cfg.method.workingPrecision :=
  fun label state => ((boundSlot cfg.width cfg.budgets native[label.succ] state).map fun _ => ())
    |>.mapError .interval

/-- The issued bounds use precisely the five ordered output slots. -/
structure Reports (cfg : Parameters) (native : Frame) (interval : IntervalFrame cfg.method.workingPrecision) where
  values : Array StageBound
  count : values.size = 5
  verified : ∀ i : Fin 5,
    boundSlot cfg.width cfg.budgets native[i.succ] interval[i.succ] = .ok (values[i.val]'(Nat.lt_of_lt_of_eq i.isLt count.symm))

def reportsFor (cfg : Parameters) (native : Frame) (interval : IntervalFrame cfg.method.workingPrecision) :
    Except StageFailure (Reports cfg native interval) := do
  let labels : Array (Fin 5) := Array.ofFn id
  let measure (label : Fin 5) :=
    (boundSlot cfg.width cfg.budgets native[label.succ] interval[label.succ]).mapError
      (fun fail => StageFailure.mk label.succ.val (.interval fail))
  match h : labels.mapM measure with
  | .error e => .error e
  | .ok values =>
    have checked := mapM_sound h
    have count : values.size = 5 := by simpa [labels] using checked.size_eq.symm
    return ⟨values, count, fun i => by
      have hi : i.val < values.size := Nat.lt_of_lt_of_eq i.isLt count.symm
      have cell := checked.cell i.val (by simp [labels]) hi
      have label : labels[i.val]'(by simp [labels]) = i := by simp [labels]
      rw [label] at cell
      change Except.mapError _ (boundSlot cfg.width cfg.budgets native[i.succ] interval[i.succ]) =
        .ok (values[i.val]'hi) at cell
      cases hv : boundSlot cfg.width cfg.budgets native[i.succ] interval[i.succ] with
      | error e => simp only [hv, Except.mapError] at cell; cases cell
      | ok bound =>
        simp only [hv, Except.mapError] at cell
        exact congrArg Except.ok (Except.ok.inj cell)
      ⟩

structure CheckedStep (cfg : Parameters) (k : Nat) (previous : Array Float)
    (initial : IntervalState cfg.method.workingPrecision) (saved : SavedStep Float) where
  time : ℚ
  timeDecoded : E1.value saved.dt = some time
  timePositive : 0 < time
  number : saved.number = k
  inputBinding : saved.input.map Float.toBits = previous.map Float.toBits
  outputBinding : (nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input)[5].map Float.toBits =
    saved.output.map Float.toBits
  enclosed : EnclosedStages cfg time initial
  reports : Reports cfg (nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input) enclosed.frame

def checkStep (cfg : Parameters) (backend : StageBackend cfg) (k : Nat) (previous : Array Float)
    (initial : IntervalState cfg.method.workingPrecision) (saved : SavedStep Float) (replay : Option Frame := none) :
    Except StageFailure (CheckedStep cfg k previous initial saved) := do
  let native := nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input
  let ⟨number⟩ ← atSlot 0 (require (saved.number = k ∧ saved.input.size = initial.size ∧
    saved.output.size = initial.size) (.interval .shape))
  let ⟨inputBinding⟩ ← atSlot 0 (require (saved.input.map Float.toBits = previous.map Float.toBits)
    (.interval .wordBinding))
  let ⟨outputBinding⟩ ← atSlot 5 (require (native[5].map Float.toBits = saved.output.map Float.toBits)
    (.interval .wordBinding))
  if let some given := replay then
    for slot in List.finRange 6 do
      let _ ← atSlot slot.val (require (given[slot].map Float.toBits = native[slot].map Float.toBits)
        (.interval .wordBinding))
  let ⟨t, decoded⟩ ← atSlot 0 (decodeWord saved.dt)
  let ⟨positive⟩ ← atSlot 0 (require (0 < t) (.interval .invalidParameters))
  let enclosed ← backend t initial native (slotAudit cfg native)
  let bounds ← reportsFor cfg native enclosed.frame
  return ⟨t, decoded, positive, number.1, inputBinding, outputBinding, enclosed, bounds⟩

theorem CheckedStep.stage_sound {cfg : Parameters} {k : Nat} {previous : Array Float}
    {initial : IntervalState cfg.method.workingPrecision} {saved : SavedStep Float} {real : Array ℝ}
    (check : CheckedStep cfg k previous initial saved) (hInitial : EvalArray initial real) (slot : Fin 5) :
    SoundBound cfg.width cfg.budgets
      (nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input)[slot.succ]
      (stages cfg.method (cfg.epsilon : ℝ) (cfg.width : ℝ) (check.time : ℝ) real)[slot.succ]
      (check.reports.values[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt check.reports.count.symm)) :=
  boundSlot_sound cfg.widthPositive.le (check.enclosed.encloses hInitial slot.succ)
    (check.reports.verified slot)

end CFDLean.Exec.FV.Contracts.HighOrderBinary64

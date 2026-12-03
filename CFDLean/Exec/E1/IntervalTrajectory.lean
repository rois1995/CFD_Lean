import CFDLean.Exec.E1.IntervalKernel
import CFDLean.Exec.E1.Propagation
import CFDLean.Exec.E1.SSPRK3Checker

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec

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
  prefix : Nat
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
  · have hl := (le_abs_self (-(w : ℝ) + (i.hi : ℝ))).trans
      (show |-(w : ℝ) + (i.hi : ℝ)| ≤ max |(w : ℝ) - (i.lo : ℝ)| |(w : ℝ) - (i.hi : ℝ)| by
        rw [neg_add_eq_sub, abs_sub_comm (i.hi : ℝ) (w : ℝ)]
        exact le_max_right _ _)
    linarith [h.2]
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
  exactStep : ℚ → Array ℝ → Array ℝ
  enclose : ℚ → Array Dyadic → Except Failure (Array Dyadic)
  sound : ∀ {dt box state next}, Enclosed box state → enclose dt box = .ok next →
    Enclosed next (exactStep dt state)

private def checkStep (a : Adapter) (limits : Limits) (old : Array Float) (box : Array Dyadic)
    (step : Step) : Except Failure ((ℚ × Array ℚ × Array Dyadic) × Summary) := do
  let t ← decode step.dt
  if t < 0 then throw .invalidParameters
  if step.output.size ≠ old.size then throw .shape
  let words ← step.output.mapM decode
  if step.output.map Float.toBits ≠ (a.native step.dt old).map Float.toBits then throw .wordBinding
  let next ← a.enclose t box
  if next.size ≠ words.size then throw .shape
  let report := summarize words next
  if limits.width < report.width then throw .widthBudget
  if limits.error < report.error then throw .errorBudget
  return ((t, words, next), report)

private def loop (a : Adapter) (limits : Limits) (prefix : Nat) (old : Array Float)
    (box : Array Dyadic) : List Step → Except Rejection (List Summary)
  | [] => .ok []
  | step :: steps =>
    match checkStep a limits old box step with
    | .error e => .error ⟨e, prefix⟩
    | .ok ((_, _, next), result) =>
      (loop a limits (prefix+1) step.output next steps).map (result :: ·)

private def boundedBudget (b : ℚ) : Prop :=
  0 ≤ b ∧ b.num.natAbs < 2 ^ (2048 : Nat) ∧ b.den < 2 ^ (2048 : Nat)

private instance (b : ℚ) : Decidable (boundedBudget b) := by unfold boundedBudget; infer_instance

/-- Check the complete recorded trace. A rejected trace carries only its first failure and prefix. -/
def check (a : Adapter) (p count : Nat) (limits : Limits) (initial : Array Float) (steps : Array Step) :
    Except Rejection (List Summary) := do
  if steps.size ≠ count then throw ⟨.shape, 0⟩
  if ¬ (16 ≤ p ∧ p ≤ 256 ∧ 0 < initial.size ∧ initial.size ≤ 4096 ∧
      0 < count ∧ count ≤ 256 ∧ initial.size * count ≤ 262144) then throw ⟨.resourceLimit, 0⟩
  if ¬ (boundedBudget limits.width ∧ boundedBudget limits.error) then throw ⟨.invalidParameters, 0⟩
  match initial.mapM (fun w => (decode w).bind singleton) with
  | .error e => throw ⟨e, 0⟩
  | .ok box => (loop a limits 1 initial box steps.toList).map (⟨0, 0⟩ :: ·)

/-- A node states the observed-word binding and all bounds at its prefix. Its tail starts
from the exact successor and the new enclosure, independently of the observed successor. -/
inductive TraceSound (a : Adapter) (limits : Limits) :
    Array Float → Array ℝ → Array Dyadic → List Step → List Summary → Prop where
  | nil {old exactState box} : TraceSound a limits old exactState box [] []
  | cons {old exactState box next step steps report rest} (dt : ℚ) (words : Array ℚ) :
      E1.value step.dt = some dt → 0 ≤ dt →
      step.output = a.native step.dt old →
      ArrayRel (fun w q => E1.value w = some q) step.output words →
      a.enclose dt box = .ok next →
      Enclosed next (a.exactStep dt exactState) →
      next.size = words.size →
      report = summarize words next → report.width ≤ limits.width → report.error ≤ limits.error →
      (∀ i (hw : i < words.size) (hi : i < next.size) (he : i < (a.exactStep dt exactState).size),
        next[i].hi - next[i].lo ≤ report.width ∧ cellBound words[i] next[i] ≤ report.error ∧
        |(words[i] : ℝ) - (a.exactStep dt exactState)[i]| ≤ (cellBound words[i] next[i] : ℝ)) →
      TraceSound a limits step.output (a.exactStep dt exactState) next steps rest →
      TraceSound a limits old exactState box (step :: steps) (report :: rest)

private theorem loop_sound {a : Adapter} {limits : Limits} {prefix : Nat} {old : Array Float}
    {box : Array Dyadic} {exactState : Array ℝ} {steps : List Step} {reports : List Summary}
    (initial : Enclosed box exactState) (accepted : loop a limits prefix old box steps = .ok reports) :
    TraceSound a limits old exactState box steps reports := by
  induction steps generalizing prefix old box exactState reports with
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
      cases ht : loop a limits (prefix+1) step.output next steps with
      | error e => simp [ht, Except.map] at accepted
      | ok rest =>
        simp [ht, Except.map] at accepted
        subst reports
        unfold checkStep at hs
        cases hd : decode step.dt with
        | error e => simp [hd, bind, Except.bind] at hs
        | ok dt =>
          cases hw : step.output.mapM decode with
          | error e => simp [hd, hw, bind, Except.bind] at hs
          | ok ws =>
            cases hn : a.enclose dt box with
            | error e => simp [hd, hw, hn, bind, Except.bind, throw, Except.throw] at hs
            | ok enclosure =>
              simp [hd, hw, hn, bind, Except.bind, throw, Except.throw, pure, Except.pure] at hs
              obtain ⟨htpos, _, hbits, hsize, hwidth, herr, rfl, rfl, rfl, rfl⟩ := hs
              have hc := a.sound initial hn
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
    {steps : Array Step} {reports : List Summary} (accepted : check a p count limits initial steps = .ok reports) :
    ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
      Enclosed box exactInitial ∧
      (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
      TraceSound a limits initial exactInitial box steps.toList rest := by
  unfold check at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases hinit : initial.mapM (fun word => (decode word).bind singleton) with
  | error e => simp [hinit] at accepted
  | ok box =>
    simp only [hinit] at accepted
    cases hloop : loop a limits 1 initial box steps.toList with
    | error e => simp [hloop, Except.map] at accepted
    | ok rest =>
      simp [hloop, Except.map] at accepted
      subst reports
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
      refine ⟨realInit, box, rest, ⟨by simp [realInit, hb.size_eq], ?_⟩, he, ?_, rfl, loop_sound he hloop⟩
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

def Method.step [Scalar α] (method : Method) (dx dt : α) (old : Array α) : Array α :=
  match method with
  | .forwardEuler => eulerStepArray dx dt old
  | .ssprk3 => ssprk3StepArray dx dt old

private def intervalStep (method : Method) (p : Nat) (dx dt : ℚ) (box : Array Dyadic) :
    Except Failure (Array Dyadic) := do
  let x ← singleton dx
  let t ← singleton dt
  collect (method.step (Eval.mk (p := p) (.ok x)) (Eval.mk (.ok t))
    (box.map (fun i => Eval.mk (.ok i))))

def burgersAdapter (method : Method) (p : Nat) (dx : Float) (x : ℚ) : Adapter where
  native := method.step dx
  exactStep dt := method.step (x : ℝ) (dt : ℝ)
  enclose := intervalStep method p x
  sound := by
    intro dt box state next contained success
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
        · exact euler_encloses hx ht hs success
        · exact ssprk3_encloses hx ht hs success

private def checkWidth (method : Method) (dx : Float) : Except Rejection ℚ := do
  match decode dx with
  | .error e => throw ⟨e, 0⟩
  | .ok x =>
    if x ≤ 0 then throw ⟨.invalidParameters, 0⟩
    if method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords then
      throw ⟨.wordBinding, 0⟩
    return x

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
        TraceSound (burgersAdapter method p dx x) limits initial exactInitial box steps.toList rest := by
  unfold checkBurgers checkWidth at accepted
  cases hdx : decode dx with
  | error e => simp [hdx, bind, Except.bind, throw, Except.throw] at accepted
  | ok x =>
    by_cases h : x ≤ 0
    · simp [hdx, h, bind, Except.bind, throw, Except.throw] at accepted
    by_cases hc : method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords
    · simp [hdx, h, hc, bind, Except.bind, throw, Except.throw] at accepted
    simp [hdx, h, hc, bind, Except.bind, pure, Except.pure] at accepted
    exact ⟨x, decode_sound hdx, lt_of_not_ge h, check_sound accepted⟩

end CFDLean.Exec.E1.Interval

import CFDLean.Exec.FV.Contracts.APrioriSSPRK3
import CFDLean.Exec.E1.RestartChecker
import FV1DUnifiedDriver
import Mathlib.Data.Finset.Lattice.Fold

namespace CFDLean.Exec.FV.Contracts.APriori

open E1

structure Request where
  amplitudeWord : Float
  timestepCapWord : Float
  maxSteps : Nat
  budget : ℚ

inductive Failure where
  | resourceLimit | invalidParameters | emptyRun | shape | nonfinite | width
  | envelope | overflow | cfl | retention | wordBinding | timestep | errorBudget | stepExcess
  deriving DecidableEq, Repr

structure PreparedInputs (req : Request) (n : Nat) (width : Float) (initial : Array Float) where
  positiveCells : 0 < n
  maxCells : n ≤ 4096
  stepLimit : 0 < req.maxSteps ∧ req.maxSteps ≤ 4096
  wordLimit : n * req.maxSteps ≤ 1048576
  d : ℚ
  widthDecoded : E1.value width = some d
  widthPositive : 0 < d
  frame : Restart.Frame n initial
  B₀ : ℚ
  B : ℚ
  T : ℚ
  amplitudeDecoded : E1.value req.amplitudeWord = some B
  capDecoded : E1.value req.timestepCapWord = some T
  capNonnegative : 0 ≤ T
  initialBound : Restart.shared frame.vec B₀
  envelope : B₀ ≤ B
  budgetNonnegative : 0 ≤ req.budget

structure Prepared (req : Request) (n : Nat) (width : Float) (initial : Array Float) where
  positiveCells : 0 < n
  maxCells : n ≤ 4096
  stepLimit : 0 < req.maxSteps ∧ req.maxSteps ≤ 4096
  wordLimit : n * req.maxSteps ≤ 1048576
  d : ℚ
  widthDecoded : E1.value width = some d
  widthPositive : 0 < d
  frame : Restart.Frame n initial
  B₀ : ℚ
  B : ℚ
  T : ℚ
  amplitudeDecoded : E1.value req.amplitudeWord = some B
  capDecoded : E1.value req.timestepCapWord = some T
  capNonnegative : 0 ≤ T
  initialBound : Restart.shared frame.vec B₀
  envelope : B₀ ≤ B
  bound : Bound
  boundComputed : bound = forwardEuler B d T
  finiteGuard : bound.peak ≤ maxFinite
  cflGuard : 4 * B * T ≤ d
  retentionGuard : B₀ + (req.maxSteps : ℚ) * bound.error ≤ B
  budgetNonnegative : 0 ≤ req.budget

private def decode (word : Float) (why : Failure) : Except Failure {q : ℚ // E1.value word = some q} :=
  match E1.value word with
  | none => .error why
  | some q => .ok ⟨q, rfl⟩

private def require (condition : Prop) [Decidable condition] (why : Failure) :
    Except Failure {_ok : Unit // condition} :=
  if h : condition then .ok ⟨(), h⟩ else .error why

/-- Decode the width and envelope and check the bounds shared by the supported integrators. -/
def prepareInputs (req : Request) (n : Nat) (planned : Option Nat) (width : Float) (initial : Array Float) :
    Except Failure (PreparedInputs req n width initial) := do
  let ⟨_, hnMax⟩ ← require (n ≤ 4096) .resourceLimit
  let ⟨_, hKMax⟩ ← require (req.maxSteps ≤ 4096) .resourceLimit
  let ⟨_, hWords⟩ ← require (n * req.maxSteps ≤ 1048576) .resourceLimit
  if let some count := planned then
    if 0 < req.maxSteps ∧ count > req.maxSteps then throw .resourceLimit
  if req.budget.num.natAbs ≥ 2^2048 || req.budget.den ≥ 2^2048 then throw .resourceLimit
  let ⟨_, hKPositive⟩ ← require (0 < req.maxSteps) .invalidParameters
  let ⟨_, hBudget⟩ ← require (0 ≤ req.budget) .invalidParameters
  let ⟨B, ampDecoded⟩ ← decode req.amplitudeWord .invalidParameters
  let ⟨T, capDecoded⟩ ← decode req.timestepCapWord .invalidParameters
  if B < 0 then throw .invalidParameters
  let ⟨_, hT⟩ ← require (0 ≤ T) .invalidParameters
  if planned == some 0 then throw .emptyRun
  let ⟨_, hn⟩ ← require (0 < n) .shape
  let ⟨d, widthDecoded⟩ ← decode width .width
  let ⟨_, hd⟩ ← require (0 < d) .width
  let frame ← (Restart.decodeFrame n initial).mapError fun
    | .shape => .shape
    | _ => .nonfinite
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let B₀ := Finset.univ.sup' Finset.univ_nonempty (fun i => |frame.vec i|)
  let bounds := fun i => Finset.le_sup' (fun j => |frame.vec j|) (Finset.mem_univ i)
  let ⟨_, he⟩ ← require (B₀ ≤ B) .envelope
  return ⟨hn, hnMax, ⟨hKPositive, hKMax⟩, hWords, d, widthDecoded, hd, frame, B₀, B, T,
    ampDecoded, capDecoded, hT, bounds, he, hBudget⟩

/-- Check the Forward Euler hypotheses after the common input checks. -/
def prepare (req : Request) (n : Nat) (planned : Option Nat) (width : Float) (initial : Array Float) :
    Except Failure (Prepared req n width initial) := do
  let p ← prepareInputs req n planned width initial
  let computed := forwardEuler p.B p.d p.T
  let ⟨_, hs⟩ ← require (computed.peak ≤ maxFinite) .overflow
  let ⟨_, hc⟩ ← require (4 * p.B * p.T ≤ p.d) .cfl
  let ⟨_, hr⟩ ← require (p.B₀ + (req.maxSteps : ℚ) * computed.error ≤ p.B) .retention
  return ⟨p.positiveCells, p.maxCells, p.stepLimit, p.wordLimit, p.d, p.widthDecoded, p.widthPositive,
    p.frame, p.B₀, p.B, p.T, p.amplitudeDecoded, p.capDecoded, p.capNonnegative,
    p.initialBound, p.envelope, computed, rfl, hs, hc, hr, p.budgetNonnegative⟩

structure PreparedSSPRK3 (req : Request) (n : Nat) (width : Float) (initial : Array Float) where
  inputs : PreparedInputs req n width initial
  bounds : SSPRK3Bounds
  boundsComputed : bounds = ssprk3Bounds inputs.B inputs.d inputs.T
  eulerFinite : bounds.euler.peak ≤ maxFinite
  middleFinite : bounds.middle.peak ≤ maxFinite
  finalFinite : bounds.final.peak ≤ maxFinite
  cflGuard : 4 * inputs.B * inputs.T ≤ inputs.d
  retentionGuard : inputs.B₀ + (req.maxSteps : ℚ) * bounds.growth ≤ inputs.B

/-- Check each operation peak before the shared CFL and stage-envelope conditions. -/
def prepareSSPRK3 (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) : Except Failure (PreparedSSPRK3 req n width initial) := do
  let inputs ← prepareInputs req n planned width initial
  let bounds := ssprk3Bounds inputs.B inputs.d inputs.T
  let ⟨_, eulerFinite⟩ ← require (bounds.euler.peak ≤ maxFinite) .overflow
  let ⟨_, middleFinite⟩ ← require (bounds.middle.peak ≤ maxFinite) .overflow
  let ⟨_, finalFinite⟩ ← require (bounds.final.peak ≤ maxFinite) .overflow
  let ⟨_, cfl⟩ ← require (4 * inputs.B * inputs.T ≤ inputs.d) .cfl
  let ⟨_, retained⟩ ← require (inputs.B₀ + (req.maxSteps : ℚ) * bounds.growth ≤ inputs.B) .retention
  return ⟨inputs, bounds, rfl, eulerFinite, middleFinite, finalFinite, cfl, retained⟩

structure SavedWords (n k : Nat) (old : Array Float) (cap : ℚ)
    (step : FV1DDriver.SavedStep Float) where
  number : step.number = k
  input : step.input = old
  frame : Restart.Frame n step.output
  t : ℚ
  timeDecoded : E1.value step.dt = some t
  timeRange : 0 ≤ t ∧ t ≤ cap

private def validateSavedWords (n k : Nat) (old : Array Float) (cap : ℚ)
    (step : FV1DDriver.SavedStep Float) : Except Failure (SavedWords n k old cap step) := do
  let ⟨_, hnum⟩ ← require (step.number = k) .shape
  if step.output.size != n || step.input.size != n then throw .shape
  let ⟨_, hinput⟩ ← require (step.input.map Float.toBits = old.map Float.toBits) .wordBinding
  let ⟨t, hDecode⟩ ← decode step.dt .timestep
  let ⟨_, hTime⟩ ← require (0 ≤ t ∧ t ≤ cap) .timestep
  let frame ← (Restart.decodeFrame n step.output).mapError fun
    | .shape => .shape
    | _ => .nonfinite
  let eqInput := (Array.map_inj_right fun _ _ h => E1.toBits_injective h).mp hinput
  return ⟨hnum, eqInput, frame, t, hDecode, hTime⟩

structure SavedWitness {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (k : Nat) (old : Array Float)
    (step : FV1DDriver.SavedStep Float) where
  number : step.number = k
  input : step.input = old
  frame : Restart.Frame n step.output
  t : ℚ
  timeDecoded : E1.value step.dt = some t
  timeRange : 0 ≤ t ∧ t ≤ params.T
  withinBudget : (k : ℚ) * n * params.d * params.bound.error ≤ req.budget

/-- Validate the saved words and their budget without reproducing the solver step. -/
def validateSaved {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (k : Nat) (old : Array Float)
    (step : FV1DDriver.SavedStep Float) : Except Failure (SavedWitness params k old step) := do
  let words ← validateSavedWords n k old params.T step
  let ⟨_, hBudget⟩ ← require ((k : ℚ) * n * params.d * params.bound.error ≤ req.budget) .errorBudget
  return ⟨words.number, words.input, words.frame, words.t, words.timeDecoded, words.timeRange, hBudget⟩

def PreparedSSPRK3.boundAt {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (k : Nat) : ℚ :=
  (k : ℚ) * n * params.inputs.d * params.bounds.localAllowance params.inputs.B

structure SavedSSPRK3Witness {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (k : Nat) (old : Array Float)
    (step : FV1DDriver.SavedStep Float) where
  words : SavedWords n k old params.inputs.T step
  withinBudget : params.boundAt k ≤ req.budget

def validateSavedSSPRK3 {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (k : Nat) (old : Array Float)
    (step : FV1DDriver.SavedStep Float) : Except Failure (SavedSSPRK3Witness params k old step) := do
  let words ← validateSavedWords n k old params.inputs.T step
  let ⟨_, within⟩ ← require (params.boundAt k ≤ req.budget) .errorBudget
  return ⟨words, within⟩

structure Rejection where
  reason : Failure
  atStep : Nat
  deriving DecidableEq, Repr

inductive ValidatedTrace {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) :
    Nat → Array Float → List (FV1DDriver.SavedStep Float) → Prop where
  | nil (k old) : ValidatedTrace params k old []
  | cons {k old saved tail} (step : SavedWitness params k old saved)
      (rest : ValidatedTrace params (k + 1) saved.output tail) :
      ValidatedTrace params k old (saved :: tail)

private def validateSteps {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (k : Nat) (old : Array Float) :
    (saved : List (FV1DDriver.SavedStep Float)) →
    Except Rejection {_ok : Unit // ValidatedTrace params k old saved}
  | [] => .ok ⟨(), .nil k old⟩
  | step :: rest => do
    let witness ← (validateSaved params k old step).mapError fun reason => ⟨reason, k⟩
    let verified ← validateSteps params (k+1) step.output rest
    return ⟨(), .cons witness verified.property⟩

structure ValidatedRun {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) : Type where
  positive : 0 < count
  withinSteps : count ≤ req.maxSteps
  exactCount : saved.length = count
  trace : ValidatedTrace params 1 initial saved

private structure BoundedRun (maxSteps count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    (trace : List (FV1DDriver.SavedStep Float) → Prop) : Type where
  positive : 0 < count
  withinSteps : count ≤ maxSteps
  exactCount : saved.length = count
  checked : trace saved

/-- An earlier invalid prefix wins over resource failure at the first unsaved excess step. -/
private def validateBoundedRun (maxSteps count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    {trace : List (FV1DDriver.SavedStep Float) → Prop}
    (validate : (observed : List (FV1DDriver.SavedStep Float)) → Except Rejection {_ok : Unit // trace observed}) :
    Except Rejection (BoundedRun maxSteps count saved trace) := do
  let ⟨_, positive⟩ ← (require (0 < count) .emptyRun).mapError fun reason => ⟨reason, 0⟩
  let limit := min count maxSteps
  let observed := saved.take limit
  let verified ← validate observed
  if observed.length < limit then throw ⟨.shape, observed.length + 1⟩
  let ⟨_, within⟩ ← (require (count ≤ maxSteps) .stepExcess).mapError fun reason => ⟨reason, maxSteps + 1⟩
  let ⟨_, exactCount⟩ ← (require (saved.length = count) .shape).mapError fun reason => ⟨reason, count + 1⟩
  have full : observed = saved := by
    dsimp [observed, limit]
    rw [min_eq_left within, ← exactCount, List.take_length]
  return ⟨positive, within, exactCount, full ▸ verified.property⟩

def validateRun {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) :
    Except Rejection (ValidatedRun params count saved) := do
  let run ← validateBoundedRun req.maxSteps count saved (validateSteps params 1 initial)
  return ⟨run.positive, run.withinSteps, run.exactCount, run.checked⟩

inductive ValidatedSSPRK3Trace {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) :
    Nat → Array Float → List (FV1DDriver.SavedStep Float) → Prop where
  | nil (k old) : ValidatedSSPRK3Trace params k old []
  | cons {k old saved tail} (step : SavedSSPRK3Witness params k old saved)
      (rest : ValidatedSSPRK3Trace params (k + 1) saved.output tail) :
      ValidatedSSPRK3Trace params k old (saved :: tail)

private def validateSSPRK3Steps {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (k : Nat) (old : Array Float) :
    (saved : List (FV1DDriver.SavedStep Float)) →
    Except Rejection {_ok : Unit // ValidatedSSPRK3Trace params k old saved}
  | [] => .ok ⟨(), .nil k old⟩
  | step :: rest => do
    let witness ← (validateSavedSSPRK3 params k old step).mapError fun reason => ⟨reason, k⟩
    let verified ← validateSSPRK3Steps params (k+1) step.output rest
    return ⟨(), .cons witness verified.property⟩

structure ValidatedSSPRK3Run {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) : Type where
  positive : 0 < count
  withinSteps : count ≤ req.maxSteps
  exactCount : saved.length = count
  trace : ValidatedSSPRK3Trace params 1 initial saved

def validateSSPRK3Run {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) :
    Except Rejection (ValidatedSSPRK3Run params count saved) := do
  let run ← validateBoundedRun req.maxSteps count saved (validateSSPRK3Steps params 1 initial)
  return ⟨run.positive, run.withinSteps, run.exactCount, run.checked⟩

def boundAt {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (k : Nat) : ℚ :=
  (k : ℚ) * n * params.d * params.bound.error

private def weightedPrefixJson (k : Nat) (bound : ℚ) : Lean.Json :=
  Lean.Json.mkObj [("prefix", Lean.toJson k),
    ("weighted_l1_upper_bound", Lean.toJson (toString bound))]

def prefixJson {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (k : Nat) : Lean.Json :=
  weightedPrefixJson k (boundAt params k)

def prefixSSPRK3Json {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (k : Nat) : Lean.Json :=
  weightedPrefixJson k (params.boundAt k)

/-- Build exactly one bound for each validated prefix, starting with prefix zero. -/
def check {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) :
    Except Rejection (List Lean.Json) := do
  let _ ← validateRun params count saved
  return (List.range (count + 1)).map (prefixJson params)

def checkSSPRK3 {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) :
    Except Rejection (List Lean.Json) := do
  let _ ← validateSSPRK3Run params count saved
  return (List.range (count + 1)).map (prefixSSPRK3Json params)

def stateAt (initial : Array Float) : List (FV1DDriver.SavedStep Float) → Nat → Array Float
  | _, 0 => initial
  | [], _+1 => initial
  | saved :: rest, j+1 => stateAt saved.output rest j

/-- Word-level capture relation for the exact saved values of the uniform Burgers FE driver. -/
def CapturedFE (width : Float) (saved : List (FV1DDriver.SavedStep Float)) : Prop :=
  ∀ j (hj : j < saved.length),
    let s := saved[j]
    let p := FV1DDriver.burgersPhysics .firstOrder (.uniform width) s.input.size
    s.output = (FV1DDriver.observedStep (M := Id) .forwardEuler (fun _ _ => ())
      (p.fe s.dt) p.blend s.input : Array Float)

/-- The selected driver's saved output is the final slot of the same SSPRK3 observation. -/
def CapturedSSPRK3 (width : Float) (saved : List (FV1DDriver.SavedStep Float)) : Prop :=
  ∀ j (hj : j < saved.length),
    let s := saved[j]
    s.output = (SSPRK3.observe width s.dt s.input default).output

def wordAt (saved : List (FV1DDriver.SavedStep Float)) (j : Nat) : Float :=
  (saved[j]?.map (·.dt)).getD 0

def timeAt (saved : List (FV1DDriver.SavedStep Float)) (j : Nat) : ℚ := (E1.value (wordAt saved j)).getD 0

/-- The native qualification identifier is supplied by the production caller. -/
def acceptedJson {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (qualification : String)
    (prefixes : List Lean.Json) : Lean.Json :=
  let rat (q : ℚ) := Lean.toJson (toString q)
  Lean.Json.mkObj [
    ("status", Lean.toJson "accepted"), ("norm", Lean.toJson "weighted-l1"),
    ("B₀", rat params.B₀), ("B", rat params.B), ("d", rat params.d), ("T", rat params.T),
    ("D", rat params.bound.error), ("peak", rat params.bound.peak), ("budget", rat req.budget),
    ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
    ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson prefixes)]

/-- Finish with the preflight data computed before allocating the trace. -/
def issuePrepared {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : Prepared req n width initial) (count : Nat)
    (saved : List (FV1DDriver.SavedStep Float)) (qualification : String) : Except Rejection Lean.Json := do
  let prefixes ← check params count saved
  return acceptedJson params qualification prefixes

/-- Pure run issuer. The native collector supplies the scheduled and captured data. -/
def issue (req : Request) (n : Nat) (planned : Option Nat) (width : Float) (initial : Array Float)
    (count : Nat) (saved : List (FV1DDriver.SavedStep Float)) (qualification : String) :
    Except Rejection Lean.Json := do
  let params ← (prepare req n planned width initial).mapError fun reason => ⟨reason, 0⟩
  issuePrepared params count saved qualification

def acceptedSSPRK3Json {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (qualification : String)
    (prefixes : List Lean.Json) : Lean.Json :=
  let rat (q : ℚ) := Lean.toJson (toString q)
  let inputs := params.inputs
  let bounds := params.bounds
  let budgets := bounds.stageBudgets
  Lean.Json.mkObj [
    ("status", "accepted"), ("norm", "weighted-l1"), ("integrator", "ssprk3"),
    ("B₀", rat inputs.B₀), ("B", rat inputs.B), ("d", rat inputs.d), ("T", rat inputs.T),
    ("budget", rat req.budget), ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
    ("stage_allowances", Lean.Json.mkObj [("e1", rat budgets.e1), ("e2", rat budgets.e2),
      ("r2", rat budgets.r2), ("e3", rat budgets.e3), ("r3", rat budgets.r3)]),
    ("operation_peaks", Lean.Json.mkObj [("euler", rat bounds.euler.peak),
      ("middle_blend", rat bounds.middle.peak), ("final_blend", rat bounds.final.peak)]),
    ("stage_growth", rat bounds.growth), ("local_allowance", rat (bounds.localAllowance inputs.B)),
    ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson prefixes)]

def issuePreparedSSPRK3 {req : Request} {n : Nat} {width : Float} {initial : Array Float}
    (params : PreparedSSPRK3 req n width initial) (count : Nat)
    (saved : List (FV1DDriver.SavedStep Float)) (qualification : String) : Except Rejection Lean.Json := do
  let prefixes ← checkSSPRK3 params count saved
  return acceptedSSPRK3Json params qualification prefixes

end CFDLean.Exec.FV.Contracts.APriori

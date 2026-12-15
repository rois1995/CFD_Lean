import CFDLean.Exec.FV.Contracts.HighOrderBinary64.TraceEvidence
import Lean.Data.Json

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open Lean
open E1.Interval (Eval)

def Method.key : Method → String
  | .musclVanLeer => "burgers-muscl-vanleer-ssprk3"
  | .wenoJS5 => "burgers-weno-js5-ssprk3"

def Method.checker : Method → String
  | .musclVanLeer => "CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_record_sound"
  | .wenoJS5 => "CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound"

def Reason.code : Reason → String
  | .branchMismatch => "branch-mismatch"
  | .certificateCfl => "stage-cfl-cap"
  | .interval .invalidParameters => "invalid-parameters"
  | .interval .nonfinite => "nonfinite"
  | .interval .shape => "shape"
  | .interval .resourceLimit => "resource-limit"
  | .interval .undefinedDivision => "undefined-division"
  | .interval .endpointLimit => "endpoint-limit"
  | .interval .wordBinding => "word-binding"
  | .interval .widthBudget => "width-budget"
  | .interval .errorBudget => "error-budget"
  | .interval .undecidedSign => "undecided-sign"

structure RecordContext where
  requestSha256 : String
  caseSha256 : Option String
  executableSha256 : Option String
  qualificationSha256 : Option String
  scientificRevision : Option String
  method : Option Method
  width : Option Float
  regularization : Option Float

def binaryWord (word : Float) : String := toString word.toBits.toNat

private def rational (value : ℚ) : Json := toJson (toString value)

private def fields (ctx : RecordContext) : List (String × Json) :=
  [("schema_version", toJson (1 : Nat)), ("method", toJson (ctx.method.map Method.key)),
   ("checker_theorem", toJson (ctx.method.map Method.checker)), ("request_sha256", toJson ctx.requestSha256),
   ("case_sha256", toJson ctx.caseSha256), ("executable_sha256", toJson ctx.executableSha256),
   ("qualification_sha256", toJson ctx.qualificationSha256), ("scientific_revision", toJson ctx.scientificRevision),
   ("width_word", toJson (ctx.width.map binaryWord)), ("regularization_word", toJson (ctx.regularization.map binaryWord))]

def unavailable (ctx : RecordContext) (reason : String) : Json :=
  Json.mkObj (fields ctx ++ [("status", Json.str "unavailable"), ("disposition", Json.str "unavailable"), ("reason", toJson reason),
    ("prefixes", Json.arr #[]), ("trace", Json.arr #[])])

def refused (ctx : RecordContext) (failure : TraceFailure) : Json :=
  Json.mkObj (fields ctx ++ [("status", Json.str "rejected"), ("disposition", Json.str "refused"),
    ("reason", toJson failure.stage.reason.code), ("failing_prefix", toJson failure.atPrefix),
    ("failing_slot", toJson failure.stage.slot), ("prefixes", Json.arr #[]), ("trace", Json.arr #[])])

private def boundFields (bound : StageBound) : List (String × Json) :=
  [("maximum_width", rational bound.width), ("weighted_l1_upper_bound", rational bound.weightedL1)]

private def prefixRow (k : Nat) (bound : StageBound) : Json :=
  Json.mkObj (("prefix", toJson k) :: boundFields bound)

private def wordsJson (words : Array Float) : Json := toJson (words.map binaryWord)

private def enclosureJson {p : Nat} (value : Eval p) : Json :=
  match value.result with
  | .error _ => Json.null
  | .ok box => Json.arr #[rational box.lo, rational box.hi]

private def stepRow {cfg : Parameters} {k : Nat} {words : Array Float} {box : IntervalState cfg.method.workingPrecision}
    {saved : FV1DDriver.SavedStep Float} (step : CheckedStep cfg k words box saved) : Json :=
  let native := nativeStages cfg.method cfg.epsilonWord cfg.widthWord saved.dt saved.input
  let slots : Array Json := Array.ofFn fun i : Fin 5 =>
    let bound := step.reports.values[i.val]'(Nat.lt_of_lt_of_eq i.isLt step.reports.count.symm)
    let index := i.succ
    Json.mkObj ([("slot", toJson index.val), ("source", "reconstructed"),
      ("words", wordsJson native[index]), ("enclosures", toJson (step.enclosed.frame[index].map enclosureJson))] ++
      boundFields bound)
  Json.mkObj [("prefix", toJson k), ("dt_word", toJson (binaryWord saved.dt)),
    ("input_words", wordsJson saved.input), ("output_words", wordsJson saved.output), ("stages", Json.arr slots)]

private def traceRows {cfg : Parameters} {k : Nat} {words : Array Float} {box : IntervalState cfg.method.workingPrecision}
    {steps : List (FV1DDriver.SavedStep Float)} (trace : CheckedTrace cfg k words box steps) : List Json × List Json :=
  match trace with
  | .done => ([], [])
  | .next head tail =>
    let (prefixes, stages) := traceRows tail
    let final := head.reports.values[4]'(by rw [head.reports.count]; decide)
    (prefixRow k final :: prefixes, stepRow head :: stages)

def ready (ctx : RecordContext) {cfg : Parameters} {initial : Array Float}
    {steps : List (FV1DDriver.SavedStep Float)} (record : RunEvidence cfg initial steps) : Json :=
  let (prefixes, stages) := traceRows record.trace
  let boundCtx := { ctx with
    method := some cfg.method
    width := some cfg.widthWord
    regularization := some cfg.epsilonWord }
  Json.mkObj (fields boundCtx ++ [("status", Json.str "accepted"), ("disposition", Json.str "ready"), ("norm", Json.str "weighted-l1"),
    ("precision", toJson cfg.method.workingPrecision), ("width_budget", rational cfg.budgets.width),
    ("weighted_l1_budget", rational cfg.budgets.weightedL1), ("initial_words", wordsJson initial),
    ("prefixes", toJson (prefixRow 0 ⟨0, 0⟩ :: prefixes)), ("trace", toJson stages),
    ("word_encoding", Json.str "unsigned binary64 decimal strings"),
    ("reference", Json.str "real shared SSPRK3 with saved timesteps and decoded initial means")])

def issueMuscl (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (FV1DDriver.SavedStep Float)) : Except TraceFailure Json :=
  (checkMuscl cfg maxSteps initial steps).map (ready ctx)

/-- The issued row serializes the exact checked witness for the captured stages and prefixes. -/
theorem muscl_record_sound (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (FV1DDriver.SavedStep Float)) {row : Json}
    (issued : issueMuscl ctx cfg maxSteps initial steps = .ok row) :
    ∃ record : RunEvidence cfg initial steps, row = ready ctx record ∧
      cfg.method = .musclVanLeer ∧ record.trace.Sound cfg record.initialWords.real := by
  cases h : checkMuscl cfg maxSteps initial steps with
  | error why => simp [issueMuscl, h, Except.map] at issued
  | ok record =>
    simp only [issueMuscl, h, Except.map, Except.ok.injEq] at issued
    exact ⟨record, issued.symm, muscl_check_sound cfg maxSteps initial steps h⟩

def issueWeno (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (FV1DDriver.SavedStep Float)) : Except TraceFailure Json :=
  (checkWeno cfg maxSteps initial steps).map (ready ctx)

theorem weno_record_sound (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat) (initial : Array Float)
    (steps : List (FV1DDriver.SavedStep Float)) {row : Json}
    (issued : issueWeno ctx cfg maxSteps initial steps = .ok row) :
    ∃ record : RunEvidence cfg initial steps, row = ready ctx record ∧
      cfg.method = .wenoJS5 ∧ record.trace.Sound cfg record.initialWords.real := by
  cases h : checkWeno cfg maxSteps initial steps with
  | error why => simp [issueWeno, h, Except.map] at issued
  | ok record =>
    simp only [issueWeno, h, Except.map, Except.ok.injEq] at issued
    exact ⟨record, issued.symm, weno_check_sound cfg maxSteps initial steps h⟩

end CFDLean.Exec.FV.Contracts.HighOrderBinary64

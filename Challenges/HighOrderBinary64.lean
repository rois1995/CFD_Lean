import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Report

namespace CFDLean.Verification.HighOrderBinary64

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV1D
open E1.Interval (Eval EvalArray Enclosed collect collect_sound)
open CFDLean.Exec.FV.Contracts.HighOrderBinary64

theorem reference_uses_shared_tableau {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon width dt : α) (state : Array α) :
    (stages method epsilon width dt state)[5] =
      burgersStep (method.reconstruction epsilon) .ssprk3 (.uniform width) dt state :=
  CFDLean.Exec.FV.Contracts.HighOrderBinary64.reference_uses_shared_tableau method epsilon width dt state

theorem muscl_stage_cover {p : Nat} {dx dt : Eval p} {epsilon width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before branches after : StageAudit p} {box : Array E1.Interval.Dyadic}
    (hWidth : dx.Fits width) (hStep : dt.Fits step) (hInitial : EvalArray initial real)
    (success : intervalStages (musclIntervalFE dx dt before branches) after initial = .ok out)
    (slot : Fin 6) (collected : collect out[slot] = .ok box) :
    Enclosed box (stages .musclVanLeer epsilon width step real)[slot] :=
  collect_sound (muscl_stages_related hWidth hStep hInitial success slot) collected

theorem prefix_cover {cfg : Parameters} {k : Nat} {words : Array Float}
    {enclosure : IntervalState cfg.method.workingPrecision} {steps : List (FV1DDriver.SavedStep Float)}
    (trace : CheckedTrace cfg k words enclosure steps) {real : Array ℝ} (start : EvalArray enclosure real) :
    EvalArray trace.finalEnclosure (realPrefix cfg.method cfg.epsilon cfg.width real trace.times) := by
  induction trace generalizing real with
  | done => exact start
  | next head _ ih => exact ih (head.enclosed.encloses start 5)

theorem muscl_record_sound (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat)
    (initial : Array Float) (steps : List (FV1DDriver.SavedStep Float)) {row : Lean.Json}
    (issued : issueMuscl ctx cfg maxSteps initial steps = .ok row) :
    ∃ record : RunEvidence cfg initial steps, row = ready ctx record ∧
      cfg.method = .musclVanLeer ∧ record.trace.Sound cfg record.initialWords.real :=
  CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_record_sound ctx cfg maxSteps initial steps issued

theorem weno_stage_cover {p : Nat} {epsilon dx dt : Eval p} {regularization width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before after : StageAudit p} {box : Array E1.Interval.Dyadic}
    (hEpsilon : epsilon.Fits regularization) (hWidth : dx.Fits width) (hStep : dt.Fits step)
    (hInitial : EvalArray initial real)
    (success : intervalStages (wenoIntervalFE epsilon dx dt initial.size before) after initial = .ok out)
    (slot : Fin 6) (collected : collect out[slot] = .ok box) :
    Enclosed box (stages .wenoJS5 regularization width step real)[slot] :=
  collect_sound (weno_stages_related hEpsilon hWidth hStep hInitial success slot) collected

theorem weno_record_sound (ctx : RecordContext) (cfg : Parameters) (maxSteps : Nat)
    (initial : Array Float) (steps : List (FV1DDriver.SavedStep Float)) {row : Lean.Json}
    (issued : issueWeno ctx cfg maxSteps initial steps = .ok row) :
    ∃ record : RunEvidence cfg initial steps, row = ready ctx record ∧
      cfg.method = .wenoJS5 ∧ record.trace.Sound cfg record.initialWords.real :=
  CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound ctx cfg maxSteps initial steps issued

end CFDLean.Verification.HighOrderBinary64

import CFDLean.Exec.FV.Contracts.HighOrderBinary64.TraceEvidence

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.HighOrderBinary64 E1.Interval

private def demand (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def take {ε α : Type} [Repr ε] (label : String) (action : Except ε α) : IO α :=
  match action with
  | .ok value => pure value
  | .error why => throw (IO.userError s!"{label}: {repr why}")

private def saved (cfg : Parameters) (step : Float) (state : Array Float) : FV1DDriver.SavedStep Float :=
  ⟨1, step, step, 0, true, state, (nativeStages cfg.method cfg.epsilonWord cfg.widthWord step state)[5]⟩

private def expectStage {α : Type} (action : Except StageFailure α) (slot : Nat) (reason : Reason) : IO Unit :=
  match action with
  | .ok _ => throw (IO.userError "expected stage refusal")
  | .error why => demand (why.slot == slot && why.reason == reason) s!"unexpected stage refusal: {repr why}"

private def expectRun {α : Type} (action : Except TraceFailure α) (atPrefix slot : Nat)
    (reason : Reason) : IO Unit :=
  match action with
  | .ok _ => throw (IO.userError "expected prefix refusal")
  | .error why => demand (why.atPrefix == atPrefix && why.stage.slot == slot && why.stage.reason == reason)
      s!"unexpected prefix refusal: {repr why}"

private def point (q : ℚ) : Eval precision := ⟨singleton q⟩

private def caps : Budgets := ⟨1/274877906944, 1/274877906944⟩

def main : IO Unit := do
  let width : Float := 1/8
  let dt : Float := 1/1024
  let cfg ← take "MUSCL parameters" (parameters .musclVanLeer width 0 caps)
  let input : Array Float := #[1, 9/8, 5/4, 11/8, 3/2, 19/16, 17/16, 7/8]
  let step := saved cfg dt input
  let run ← take "rational van Leer fixture" (checkMuscl cfg 1 input [step])
  let ⟨method⟩ ← if h : cfg.method = .musclVanLeer then pure (PLift.up h)
    else throw (IO.userError "expected van Leer")
  let checked ← take "rational prefix witness" (checkStep cfg (musclBackend cfg method) 1 input
    run.initialWords.enclosure step)
  let bound := checked.reports.values.foldl (fun x y => max x y.weightedL1) 0
  demand (0 < bound) "nonzero weighted bound"
  let exact := {cfg with budgets := {cfg.budgets with weightedL1 := bound}}
  let half := {cfg with budgets := {cfg.budgets with weightedL1 := bound / 2}}
  let _ ← take "weighted budget equality" (checkMuscl exact 1 input [step])
  match checkMuscl half 1 input [step] with
  | .error why => demand (why.atPrefix == 1 && why.stage.reason == .interval .errorBudget) "half budget reason"
  | .ok _ => throw (IO.userError "half budget unexpectedly passed")
  let altered := {step with output := step.output.set! 2 (Float.ofBits (step.output[2]!.toBits + 1))}
  expectRun (checkMuscl half 1 input [altered]) 1 5 (.interval .wordBinding)
  let second := { saved cfg dt step.output with number := 2 }
  let frame := nativeStages cfg.method cfg.epsilonWord cfg.widthWord dt step.output
  let fe3 := frame[4]
  let changed := fe3.set! 2 (Float.ofBits (fe3[2]!.toBits + 1))
  let broken := frame.set 4 changed
  expectStage (checkStep cfg (musclBackend cfg method) 2 step.output checked.enclosed.frame[5] second (some broken))
    4 (.interval .wordBinding)
  let zero : Array (Eval precision) := #[point 1, point 1, point 1, point (17/16), point (9/8),
    point (5/4), point (19/16), point (7/8)]
  let _ ← take "certain zero at FE input zero" (audit .vanLeer zero)
  let straddle := zero.set! 0 (point 0) |>.set! 1 (point (1/2)) |>.set! 2
    ⟨round precision (1/2 - 1/(2^20)) (1/2 + 1/(2^20))⟩
  let action := musclIntervalFE (point (1/8)) (point (1/1024)) (fun _ _ => .ok ()) (fun _ _ => .ok ())
  expectStage (intervalStages action (fun _ _ => .ok ()) straddle) 1 (.interval .undecidedSign)
  let tiny := Float.ofBits 0x1a70000000000000
  let small : Array Float := #[0, tiny, 2 * tiny, 0, 0, 0, 0, 0]
  demand (tiny > 0 && tiny * tiny == 0) "subnormal van Leer guard underflow control"
  expectRun (checkMuscl cfg 1 small [saved cfg dt small]) 1 1 (.interval .undecidedSign)
  demand (E1.value (Float.ofBits 1) == some (1/(2^1074) : ℚ)) "least positive binary64 word"
  demand (E1.value (Float.ofBits 0x0010000000000000) == some (1/(2^1022) : ℚ)) "least positive normal word"
  demand (match checkBranch (point (1/16)) false with
    | .error .branchMismatch => true
    | _ => false) "injected native guard differs from positive real guard"
  let _ ← take "exact certificate CFL equality" (checkCfl cfg (1/16) 1)
  demand (match checkCfl cfg (1/16 + 1/(2^60)) 1 with
    | .error .certificateCfl => true
    | _ => false) "exact certificate CFL rejects a positive rational excess"
  let wenoPoint (x : ℚ) : Eval (Method.workingPrecision .wenoJS5) := ⟨singleton x⟩
  let weno := wenoIntervalFE (wenoPoint 0) (wenoPoint (1/8)) (wenoPoint (1/1024)) 8 (fun _ _ => .ok ())
  let collectSlot : StageAudit (Method.workingPrecision .wenoJS5) :=
    fun _ state => ((collect state).mapError .interval).map (fun _ => ())
  expectStage (intervalStages weno collectSlot (.replicate 8 (wenoPoint 1))) 1 (.interval .undefinedDivision)
  IO.println "HO64 interval, word, guard, denominator and budget controls passed"

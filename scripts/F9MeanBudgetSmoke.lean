import CFDLean.Exec.FV.Contracts.EulerHO.Driver

open Lean CFDLean.Exec CFDLean.Exec.FV.Contracts
open EulerBoundary EulerHO E1.Interval

private def field (value : Json) (name : String) : IO Json :=
  IO.ofExcept (value.getObjVal? name |>.mapError IO.userError)

private def require (valid : Bool) (message : String) : IO Unit := do
  unless valid do throw (IO.userError message)

private def ladderChecks : IO Unit := do
  let residual : EntropyCeiling := ⟨fun p => ⟨
    if p == 160 then round p (-1) 1
    else if p == 320 then .error .shape
    else round p 1 1⟩⟩
  let .error refusal := checkNonpositive residual true
    | throw (IO.userError "the strictly positive rung was accepted")
  require (refusal.reason == "entropy-budget-exceeded") "unexpected positive refusal"
  require (refusal.evidence.budgetRungs.map Prod.fst == #[160, 320, 640]) "rung order"
  require ((refusal.evidence.budgetRungs[1]?.map fun pair => pair.2.isOk) == some false)
    "evaluation error did not survive projection"
  let .error unrecorded := checkNonpositive residual
    | throw (IO.userError "the unrecorded decision changed")
  require (unrecorded.reason == refusal.reason && unrecorded.evidence.budgetRungs.isEmpty)
    "the historical consumer exposed diagnostic rungs"
  let .error inconclusive := checkNonpositive ⟨fun p => ⟨round p (-1) 1⟩⟩ true
    | throw (IO.userError "an unresolved rung was accepted")
  require (inconclusive.reason == "interval-inconclusive-entropy-budget" &&
    inconclusive.evidence.budgetRungs.map Prod.fst == #[160, 320, 640, 1024]) "exhaustion record"

private def publicationChecks : IO Unit := IO.FS.withTempDir fun directory => do
  let report := Json.mkObj [("kind", "f9-mean-budget-refusal-evidence-v1")]
  let path := directory / "diagnostic.json"
  F9Driver.publishRefusalReport path report
  let existing ← IO.FS.readFile path
  require ((Json.parse existing).toOption == some report) "disclosed report bytes"
  F9Driver.publishRefusalReport path (Json.mkObj [("kind", "mutation")])
  require ((← IO.FS.readFile path) == existing) "publisher overwrote an occupied destination"
  F9Driver.publishRefusalReport (path / "impossible.json") report
  require ((← IO.FS.readFile path) == existing &&
    !(← (directory / "diagnostic.json.part").pathExists)) "publication failure damaged the committed file"

def main : IO Unit := do
  ladderChecks
  publicationChecks
  let profiles : List (Nat × StageProfile) :=
    [(1,.stage), (1,.compact), (2,.stage), (2,.compact), (2,.spatial)]
  let sites : List (MeanBudgetSite × String) := [(.epoForward,"epo-forward"), (.classicLow,"classic-low")]
  let initial ← IO.ofExcept (Json.parse (← IO.FS.readFile "cases/f9/f9-physical-graded-line.json")
    |>.mapError IO.userError)
  let config ← IO.ofExcept (decodePhysicalStage 1 initial |>.mapError IO.userError)
  let zero := #v[(0 : ℚ), 0, 0, 0]
  let node : NodalEntropyData := ⟨(1, 0), 1, 1, zero, zero, none⟩
  let data : WeakBudgetData config.config 1 := {
    input := Vector.replicate _ zero
    output := Vector.replicate _ zero
    samples := Vector.replicate _ #[]
    interior := Vector.replicate _ #v[node]
    exterior := Vector.replicate _ none
    insideTransfer := Vector.replicate _ zero
    outsideTransfer := Vector.replicate _ zero }
  let .error (cell, inputRefusal) := checkWeakSeedEvidenceWithCacheRecorded data 1 #[1]
    | throw (IO.userError "the invalid input mean passed the EPO precheck")
  let outputAdmitted := admissibleQ config.config.gammaExact data.output[cell].get
  require (!outputAdmitted && !weakMeanDecisionRecorded inputRefusal outputAdmitted)
    "the input precheck was mistaken for a recorded mean decision"
  let unrecordedPrecheck : PhysicalRunFailure := ⟨0, ⟨inputRefusal, 0, some cell.val, false⟩⟩
  require (F9Driver.refusalReport .compact unrecordedPrecheck "case" "binary" |>.isNone)
    "the input precheck produced a diagnostic"
  require (weakMeanDecisionRecorded { reason := "infeasible-epo-mean" } outputAdmitted)
    "the output admissibility refusal lost its typed diagnostic"
  let base : PhysicalRunFailure := ⟨0, ⟨{ reason := "entropy-budget-exceeded" }, 0, some 1, false⟩⟩
  for (dimension, profile) in profiles do
    require (F9Driver.refusalReport profile base "case" "binary" |>.isNone) "missing time published"
    for (site, tag) in sites do
      let info : RefusalEvidence := { timeWord := some "0", meanBudget := some ⟨site,
        Json.mkObj [("dimension", toJson dimension), ("cell", toJson (1 : Nat))]⟩ }
      let located : PhysicalRunFailure := { base with stage := { base.stage with problem :=
        { base.stage.problem with evidence := info } } }
      let some report := F9Driver.refusalReport profile located "case" "binary"
        | throw (IO.userError "the typed mean refusal was lost")
      let payload ← field report "refusal_evidence"
      let mean ← field payload "mean_budget"
      require ((← field report "kind") == "f9-mean-budget-refusal-evidence-v1") "mean kind"
      require ((← field payload "profile") == toJson profile.evidence) "profile"
      require ((← field mean "dimension") == toJson dimension) "dimension"
      require ((← field mean "weak_mean_site") == toJson tag) "site"
      require ((← field report "guarantee") == toJson false) "diagnostic granted coverage"
    let legacy : PhysicalRunFailure := { base with stage := { base.stage with problem :=
      { base.stage.problem with evidence := { timeWord := some "0", pair := some (toJson "pair") } } } }
    let some report := F9Driver.refusalReport profile legacy "case" "binary"
      | throw (IO.userError "the historical pair report was lost")
    let payload ← field report "refusal_evidence"
    require ((← field report "kind") == "f9-refusal-evidence-v1") "historical pair kind"
    require ((← field payload "pair") == toJson "pair" &&
      (payload.getObjVal? "mean_budget").isOk == false) "mean key in the historical pair payload"

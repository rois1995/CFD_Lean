import CFDLean.Exec.FV.Contracts.EulerHO.Driver

open Lean CFDLean.Exec CFDLean.Exec.FV.Contracts
open EulerBoundary EulerHO

private def projectedSite (site : MeanBudgetSite) (profile : StageProfile) : Option String := do
  let problem : FaceFailure := {
    reason := "entropy-budget-exceeded"
    evidence := { timeWord := some "0", meanBudget := some ⟨site, Json.mkObj [("cell", toJson (0 : Nat))]⟩ } }
  let report ← F9Driver.refusalReport profile ⟨0, ⟨problem, 0, none, false⟩⟩ "case" "binary"
  guard ((report.getObjVal? "kind").toOption == some (.str "f9-reconstruction-budget-refusal-evidence-v1"))
  let payload ← (report.getObjVal? "refusal_evidence").toOption
  let observation ← (payload.getObjVal? "reconstruction_budget").toOption
  ((observation.getObjVal? "budget_site").bind Json.getStr?).toOption

#guard ([StageProfile.stage, .compact, .spatial].all fun profile =>
  [(.reconstructionLowWeak, "reconstruction-low-weak"),
    (.reconstructionConstantLow, "reconstruction-constant-low"),
    (.reconstructionHighUnavailable, "reconstruction-high-unavailable"),
    (.reconstructionSearchBaseline, "reconstruction-search-baseline"),
    (.reconstructionSelected, "reconstruction-selected")].all (fun (site, name) =>
      projectedSite site profile == some name))

private abbrev PairedFailure := String × Nat

private def global (mode : Nat) (factors : FaceFactors 1 0) :
    Except PairedFailure (Except PairedFailure Unit × Nat) :=
  if mode == 3 then .error ("fatal", 7)
  else if factors.interior[0] == 0 then
    .ok ((if mode == 1 then .error ("baseline", 0) else .ok ()), 0)
  else .ok (.error ("high", 1), 1)

private def localTest (mode : Nat) (factors : FaceFactors 1 0) (_ : FV.Indexed2D.Face 1 0) :
    Except PairedFailure (Except PairedFailure Unit × Nat) :=
  if mode == 2 || factors.interior[0] == 0 then .ok (.ok (), 2)
  else .ok (.error ("local", 2), 2)

#guard (match faceFactorPassObserving (global 0) (localTest 0) (.ok ()) id with
  | .ok result => result.choice.factors.interior == #v[(0 : ℚ)] &&
    result.choice.highFailure.map Prod.fst == some "high" && result.choice.full == ()
  | .error _ => false)

#guard (match faceFactorPassObserving (global 1) (localTest 1) (.ok ()) id with
  | .error ("baseline", 0) => true
  | _ => false)

#guard (match faceFactorPassObserving (global 2) (localTest 2) (.ok ()) id with
  | .error ("high", 1) => true
  | _ => false)

#guard (match faceFactorPassObserving (global 3) (localTest 3) (.ok ()) id with
  | .error ("fatal", 7) => true
  | _ => false)

#eval IO.FS.withTempDir fun directory => do
  let sidecar := Json.mkObj [("kind", "f9-reconstruction-budget-refusal-evidence-v1")]
  let path := directory / "observed.json"
  F9Driver.publishRefusalReport path sidecar
  let committed ← IO.FS.readFile path
  unless (Json.parse committed).toOption == some sidecar do
    throw (IO.userError "the reconstruction refusal was not published")
  F9Driver.publishRefusalReport path (Json.mkObj [("kind", "mutation")])
  F9Driver.publishRefusalReport (path / "impossible.json") sidecar
  unless (← IO.FS.readFile path) == committed && !(← (directory / "observed.json.part").pathExists) do
    throw (IO.userError "reconstruction refusal publication changed the original file")

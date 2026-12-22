import CFDLean.Exec.FV.Contracts.EulerHO.Driver

open Lean CFDLean.Exec.FV.Contracts
open EulerBoundary EulerHO

private def biasedLift {n : Nat} (u : Cells Float n) : PhysicalSamples NativeState 1 :=
  ⟨u.toArray.map fun mean =>
    let shifted : NativeState := #v[mean[0] + 1/4096, mean[1], mean[2], mean[3]]
    #v[⟨shifted, none, shifted⟩], #[]⟩

def main : IO Unit := do
  let read {α : Type} (value : Except String α) : IO α :=
    IO.ofExcept (value.mapError IO.userError)
  let input ← read (Json.parse (← IO.FS.readFile "cases/f9/f9-physical-graded-line.json"))
  let opts ← read (decodePhysicalStage 1 input)
  let sites ← read (PhysicalSites.line opts.config.mesh)
  let line ← read (CFDLean.Exec.FV.BoundedReconstruction.NormalLine.prepare false
    opts.config.mesh.exact.volume.toArray)
  let range : EpoRange opts.config.mesh.cells := boundedLineRange opts.config.gammaExact line
  for correction in [Correction.epo, .blend, .blendReconstruction] do
    let requested := { opts with scheme := { opts.scheme with correction } }
    let expected := if correction == .blendReconstruction then
      "blend-reconstruction-moment-mismatch" else "reconstruction-moment-mismatch"
    match runScheduled requested sites (pure ∘ biasedLift) integratePoint false (epoRange := some range) with
    | .error e =>
      unless e.step == 0 && e.stage.label == 0 && e.stage.problem.reason == expected do
        throw (IO.userError s!"{correction.name}: unexpected refusal {e.stage.problem.reason}")
    | .ok _ => throw (IO.userError s!"{correction.name}: accepted admissible samples with the wrong mean")

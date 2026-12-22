import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalReport
import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial
import CFDLean.Exec.FV.Contracts.EulerHO.BudgetEnclosure

/-! Apply one checked radial factor to every selected node owned by a cell. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Values)

structure RadialSelection {q : Nat} where
  applied : PhysicalSamples NativeState q
  raw : PhysicalSamples NativeState q
  corrections : Array Json
  blendEvidence : Option Json := none

private def factorJson (cell : Nat) (chosen : CheckedFactor (fun _ => RadialTrial))
    (trials : Array (FactorTrial FaceFailure)) : Json :=
  let bound := chosen.receipt.margin.elim .null fun (p, margin) =>
    if chosen.receipt.exactIdentity then
      blendIntervalJson (some p) (some margin) (some "same-entropy-record")
    else Json.mkObj [("precision_bits", toJson p), ("residual", boundsJson margin)]
  Json.mkObj [("cell", toJson cell), ("factor", toJson (toString chosen.value)),
    ("budget_check", bound), ("trials", .arr (trials.map fun trial =>
      Json.mkObj [("factor", toJson (toString trial.value)),
        ("refusal", toJson (trial.failure.map (·.reason)))]))]

def correctPhysicalSamples {n q : Nat} (gamma : ℚ) (dimension : Nat) (weights : Array ℚ)
    (u : Cells Float n) (raw : PhysicalSamples NativeState q)
    (range : Fin n → Except FaceFailure CoordinateRange)
    (budget : Fin n → Option InheritedEntropyBudget) :
    Except FaceFailure (RadialSelection (q := q)) := do
  unless raw.columns.size == n && raw.rows.size == (if dimension == 2 then n else 0) do
    throw { reason := "invalid-physical-sample-shape" }
  let mut columns := #[]
  let mut rows := #[]
  let mut report := #[]
  for cell in List.finRange n do
    let some x := raw.columns[cell.val]? | throw { reason := "missing-sample-column" }
    let y := raw.rows[cell.val]?.map (·.toArray) |>.getD #[]
    let (selected, trials) ← selectRadialWith gamma u[cell] weights (← range cell) (budget cell)
      (x.toArray ++ y)
    let groups := selected.receipt.groups
    let col ← (Multidimensional.NativeReplay.fitSize q (groups.extract 0 q)).mapError fun reason => { reason }
    columns := columns.push col
    if dimension == 2 then
      let row ← (Multidimensional.NativeReplay.fitSize q (groups.extract q (2*q))).mapError fun reason => { reason }
      rows := rows.push row
    report := report.push (factorJson cell.val selected trials)
  return ⟨⟨columns, rows⟩, raw, report, none⟩

end CFDLean.Exec.FV.Contracts.EulerHO

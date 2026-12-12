import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import CFDLean.Exec.FV.Periodic2DAdvectionRate
import CFDLean.Exec.FV.Periodic2DCompatibility

/-! Record the raw types of the active CFL claims after Lean elaboration. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in [
    `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_cellRates,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionRate_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionMaximumRate_eqGeneric] do
    let some (.thmInfo info) := env.find? name
      | throwError "Missing active periodic rate theorem {name}"
    let raw ← liftTermElabM <| withOptions (fun opts =>
      (opts.setBool `pp.notation false).setBool `pp.coercions false) do
        return toString (← PrettyPrinter.ppExpr info.type)
    let axioms ← collectAxioms name
    let record := Json.mkObj [("name", toJson name.toString), ("raw_type", toJson raw),
      ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString))]
    logInfo ("C3_PERIODIC_RATE " ++ record.compress)

import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import FV1DUnifiedDriver

/-! Record the FE callback statement and axioms in the original and current drivers. -/

open Lean Elab Command

run_cmd do
  let name := `FV1DDriver.evolveStep_fe_callback
  let some (.thmInfo info) := (← getEnv).find? name
    | throwError "Missing FP2 FE callback theorem"
  let printOptions (opts : Options) :=
    (opts.setBool `pp.notation false |>.setBool `pp.coercions false
      |>.setBool `pp.explicit true |>.setBool `pp.fullNames true)
  let type ← liftTermElabM <| withOptions printOptions do
    return toString (← PrettyPrinter.ppExpr info.type)
  let axioms ← collectAxioms name
  let record := Json.mkObj [
    ("name", toJson name.toString),
    ("type", toJson type),
    ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString))]
  logInfo ("FP2_FE_CALLBACK " ++ record.compress)

import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import CFDLean.Exec.FV.Indexed2DRefinement
import CFDLean.Exec.FV.Periodic2DAdvectionRate

/-! Record the periodic reconstruction bindings in each separately compiled tree. -/

open Lean Elab Command

private def common : List Name :=
  [`CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.tracesWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero,
    `CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_refines,
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_invariants,
    `CFDLean.Exec.FV.Periodic2D.burgersSSP_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersSSPWith_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEulerWith_zero,
    `CFDLean.Exec.FV.Periodic2D.burgersSSPWith_zero,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_cellRates,
    `CFDLean.Exec.FV.Periodic2D.advance_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionRate_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionMaximumRate_eqGeneric]

private def historical : List Name :=
  [`CFDLean.Exec.FV.Reconstruction2D.rawGradients_eqGeneric,
    `CFDLean.Exec.FV.Reconstruction2D.factors_eqGeneric,
    `CFDLean.Exec.FV.Reconstruction2D.reconstruct_eq_legacy,
    `CFDLean.Exec.FV.Reconstruction2D.supplied_eq_legacy,
    `CFDLean.Exec.FV.Reconstruction2D.traces_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.flux_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.transfers_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.tracesWith_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.advectionAdvance_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersAdvance_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersTransfersWith_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersAdvanceWith_eqGeneric]

private def live : List Name :=
  [`CFDLean.Exec.FV.Reconstruction2D.reconstruct_interior]

private def printType (type : Expr) (explicitArgs : Bool) : CommandElabM String :=
  liftTermElabM <| withOptions (fun opts =>
    let opts := (opts.setBool `pp.notation false).setBool `pp.coercions false
    if explicitArgs then (opts.setBool `pp.explicit true).setBool `pp.fullNames true else opts) do
    return toString (← PrettyPrinter.ppExpr type)

run_cmd do
  let env ← getEnv
  let archived := env.contains `CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients
  for name in common ++ (if archived then historical else live) do
    let some (.thmInfo info) := env.find? name
      | throwError "Missing periodic reconstruction theorem {name}"
    let axioms ← collectAxioms name
    let record := Json.mkObj [
      ("name", toJson name.toString),
      ("raw_type", toJson (← printType info.type false)),
      ("instance_type", toJson (← printType info.type true)),
      ("axioms", toJson (axioms.toList.mergeSort Name.lt |>.map Name.toString))]
    logInfo ("C3_PERIODIC_RECONSTRUCTION " ++ record.compress)

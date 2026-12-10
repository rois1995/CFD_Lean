import Lean
import FV2Main
import CFDLean.Exec.FV.Contracts.IndexedBalance
import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.SharedStep

open Lean Elab Command

private def requireIndependent (label : String) (roots : List Name)
    (retired : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut pending := roots
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    let userName := (privateToUserName? name).getD name
    if retired.any (·.isPrefixOf userName) then
      throwError "{label} depends on legacy declaration {name}"
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown declaration {name}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
    if let .recInfo recursor := info then
      pending := recursor.rules.flatMap (fun rule => rule.rhs.getUsedConstants.toList) ++ pending
    pending := (Compiler.getImplementedBy? env name).toList ++ pending
    let recursive := Compiler.mkUnsafeRecName name
    if env.contains recursive then
      pending := recursive :: pending
    let csimp ← liftCoreM <| Compiler.CSimp.replaceConstant? env
      (mkConst name (info.levelParams.map Level.param))
    pending := (csimp.map Expr.constName!).toList ++ pending
  logInfo m!"{label} closure passed for {seen.toList.length} declarations"

run_cmd
  requireIndependent "Indexed Euler driver, transfer, refinements and balance" [
    `CFDLean.Exec.Mesh2D.Euler.flux,
    `CFDLean.Exec.Mesh2D.Euler.flux_refines,
    `CFDLean.Exec.Mesh2D.Euler.euler_step_refines,
    `CFDLean.Exec.FV.Fixed2D.eulerTransfer,
    `CFDLean.Exec.FV.Fixed2D.eulerStep_refines,
    `CFDLean.Exec.FV.Contracts.indexed_euler_component_balance,
    mkPrivateNameCore `FV2Main `indexedRun] [`CFDLean.Exec.FV1D.face]

run_cmd
  requireIndependent "One-dimensional Euler interval stage fit and trajectory soundness" [
    `CFDLean.Exec.E1.Interval.sharedAuditedEulerStep_fits,
    `CFDLean.Exec.E1.Interval.checkSharedEuler_sound] [
    `CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.stepArray]

run_cmd
  requireIndependent "Periodic Burgers transfer and driver" [
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux, `FV2Driver.burgersPhysics] [
    `CFDLean.Exec.FV1D.burgers]

run_cmd
  requireIndependent "Burgers FE checker and real cell bound" [
    `CFDLean.Exec.E1.checkStep, `CFDLean.Exec.E1.sharedCheckStep_sound,
    `CFDLean.Exec.E1.real_shared_cell_bound] [`CFDLean.Exec.eulerStepArray]

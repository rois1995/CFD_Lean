import Lean
import FV2Main
import CFDLean.Exec.FV.Contracts.IndexedBalance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut pending := [
    `CFDLean.Exec.Mesh2D.Euler.flux,
    `CFDLean.Exec.Mesh2D.Euler.flux_refines,
    `CFDLean.Exec.Mesh2D.Euler.euler_step_refines,
    `CFDLean.Exec.FV.Fixed2D.eulerTransfer,
    `CFDLean.Exec.FV.Fixed2D.eulerStep_refines,
    `CFDLean.Exec.FV.Contracts.indexed_euler_component_balance,
    mkPrivateNameCore `FV2Main `indexedRun]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    if name == `CFDLean.Exec.FV1D.face then
      throwError "Indexed Euler still depends on the legacy 1D transfer"
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown declaration {name}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
    pending := (Compiler.getImplementedBy? env name).toList ++ pending
    let csimp ← liftCoreM <| Compiler.CSimp.replaceConstant? env
      (mkConst name (info.levelParams.map Level.param))
    pending := (csimp.map Expr.constName!).toList ++ pending
  logInfo m!"Indexed driver, Euler transfer, refinements and balance are independent of FV1D.face"

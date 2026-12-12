import Lean
import FVMain

/-! Check the production entry point and the FP3 checker together after legacy retirement. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let retired := [`CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.firstOrderArray, `CFDLean.Exec.FV1D.stepArray]
  let mut pending : List Name := [`main]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    let userName := (privateToUserName? name).getD name
    if retired.any (·.isPrefixOf userName) then
      throwError "fv1d certificate closure reaches retired declaration {name}"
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
  let required := [`CFDLean.Exec.FV.Contracts.Certification.collectGuarantees,
    `CFDLean.Exec.FV.Contracts.Certification.collectPrior,
    `CFDLean.Exec.FV.Contracts.APriori.prepareSSPRK3,
    `CFDLean.Exec.FV.Contracts.APriori.issuePreparedSSPRK3]
  for name in required do
    unless seen.contains name do
      throwError "fv1d certificate closure is missing {name}"
  logInfo m!"Production fv1d certificate closure passed for {seen.toList.length} declarations including {required}"

import Lean.Elab.Command
import Lean.Data.Json
import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.FV1DRefinement

/-! Run this check at the two pinned generic FV1D revisions. Import the archive
crosswalk at the proof revision to check the generated matchers in the kernel. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let pairs := [
    (`CFDLean.Verification.GenericFV1DArchiveCrosswalk.eulerStep_dispatch.match_6,
      `CFDLean.Exec.FV1D.eulerStep_dispatch.match_1),
    (`CFDLean.Verification.GenericFV1DArchiveCrosswalk.eulerStep_dispatch.match_3,
      `CFDLean.Exec.FV1D.eulerSelectedPair.match_1),
    (`CFDLean.Verification.GenericFV1DArchiveCrosswalk.eulerStep_dispatch.match_1,
      `CFDLean.Exec.FV1D.MeshOption.toWidths.match_1)]
  let archived := pairs.map Prod.snd ++ [
    `CFDLean.Exec.FV1D.face,
    `CFDLean.Exec.FV1D.firstOrderArray,
    `CFDLean.Exec.FV1D.stepArray,
    `CFDLean.Exec.FV1D.burgers,
    `CFDLean.Exec.FV.Periodic1D.advanceArray,
    `CFDLean.Exec.FV.rusanov,
    `CFDLean.FV1D.face]
  for name in archived do
    let some (.defnInfo decl) := env.find? name | throwError "Missing historical definition {name}"
    logInfo ("FV1D_DEFINITION " ++ (Json.mkObj [
      ("name", toJson name.toString),
      ("levels", toJson (decl.levelParams.map Name.toString)),
      ("type", toJson (reprStr decl.type)),
      ("value", toJson (reprStr decl.value))]).compress)
  if env.contains `CFDLean.Verification.GenericFV1DArchiveCrosswalk.eulerStep_dispatch then
    for (generated, historical) in pairs do
      let some (.defnInfo decl) := env.find? generated | throwError "Missing archived matcher {generated}"
      let levels := decl.levelParams.map Level.param
      let left := Expr.const generated levels
      let right := Expr.const historical levels
      let (type, proof) ← liftTermElabM do
        return (← Meta.mkEq left right, ← Meta.mkEqRefl left)
      liftCoreM <| Lean.addDecl (.thmDecl {
        name := generated.str "archiveIdentity"
        levelParams := decl.levelParams
        type := type
        value := proof })
      logInfo ("FV1D_MATCHER " ++ (toJson [generated.toString, historical.toString]).compress)

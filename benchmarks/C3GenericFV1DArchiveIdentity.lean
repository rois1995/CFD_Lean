import Lean.Elab.Command
import Lean.Data.Json
import CFDLean.Exec.FV.SpatialCompatibility
import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.FV1DRefinement
import CFDLean.Exec.UnifiedBurgersRefinement

/-! Run this check at the two pinned generic FV1D revisions. Import the archive
crosswalk at the proof revision to check the generated matchers in the kernel. -/

open Lean Elab Command

private def historicalTheorems : List Name :=
  [`CFDLean.Exec.FV1D.burgers_stepArray_eq_shared,
    `CFDLean.Exec.FV1D.burgers_stepArray_refines,
    `CFDLean.Exec.FV1D.eulerStep_dispatch,
    `CFDLean.Exec.FV1D.euler_refines,
    `CFDLean.Exec.burgersWenoSsprk2_refines,
    `CFDLean.Exec.burgersWenoSsprk3_refines,
    `CFDLean.Exec.burgersWenoStep_refines,
    `CFDLean.Exec.burgers_nonuniformStepArray_uniform,
    `CFDLean.Exec.euler_nonuniformStepArray_uniform]

private def declarationBody (info : ConstantInfo) : Json :=
  match info with
  | .defnInfo decl => toJson (reprStr decl.value)
  | .inductInfo decl => toJson (decl.ctors.map Name.toString)
  | .ctorInfo decl => toJson (decl.induct.toString, decl.cidx, decl.numParams, decl.numFields)
  | .recInfo decl => toJson (decl.k, decl.numParams, decl.numIndices, decl.numMotives, decl.numMinors,
      decl.rules.map fun rule => (rule.ctor.toString, rule.nfields, reprStr rule.rhs))
  | _ => Json.null

private def declarationDependencies (info : ConstantInfo) : List Name :=
  info.type.getUsedConstants.toList ++ match info with
  | .defnInfo decl => decl.value.getUsedConstants.toList
  | .inductInfo decl => decl.ctors
  | .ctorInfo decl => [decl.induct]
  | .recInfo decl => decl.all ++ decl.rules.flatMap fun rule => rule.ctor :: rule.rhs.getUsedConstants.toList
  | _ => []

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
    `CFDLean.Exec.FV1D.Compatibility.unitModel,
    `CFDLean.Exec.FV.Periodic1D.advanceArray,
    `CFDLean.Exec.FV.rusanov,
    `CFDLean.FV1D.face]
  let crosswalk := `CFDLean.Verification.GenericFV1DArchiveCrosswalk
  let atCrosswalk := env.contains (crosswalk.str "eulerStep_dispatch")
  if atCrosswalk then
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
  let typeRoots ← historicalTheorems.mapM fun name => do
    let target := if atCrosswalk then crosswalk.str name.getString! else name
    let some (.thmInfo info) := env.find? target | throwError "Missing historical theorem {target}"
    return info.type.getUsedConstants.toList
  let mut pending := archived ++ typeRoots.flatten
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    let name := ((pairs.find? (fun pair => pair.1 == name)).map Prod.snd).getD name
    if seen.contains name || !((`CFDLean).isPrefixOf ((privateToUserName? name).getD name)) then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing historical dependency {name}"
    logInfo ("FV1D_DEPENDENCY " ++ (Json.mkObj [
      ("name", toJson name.toString),
      ("levels", toJson (info.levelParams.map Name.toString)),
      ("type", toJson (reprStr info.type)),
      ("body", declarationBody info)]).compress)
    pending := declarationDependencies info ++ pending

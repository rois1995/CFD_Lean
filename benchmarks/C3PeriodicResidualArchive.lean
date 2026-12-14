import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms
import CFDLean.Exec.FV.Indexed2DRefinement

/-! Run this check against the pinned archive and the active periodic refinements.
The archive expands only the retired definitions and the private empty vector they
introduce. The active run reports the actual compiled statements for comparison. -/

open Lean Elab Command

private def equations : List (Name × String) :=
  [(`CFDLean.Exec.Mesh2D.PeriodicBurgers.scatterInterior, "scatterInterior_eq_scatter"),
   (`CFDLean.Exec.Mesh2D.PeriodicBurgers.residual, "burgersResidual_eq_scatter"),
   (`CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual, "advectionResidual_eq_scatter")]

private def comparisons : List (Name × String) :=
  [(`CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero, "burgersResidualWithZero"),
   (`CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine, "burgersResidualRefine"),
   (`CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine, "advectionResidualRefine"),
   (`CFDLean.Exec.FV.Periodic2D.advance_eqGeneric, "advanceEqGeneric"),
   (`CFDLean.Exec.FV.Periodic2D.advectionAdvance_eqGeneric, "advectionAdvanceEqGeneric"),
   (`CFDLean.Exec.FV.Periodic2D.burgersAdvance_eqGeneric, "burgersAdvanceEqGeneric"),
   (`CFDLean.Exec.FV.Periodic2D.burgersAdvanceWith_eqGeneric, "burgersAdvanceWithEqGeneric")]

private def unchanged : List Name :=
  [`CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines,
   `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines]

private def witnessName (suffix : String) : Name :=
  (`CFDLean.Verification.ContractsC3PeriodicResidualArchive).str suffix

private def retired (name : Name) : Bool :=
  equations.any fun (old, _) => old.isPrefixOf ((privateToUserName? name).getD name)

/-- Unfold the MUSCL empty boundary inside the residual expansions. Other private constants,
including the stage comparison's original boundary argument, retain their names. -/
private partial def substitute (env : Environment) (insideExpansion : Bool) (expr : Expr) : Expr :=
  expr.replace fun term =>
    match term.getAppFn with
    | .const name levels =>
      let isEmptyBoundary := insideExpansion &&
        privateToUserName? name == some `CFDLean.Exec.Mesh2D.PeriodicMUSCL.noBoundary
      if (equations.any (fun pair => pair.1 == name)) || isEmptyBoundary then
        match env.find? name with
        | some (.defnInfo decl) =>
          let args := term.getAppArgs.map (substitute env insideExpansion)
          some (substitute env true
            ((decl.value.instantiateLevelParams decl.levelParams levels).beta args))
        | _ => none
      else none
    | _ => none

private def rawType (expr : Expr) (explicitArgs : Bool := false) : CommandElabM String :=
  liftTermElabM <| withOptions (fun opts =>
    let opts := (opts.setBool `pp.notation false).setBool `pp.coercions false
    if explicitArgs then (opts.setBool `pp.explicit true).setBool `pp.fullNames true else opts) do
      return toString (← PrettyPrinter.ppExpr expr)

private def expressionAxioms (expr : Expr) : CommandElabM (List Name) := do
  let mut axioms : NameSet := {}
  for name in expr.getUsedConstants.toList do
    for axiomName in ← collectAxioms name do
      axioms := axioms.insert axiomName
  return axioms.toList.mergeSort Name.lt

private def addReflexivity (name : Name) (levels : List Name) (lhs rhs : Expr) :
    CommandElabM Unit := do
  let (type, proof) ← liftTermElabM do
    return (← Meta.mkEq lhs rhs, ← Meta.mkEqRefl lhs)
  liftCoreM <| Lean.addDecl (.thmDecl { name, levelParams := levels, type, value := proof })
  let some (.thmInfo checked) := (← getEnv).find? name
    | throwError "Missing kernel-checked equality {name}"
  let value := checked.value.consumeMData
  if !value.isAppOfArity ``Eq.refl 2 || value.appArg! != lhs then
    throwError "Expected Eq.refl applied to the original expression in {name}"

private def logRecord (fields : List (String × Json)) : CommandElabM Unit :=
  logInfo ("C3_PERIODIC_RESIDUAL " ++ (Json.mkObj fields).compress)

run_cmd do
  let env ← getEnv
  let archived := equations.all (fun pair => env.contains pair.1)
  if !archived then
    let leftover := env.constants.fold (fun found name _ => if retired name then some name else found)
      (none : Option Name)
    if let some name := leftover then
      throwError "Retired periodic residual declaration {name} in the active environment"
  if archived then
    for (old, label) in equations do
      let some (.defnInfo info) := env.find? old
        | throwError "Missing archived definition {old}"
      let lhs := mkConst old (info.levelParams.map Level.param)
      let rhs := substitute env false lhs
      if rhs == lhs || rhs.getUsedConstants.toList.any retired then
        throwError "Incomplete scatter substitution for {old}"
      let witness := witnessName label
      addReflexivity witness info.levelParams lhs rhs
      logRecord [("name", toJson old.toString), ("equation", toJson witness.toString)]
  for (name, label) in comparisons ++ unchanged.map (fun name => (name, "")) do
    let some (.thmInfo info) := env.find? name
      | throwError "Missing periodic refinement {name}"
    let raw ← rawType info.type
    if !archived || label.isEmpty then
      logRecord [("name", toJson name.toString), ("raw_type", toJson raw),
        ("instance_type", toJson (← rawType info.type true))]
    else
      let replacement := substitute env false info.type
      if replacement == info.type || replacement.getUsedConstants.toList.any retired then
        throwError "Incomplete proposition substitution for {name}"
      let equality := witnessName (label ++ "_proposition_eq")
      let transport := witnessName (label ++ "_transport")
      addReflexivity equality info.levelParams info.type replacement
      let levels := info.levelParams.map Level.param
      let value := mkApp4 (mkConst ``Eq.mp [.zero]) info.type replacement
        (mkConst equality levels) (mkConst name levels)
      liftCoreM <| Lean.addDecl (.thmDecl {
        name := transport, levelParams := info.levelParams, type := replacement, value })
      let some (.thmInfo checked) := (← getEnv).find? transport
        | throwError "Missing kernel-checked transport {transport}"
      let originalAxioms ← expressionAxioms info.type
      let replacementAxioms ← expressionAxioms checked.type
      let equalityAxioms ← collectAxioms equality
      let transportAxioms ← collectAxioms transport
      let inheritedProofAxioms ← collectAxioms name
      let equalityAllowed := originalAxioms ++ replacementAxioms
      if equalityAxioms.any (fun ax => !equalityAllowed.contains ax) ||
          transportAxioms.any (fun ax => !(equalityAllowed.contains ax || inheritedProofAxioms.contains ax)) then
        throwError "Additional axiom dependency in periodic crosswalk for {name}"
      logRecord [
        ("name", toJson name.toString), ("raw_type", toJson raw),
        ("equality", toJson equality.toString), ("transport", toJson transport.toString),
        ("replacement_raw_type", toJson (← rawType checked.type)),
        ("replacement_instance_type", toJson (← rawType checked.type true)),
        ("original_axioms", toJson (originalAxioms.map Name.toString)),
        ("replacement_axioms", toJson (replacementAxioms.map Name.toString)),
        ("equality_axioms", toJson (equalityAxioms.toList.mergeSort Name.lt |>.map Name.toString)),
        ("transport_axioms", toJson (transportAxioms.toList.mergeSort Name.lt |>.map Name.toString))]

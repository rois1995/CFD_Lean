import Lean
import CFDLean.Exec.E1.EulerIntervalTrajectory

open Lean Elab Command

private def externEntry : ExternEntry → Json
  | .adhoc backend => Json.arr #[toJson "adhoc", toJson backend.toString]
  | .inline backend pattern => Json.arr #[toJson "inline", toJson backend.toString, toJson pattern]
  | .standard backend symbol => Json.arr #[toJson "standard", toJson backend.toString, toJson symbol]
  | .opaque => toJson "opaque"

private def expressionNames (e : Expr) : NameSet := Id.run do
  let mut names : NameSet := {}
  let mut pending := [e]
  let mut visited : Std.HashSet Expr := {}
  while let current :: rest := pending do
    pending := rest
    if visited.contains current then continue
    visited := visited.insert current
    match current with
    | .const name _ => names := names.insert name
    | .proj name _ value =>
      names := names.insert name
      pending := value :: pending
    | .forallE _ domain body _ | .lam _ domain body _ => pending := domain :: body :: pending
    | .letE _ type value body _ => pending := type :: value :: body :: pending
    | .app fn arg => pending := fn :: arg :: pending
    | .mdata _ value => pending := value :: pending
    | _ => pure ()
  return names

private def inlineName : Compiler.InlineAttributeKind → String
  | .inline => "inline"
  | .noinline => "noinline"
  | .macroInline => "macro_inline"
  | .inlineIfReduce => "inline_if_reduce"
  | .alwaysInline => "always_inline"

run_cmd do
  let env ← getEnv
  let mut todo := [`CFDLean.Exec.E1.Interval.checkSharedEuler,
    `CFDLean.Exec.E1.Interval.sharedEulerFE_compiled, `CFDLean.Exec.E1.Interval.sharedEulerStep_compiled]
  let mut seen : NameSet := {}
  let mut definitions : Array (String × String) := #[]
  while let name :: tail := todo do
    todo := tail
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "missing {name}"
    let body := if info matches .thmInfo _ then none else info.value? true
    let expr := body.map (fun v => reprStr v) |>.getD ""
    let rules := match info with
      | .recInfo record => record.rules
      | _ => []
    let layout := match info with
      | .inductInfo decl =>
        Json.mkObj [("parameters", toJson decl.numParams), ("indices", toJson decl.numIndices),
          ("mutual", toJson (decl.all.map Name.toString)), ("constructors", toJson (decl.ctors.map Name.toString)),
          ("nested", toJson decl.numNested), ("recursive", toJson decl.isRec), ("reflexive", toJson decl.isReflexive)]
      | .ctorInfo decl =>
        Json.mkObj [("parent", toJson decl.induct.toString), ("index", toJson decl.cidx),
          ("parameters", toJson decl.numParams), ("fields", toJson decl.numFields)]
      | _ => Json.null
    match info with
    | .inductInfo decl => todo := decl.ctors ++ decl.all ++ todo
    | .ctorInfo decl => todo := decl.induct :: todo
    | _ => pure ()
    let encodedRules := rules.map fun r => (r.ctor.toString, r.nfields, reprStr r.rhs)
    let impl := Compiler.getImplementedBy? env name
    let csimp ← liftCoreM <| Compiler.CSimp.replaceConstant? env (mkConst name (info.levelParams.map Level.param))
    let unsafeRec := Compiler.mkUnsafeRecName name
    let recursiveImpl := if (env.find? unsafeRec).isSome then some unsafeRec else none
    let extern := (getExternAttrData? env name).map (fun d => d.entries.map externEntry)
    let metadata := Json.mkObj [("implemented_by", toJson (impl.map Name.toString)),
      ("csimp", toJson (csimp.map (fun replacement => replacement.constName!.toString))),
      ("unsafe_recursive_implementation", toJson (recursiveImpl.map Name.toString)),
      ("extern", toJson extern), ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
      ("universes", toJson (info.levelParams.map Name.toString)), ("layout", layout),
      ("inline", toJson ((Compiler.getInlineAttribute? env name).map inlineName)),
      ("specialize", toJson (Compiler.getSpecializationArgs? env name)),
      ("nospecialize", toJson (Compiler.hasNospecializeAttribute env name)),
      ("weak_specialize", toJson (Compiler.hasWeakSpecializeAttribute env name)),
      ("export", toJson ((getExportNameFor? env name).map Name.toString)),
      ("never_extract", toJson (hasNeverExtractAttribute env name))]
    definitions := definitions.push
      (name.toString, reprStr info.type ++ "\n" ++ expr ++ "\n" ++ reprStr encodedRules ++ "\n" ++ metadata.compress)
    todo := impl.toList ++ (csimp.map Expr.constName!).toList ++ recursiveImpl.toList ++ todo
    todo := (expressionNames info.type).toList ++ (body.map (fun v => (expressionNames v).toList)).getD [] ++ todo
    for rule in rules do
      todo := rule.ctor :: ((expressionNames rule.rhs).toList ++ todo)
  let rows := definitions.qsort (fun x y => x.1 < y.1) |>.map (fun (n,v) =>
    (Json.mkObj [("name",toJson n),("expression",toJson v)]).compress)
  logInfo m!"C3_CLOSURE {rows.size}"
  for row in rows do logInfo m!"C3_EXPR {row}"

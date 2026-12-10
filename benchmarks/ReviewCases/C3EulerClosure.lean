import Lean
import CFDLean.Exec.E1.EulerIntervalTrajectory

open Lean Elab Command

private def externEntry : ExternEntry → Json
  | .adhoc backend => Json.arr #[toJson "adhoc", toJson backend.toString]
  | .inline backend pattern => Json.arr #[toJson "inline", toJson backend.toString, toJson pattern]
  | .standard backend symbol => Json.arr #[toJson "standard", toJson backend.toString, toJson symbol]
  | .opaque => toJson "opaque"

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
    let encodedRules := rules.map fun r => (r.ctor.toString, r.nfields, reprStr r.rhs)
    let impl := Compiler.getImplementedBy? env name
    let csimp ← liftCoreM <| Compiler.CSimp.replaceConstant? env (mkConst name (info.levelParams.map Level.param))
    let unsafeRec := Compiler.mkUnsafeRecName name
    let recursiveImpl := if (env.find? unsafeRec).isSome then some unsafeRec else none
    let extern := (getExternAttrData? env name).map (fun d => d.entries.map externEntry)
    let metadata := Json.mkObj [("implemented_by", toJson (impl.map Name.toString)),
      ("csimp", toJson (csimp.map (fun replacement => replacement.constName!.toString))),
      ("unsafe_recursive_implementation", toJson (recursiveImpl.map Name.toString)),
      ("extern", toJson extern), ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial)]
    definitions := definitions.push
      (name.toString, reprStr info.type ++ "\n" ++ expr ++ "\n" ++ reprStr encodedRules ++ "\n" ++ metadata.compress)
    todo := impl.toList ++ (csimp.map Expr.constName!).toList ++ recursiveImpl.toList ++ todo
    todo := info.type.getUsedConstants.toList ++ (body.map (fun v => v.getUsedConstants.toList)).getD [] ++ todo
    for rule in rules do
      todo := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ todo)
  let rows := definitions.qsort (fun x y => x.1 < y.1) |>.map (fun (n,v) =>
    (Json.mkObj [("name",toJson n),("expression",toJson v)]).compress)
  logInfo m!"C3_CLOSURE {rows.size}"
  for row in rows do logInfo m!"C3_EXPR {row}"

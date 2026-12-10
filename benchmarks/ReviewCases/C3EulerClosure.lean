import Lean
import CFDLean.Exec.E1.EulerIntervalTrajectory

open Lean Elab Command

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
    definitions := definitions.push (name.toString, reprStr info.type ++ "\n" ++ expr ++ "\n" ++ reprStr encodedRules)
    todo := info.type.getUsedConstants.toList ++ (body.map (fun v => v.getUsedConstants.toList)).getD [] ++ todo
    for rule in rules do
      todo := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ todo)
  let rows := definitions.qsort (fun x y => x.1 < y.1) |>.map (fun (n,v) =>
    (Json.mkObj [("name",toJson n),("expression",toJson v)]).compress)
  logInfo m!"C3_CLOSURE {rows.size}"
  for row in rows do logInfo m!"C3_EXPR {row}"

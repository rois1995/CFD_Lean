import CaseFile.Expr

/-!
# Case-file schema, version 1

Trusted driver code outside the proofs. This module decodes a case file (`docs/guides/case-files.md`) with
`Lean.Data.Json` into typed structures. Unknown keys are rejected at every level, and every error names the JSON path
of the offending field. Numbers are converted to binary64 with correct rounding from their exact decimal value.

The `scheme` and `time` sections are only decoded and validated here. Whether a combination can run is decided by the
driver.
-/
namespace CaseFile
open Lean

/-- A source expression and its checked form. -/
structure Field where
  source : String
  expr : Expr.Expr

/-- A constant and its binary64 value. -/
structure Constant where
  name : String
  source : String
  value : Float

inductive Model
  | burgers
  | euler (gamma : Float)
  | advection (velocity : Float)

inductive Grading
  | uniform
  | geometric (ratio : Float)
  | widths (values : Array Float)
  | map (field : Field)

inductive Sampling
  | center
  | gauss (points : Nat)
  | composite (subcells points : Nat)

/-- Fields of an initial condition or exact solution. Euler fields are primitive variables. -/
inductive Fields
  | burgers (u : Field)
  | euler (density velocity pressure : Field)

structure Condition where
  sampling : Sampling
  fields : Fields

inductive Reconstruction
  | firstOrder
  | muscl (limiter : String)
  | weno (epsilon : Float)

inductive BurgersFlux
  | rusanov
  | hll
  deriving BEq

def BurgersFlux.name : BurgersFlux → String
  | .rusanov => "rusanov"
  | .hll => "hll"

inductive InvariantDomain where
  | burgersCheck (lo hi : Float)
  | burgersScale (lo hi : Float)
  | eulerCheck
  deriving Repr

def InvariantDomain.mode : InvariantDomain → String
  | .burgersScale .. => "scale"
  | _ => "check"

def InvariantDomain.claims : InvariantDomain → List String
  | .burgersCheck .. => ["BLK-HO-FE", "BLK-HO-PATH", "BLK-HO-MUSCL"]
  | .burgersScale .. => ["BLK-HO-FE", "BLK-HO-PATH", "BLK-HO-WENO"]
  | .eulerCheck => ["BLK-HO-FE", "BLK-HO-PATH", "BLK-HO-EULER"]

def InvariantDomain.certificateReason : String := "unsupported-invariant-domain-reconstruction"

inductive Stop
  | finalTime (t : Float)
  | steps (n : Nat)

def defaultCflMax : Float := 1

structure Time where
  integrator : String
  cfl : Float
  cflMax : Float
  policy : String
  stop : Stop

/-- A decoded case. -/
structure Case where
  description : Option String
  model : Model
  constants : Array Constant
  cells : Nat
  grading : Grading
  initial : Condition
  exact : Option Condition
  scheme : Reconstruction
  flux : Option BurgersFlux := none
  invariantDomain : Option InvariantDomain := none
  time : Time
  snapshotEvery : Option Nat

/-- Upper limit on the number of cells, so that a typo fails cleanly instead of exhausting memory. -/
def maxCells : Nat := 10 ^ 7

/-- Upper limit on `cells × quadrature points per cell` for one condition. -/
def maxPoints : Nat := 10 ^ 8

/-- Quadrature points per cell of a sampling rule. -/
def Sampling.pointsPerCell : Sampling → Nat
  | .center => 1
  | .gauss n => n
  | .composite m n => m * n

def limiters : List String := ["none", "minmod", "mc", "superbee", "vanleer", "vanalbada", "barth-jespersen"]
def integrators : List String := ["fe", "ssprk2", "ssprk3"]

/-! ## Decoding helpers -/

abbrev D := Except String

private def err {α : Type} (path msg : String) : D α := throw s!"{path}: {msg}"

/-- A JSON object at `path` whose keys were checked against an allowed list. -/
structure Obj where
  path : String
  kvs : List (String × Json)

private def kind (j : Json) : String := match j with
  | .null => "null"
  | .bool _ => "a boolean"
  | .num _ => "a number"
  | .str _ => "a string"
  | .arr _ => "an array"
  | .obj _ => "an object"

/-- Decode an object and reject keys outside `allowed`. `foreign` gives a dedicated message for known keys that are
not allowed here. -/
def obj (path : String) (j : Json) (allowed : List String) (foreign : String → Option String := fun _ => none) :
    D Obj := do
  let .obj m := j | err path s!"expected an object, found {kind j}"
  let kvs := m.toList
  for (k, _) in kvs do
    if !allowed.contains k then
      match foreign k with
      | some msg => err s!"{path}.{k}" msg
      | none => err s!"{path}.{k}" "unknown key"
  return ⟨path, kvs⟩

def Obj.get? (o : Obj) (k : String) : Option Json := o.kvs.lookup k

def Obj.req (o : Obj) (k : String) : D Json :=
  match o.get? k with
  | some j => pure j
  | none => err s!"{o.path}.{k}" "missing required key"

def Obj.at (o : Obj) (k : String) : String := s!"{o.path}.{k}"

def str (path : String) (j : Json) : D String := match j with
  | .str s => pure s
  | _ => err path s!"expected a string, found {kind j}"

def number (path : String) (j : Json) : D Float := match j with
  | .num n =>
    let x := ofJsonNumber n
    if x.isFinite then pure x else err path "number is out of the binary64 range"
  | _ => err path s!"expected a number, found {kind j}"

def positive (path : String) (j : Json) : D Float := do
  let x ← number path j
  if x > 0 then pure x else err path "must be greater than zero"

def natAtLeast (path : String) (lo : Nat) (j : Json) : D Nat := match j with
  | .num n => match jsonNumberInt? n with
    | some i => if i ≥ lo then pure i.toNat else err path s!"must be an integer >= {lo}"
    | none => err path s!"must be an integer >= {lo}"
  | _ => err path s!"expected an integer, found {kind j}"

def choice (path : String) (options : List String) (j : Json) : D String := do
  let s ← str path j
  if options.contains s then pure s else err path s!"must be one of {", ".intercalate options}, found '{s}'"

def expression (path : String) (scope : Expr.Scope) (j : Json) : D Field := do
  let s ← str path j
  match Expr.parse scope s with
  | .ok e => pure ⟨s, e⟩
  | .error e => err path e.render

/-! ## Sections -/

def decodeModel (j : Json) : D Model := do
  let path := "$.model"
  let .obj m := j | err path s!"expected an object, found {kind j}"
  let name ← match m.toList.lookup "name" with
    | some n => choice s!"{path}.name" ["burgers", "euler", "advection"] n
    | none => err s!"{path}.name" "missing required key"
  if name == "burgers" then
    _ ← obj path j ["name"] fun k => if k == "gamma" then some "gamma is only used by the euler model" else none
    return .burgers
  if name == "advection" then
    let o ← obj path j ["name", "velocity"]
    return .advection (← number (o.at "velocity") (← o.req "velocity"))
  let o ← obj path j ["name", "gamma"]
  let g ← number (o.at "gamma") (← o.req "gamma")
  if g > 1 then return .euler g else err (o.at "gamma") "must be greater than one"

def decodeConstants (j : Json) : D (Array Constant) := do
  let .arr items := j | err "$.constants" s!"expected an array, found {kind j}"
  let mut out : Array Constant := #[]
  for h : i in [0:items.size] do
    let o ← obj s!"$.constants[{i}]" items[i] ["name", "value"]
    let name ← str (o.at "name") (← o.req "name")
    if !Expr.isIdentifier name then err (o.at "name") s!"'{name}' is not an identifier [A-Za-z_][A-Za-z0-9_]*"
    if Expr.reserved.contains name then err (o.at "name") s!"'{name}' is a reserved word"
    if out.any (·.name == name) then err (o.at "name") s!"duplicate constant '{name}'"
    let f ← expression (o.at "value") (.constants (out.map (·.name))) (← o.req "value")
    let v := Expr.eval { consts := out.map (·.value) } f.expr
    if !v.isFinite then err (o.at "value") "value is not finite"
    out := out.push ⟨name, f.source, v⟩
  return out

def decodeGrading (consts : Array String) (j : Json) : D Grading := do
  let path := "$.mesh.grading"
  let .obj m := j | err path s!"expected an object, found {kind j}"
  let k ← match m.toList.lookup "kind" with
    | some k => choice s!"{path}.kind" ["uniform", "geometric", "widths", "map"] k
    | none => err s!"{path}.kind" "missing required key"
  match k with
  | "uniform" => _ ← obj path j ["kind"]; return .uniform
  | "geometric" =>
    let o ← obj path j ["kind", "ratio"]
    return .geometric (← positive (o.at "ratio") (← o.req "ratio"))
  | "widths" =>
    let o ← obj path j ["kind", "values"]
    let .arr vs ← o.req "values" | err (o.at "values") "expected an array of numbers"
    let mut ws := #[]
    for h : i in [0:vs.size] do
      ws := ws.push (← number s!"{o.at "values"}[{i}]" vs[i])
    return .widths ws
  | _ =>
    let o ← obj path j ["kind", "expression"]
    return .map (← expression (o.at "expression") (.grading consts) (← o.req "expression"))

def decodeSampling (path : String) (j : Json) : D Sampling := do
  let .obj m := j | err path s!"expected an object, found {kind j}"
  let k ← match m.toList.lookup "kind" with
    | some k => choice s!"{path}.kind" ["center", "gauss", "composite"] k
    | none => err s!"{path}.kind" "missing required key"
  let points (o : Obj) : D Nat := do
    let n ← natAtLeast (o.at "points") 1 (← o.req "points")
    if n ≤ 8 then pure n else err (o.at "points") "must be an integer from 1 to 8"
  match k with
  | "center" => _ ← obj path j ["kind"]; return .center
  | "gauss" =>
    let o ← obj path j ["kind", "points"]
    return .gauss (← points o)
  | _ =>
    let o ← obj path j ["kind", "subcells", "points"]
    let m ← natAtLeast (o.at "subcells") 1 (← o.req "subcells")
    if m > maxPoints then err (o.at "subcells") s!"must be at most {maxPoints}"
    return .composite m (← points o)

def decodeCondition (path : String) (model : Model) (scope : Expr.Scope) (j : Json) : D Condition := do
  let burgersKeys := ["u"]
  let eulerKeys := ["density", "velocity", "pressure"]
  let (own, other, name) := match model with
    | .burgers => (burgersKeys, eulerKeys, "burgers")
    | .advection _ => (burgersKeys, eulerKeys, "advection")
    | .euler _ => (eulerKeys, burgersKeys, "euler")
  let o ← obj path j ("sampling" :: own) fun k =>
    if other.contains k then some s!"not a field of the {name} model" else none
  let sampling ← decodeSampling (o.at "sampling") (← o.req "sampling")
  let field (k : String) : D Field := do expression (o.at k) scope (← o.req k)
  let fields ← match model with
    | .burgers | .advection _ => pure (.burgers (← field "u"))
    | .euler _ => pure (.euler (← field "density") (← field "velocity") (← field "pressure"))
  return ⟨sampling, fields⟩

def decodeScheme (j : Json) : D Reconstruction := do
  let path := "$.scheme"
  let .obj m := j | err path s!"expected an object, found {kind j}"
  let r ← match m.toList.lookup "reconstruction" with
    | some r => choice s!"{path}.reconstruction" ["first-order", "muscl", "weno-js5"] r
    | none => err s!"{path}.reconstruction" "missing required key"
  let foreign (k : String) : Option String :=
    if k == "limiter" then some "limiter is only used with muscl reconstruction"
    else if k == "weno_epsilon" then some "weno_epsilon is only used with weno-js5 reconstruction" else none
  match r with
  | "first-order" => _ ← obj path j ["reconstruction", "flux", "invariant_domain"] foreign; return .firstOrder
  | "muscl" =>
    let o ← obj path j ["reconstruction", "limiter", "flux", "invariant_domain"] foreign
    -- Without a limiter, MUSCL is unlimited (`none`), as in the unified fv1d interface.
    match o.get? "limiter" with
    | some l => return .muscl (← choice (o.at "limiter") limiters l)
    | none => return .muscl "none"
  | _ =>
    let o ← obj path j ["reconstruction", "weno_epsilon", "flux", "invariant_domain"] foreign
    match o.get? "weno_epsilon" with
    | some e => return .weno (← positive (o.at "weno_epsilon") e)
    | none => return .weno 1e-6

def decodeBurgersFlux (j : Option Json) (burgers : Bool)
    (reconstruction : Reconstruction) : D (Option BurgersFlux) := do
  let some value := j | return none
  let path := "$.scheme.flux"
  unless burgers do err path "flux selection is only available for Burgers"
  let name ← choice path ["rusanov", "hll"] value
  if name == "rusanov" then return some .rusanov
  match reconstruction with
  | .firstOrder => return some .hll
  | _ => err path "hll requires first-order reconstruction"

def decodeInvariantDomain (j : Json) (model : String) (reconstruction : Reconstruction)
    (periodicUniform : Bool) : D (Option InvariantDomain) := do
  let some value := (j.getObjVal? "invariant_domain").toOption | return none
  let path := "$.scheme.invariant_domain"
  unless periodicUniform do err path "requires a uniform periodic line or a zero-shear Cartesian mesh"
  unless model == "burgers" || model == "euler" do err path "only available for Burgers and Euler"
  let keys := if model == "burgers" then ["mode", "bounds"] else ["mode"]
  let o ← obj path value keys
  let mode ← choice (o.at "mode") ["check", "scale"] (← o.req "mode")
  match model, reconstruction, mode with
  | "euler", .muscl _, "check" | "euler", .weno _, "check" => return some .eulerCheck
  | "burgers", .muscl limiter, "check" =>
    if limiter == "none" then err "$.scheme.limiter" "invariant-domain checking requires a bounded limiter"
  | "burgers", .weno _, "scale" => pure ()
  | _, _, _ => err (o.at "mode") "use check for Burgers MUSCL and Euler MUSCL/WENO, or scale for Burgers WENO"
  let .arr #[l, r] ← o.req "bounds" | err (o.at "bounds") "expected [lo, hi]"
  let lo ← number (o.at "bounds[0]") l
  let hi ← number (o.at "bounds[1]") r
  if hi < lo then err (o.at "bounds") "expected lo ≤ hi"
  return some (if mode == "scale" then .burgersScale lo hi else .burgersCheck lo hi)

def checkContractCfl (time : Time) : D Unit := do
  if time.cflMax > 1 then err "$.time.cfl_max" "must be at most 1 for the selected flux path"

def checkInvariantDomainCfl (time : Time) : D Unit := do
  if time.cflMax > 1 then err "$.time.cfl_max" "must be at most 1 for invariant-domain reconstruction"

def decodeTime (j : Json) : D Time := do
  let o ← obj "$.time" j ["integrator", "cfl", "cfl_max", "policy", "final_time", "steps"]
  let integrator ← choice (o.at "integrator") integrators (← o.req "integrator")
  let cfl ← positive (o.at "cfl") (← o.req "cfl")
  let cflMax ← match o.get? "cfl_max" with
    | some value => positive (o.at "cfl_max") value
    | none => pure defaultCflMax
  if cfl > cflMax then err (o.at "cfl_max") "must be greater than or equal to $.time.cfl"
  let policy ← match o.get? "policy" with
    | some p => choice (o.at "policy") ["fixed", "adaptive"] p
    | none => pure "fixed"
  let stop ← match o.get? "final_time", o.get? "steps" with
    | some t, none => pure (.finalTime (← positive (o.at "final_time") t))
    | none, some n =>
      if policy != "fixed" then err (o.at "steps") "steps is only allowed with the fixed policy"
      pure (.steps (← natAtLeast (o.at "steps") 0 n))
    | some _, some _ => err "$.time" "give exactly one of final_time and steps, not both"
    | none, none => err "$.time" "give exactly one of final_time and steps"
  return ⟨integrator, cfl, cflMax, policy, stop⟩

/-- Decode a case file from its JSON text. -/
def decode (text : String) : D Case := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => err "$" s!"invalid JSON: {e}"
  let o ← obj "$" j ["schema_version", "description", "model", "constants", "mesh", "initial_condition",
    "exact_solution", "scheme", "time", "output"]
  let version ← natAtLeast (o.at "schema_version") 0 (← o.req "schema_version")
  if version != 1 then err (o.at "schema_version") s!"unsupported schema version {version}; this reader supports 1"
  let description ← (o.get? "description").mapM (str (o.at "description"))
  let model ← decodeModel (← o.req "model")
  let constants ← match o.get? "constants" with
    | some c => decodeConstants c
    | none => pure #[]
  let names := constants.map (·.name)
  let mesh ← obj (o.at "mesh") (← o.req "mesh") ["cells", "grading"]
  let cells ← natAtLeast (mesh.at "cells") 1 (← mesh.req "cells")
  if cells > maxCells then err (mesh.at "cells") s!"must be at most {maxCells}"
  let grading ← decodeGrading names (← mesh.req "grading")
  let initial ← decodeCondition (o.at "initial_condition") model (.initial names) (← o.req "initial_condition")
  let exact ← (o.get? "exact_solution").mapM (decodeCondition (o.at "exact_solution") model (.exact names))
  let schemeJson ← o.req "scheme"
  let scheme ← decodeScheme schemeJson
  let isBurgers := match model with | .burgers => true | _ => false
  let flux ← decodeBurgersFlux (schemeJson.getObjVal? "flux").toOption isBurgers scheme
  let modelName := match model with | .burgers => "burgers" | .euler _ => "euler" | .advection _ => "advection"
  let uniform := match grading with | .uniform => true | _ => false
  let invariantDomain ← decodeInvariantDomain schemeJson modelName scheme uniform
  if let .muscl "barth-jespersen" := scheme then
    match grading with
    | .uniform => pure ()
    | _ => throw "$.scheme.limiter: Barth–Jespersen requires uniform 1D grading"
    if let .advection _ := model then
      throw "$.scheme.limiter: Barth–Jespersen is available for Burgers and Euler in 1D"
  let time ← decodeTime (← o.req "time")
  if flux == some .hll then checkContractCfl time
  if invariantDomain.isSome then checkInvariantDomainCfl time
  let snapshotEvery ← match o.get? "output" with
    | none => pure none
    | some out => do
      let oo ← obj (o.at "output") out ["snapshot_every"]
      (oo.get? "snapshot_every").mapM (natAtLeast (oo.at "snapshot_every") 1)
  return { description, model, constants, cells, grading, initial, exact, scheme, flux, invariantDomain, time, snapshotEvery }

end CaseFile

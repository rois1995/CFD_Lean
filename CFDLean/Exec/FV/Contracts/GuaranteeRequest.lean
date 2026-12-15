import CFDLean.Exec.FV.Contracts.ShadowEvidence
import CaseFile.Sha256
import CFDLean.Exec.FV.Contracts.APrioriRequest

namespace CFDLean.Exec.FV.Contracts.Certification

open Lean E1 E1.Interval

def Family.key : Family → String
  | .burgersDyadic => "burgers-dyadic"
  | .musclDyadic => "burgers-muscl-dyadic"
  | .eulerDyadic => "euler-dyadic"
  | .burgersShadow => "burgers-shadow"

def families : List Family := [.burgersDyadic, .musclDyadic, .eulerDyadic, .burgersShadow]

structure DyadicRequest where
  precision : Nat
  limits : Limits

structure ShadowRequest where
  precision : Nat
  budget : ℚ
  norm : Shadow.NormClaim
  normName : String
  centers : ShadowCenters

inductive APrioriSelection where
  | probe
  | invalidShape
  | fields (maxSteps : Option Nat) (parameters : Except APriori.Failure APriori.Request)

structure GuaranteeRequest where
  digest : String
  source : Json
  burgers : Option DyadicRequest
  muscl : Option DyadicRequest
  euler : Option DyadicRequest
  shadow : Option ShadowRequest
  aPriori : Option APrioriSelection

private def budgetAt (o : CaseFile.Obj) (key : String) : Except String ℚ := do
  let value ← CaseFile.str (o.at key) (← o.req key)
  let problem := s!"{o.at key}: expected a nonnegative integer or rational N/D"
  if let some n := value.toNat? then return (n : ℚ)
  let [n, d] := value.splitOn "/" | throw problem
  let some numerator := n.toNat? | throw problem
  let some (denominator+1) := d.toNat? | throw problem
  return Rat.divInt numerator (denominator+1)

def highOrderRequestKey : String := "burgers-high-order-weighted-l1"

structure HighOrderRequest where
  precision : Nat
  widthBudget : ℚ
  weightedBudget : ℚ
  maxSteps : Nat

private def highOrderRequest (j : Json) : Except String HighOrderRequest := do
  let path := "$.methods." ++ highOrderRequestKey
  let fields ← CaseFile.obj path j ["precision", "width_budget", "weighted_l1_budget", "max_steps"]
  return ⟨← CaseFile.natAtLeast (fields.at "precision") 0 (← fields.req "precision"),
    ← budgetAt fields "width_budget", ← budgetAt fields "weighted_l1_budget",
    ← CaseFile.natAtLeast (fields.at "max_steps") 0 (← fields.req "max_steps")⟩

def GuaranteeRequest.highOrder (request : GuaranteeRequest) : Option HighOrderRequest := do
  let methods ← (request.source.getObjVal? "methods").toOption
  let entry ← (methods.getObjVal? highOrderRequestKey).toOption
  (highOrderRequest entry).toOption

private def dyadicRequest (path : String) (j : Json) : Except String DyadicRequest := do
  let o ← CaseFile.obj path j ["precision", "width_budget", "error_budget"]
  return ⟨← CaseFile.natAtLeast (o.at "precision") 0 (← o.req "precision"),
    ⟨← budgetAt o "width_budget", ← budgetAt o "error_budget"⟩⟩

private def centerFrame (frame : Json) : Except String (Array Int) := do
  (← frame.getArr?).mapM fun j => do
    if let .str s := j then
      let some i := s.toInt? | throw "invalid integer center"
      return i
    fromJson? j

private def shadowRequest (path : String) (j : Json) : Except String ShadowRequest := do
  let o ← CaseFile.obj path j ["precision", "budget", "norm", "producer", "initial_center", "centers"]
  let norm ← CaseFile.str (o.at "norm") (← o.req "norm")
  let producer ← CaseFile.choice (o.at "producer") ["internal", "external"] (← o.req "producer")
  let centers ← if producer == "external" then do
      let first ← centerFrame (← o.req "initial_center")
      let frames ← (← (← o.req "centers").getArr?).mapM centerFrame
      pure (ShadowCenters.external first frames)
    else do
      if (o.get? "initial_center").isSome || (o.get? "centers").isSome then
        throw s!"{path}: supplied centers require an external producer"
      pure .internal
  return ⟨← CaseFile.natAtLeast (o.at "precision") 0 (← o.req "precision"), ← budgetAt o "budget",
    (if norm == "weighted-l1" then .weightedL1 else .unsupported), norm, centers⟩

def parseGuarantees (bytes : ByteArray) : Except String GuaranteeRequest := do
  let some s := String.fromUTF8? bytes | throw "guarantees file is not valid UTF-8"
  let selected ← Std.Internal.Parsec.String.Parser.run FP2RequestLex.select s
  let sanitized ← match selected with
    | none | some ⟨_, _, .probe⟩ => pure s
    | some entry =>
      if bytes.size > 128 * 1024 * 1024 then throw "a-priori guarantees request exceeds the byte limit"
      let some sanitized := String.fromUTF8? (FP2RequestLex.sanitized bytes entry)
        | throw "guarantees file is not valid UTF-8"
      pure sanitized
  let j ← Json.parse sanitized
  let (prior, source) := match selected with
    | none => (none, j)
    | some ⟨_, _, .probe⟩ => (some APrioriSelection.probe, j)
    | some ⟨_, _, .invalid⟩ => (some .invalidShape, j)
    | some ⟨_, _, .fields fields⟩ =>
      let raw : FP2RequestValues.Raw := ⟨fields.getD "amplitude_word" "", fields.getD "timestep_cap_word" "",
        fields.getD "max_steps" "", fields.getD "error_budget" ""⟩
      let steps := FP2RequestValues.steps raw
      let parameters := FP2RequestValues.validate raw steps
      let entry := some (APrioriSelection.fields steps.toOption parameters)
      match parameters with
      | .error _ => (entry, j)
      | .ok _ =>
        let content := Json.mkObj (fields.toList.map fun (name, value) => (name, toJson value))
        let methods := (j.getObjVal? "methods").toOption.getD Json.null
        (entry, j.setObjVal! "methods" (methods.setObjVal! "a-priori" content))
  let o ← CaseFile.obj "$" j ["schema_version", "methods"]
  let v ← CaseFile.natAtLeast "$.schema_version" 0 (← o.req "schema_version")
  if v != 1 then throw "$.schema_version: unsupported guarantees schema"
  let methods ← CaseFile.obj "$.methods" (← o.req "methods") ("a-priori" :: highOrderRequestKey :: families.map Family.key)
  let _ ← (methods.get? highOrderRequestKey).mapM highOrderRequest
  let dyadic := fun (f : Family) => (methods.get? f.key).mapM (dyadicRequest (methods.at f.key))
  return ⟨CaseFile.Sha256.hash bytes, source, ← dyadic .burgersDyadic, ← dyadic .musclDyadic,
    ← dyadic .eulerDyadic, ← (methods.get? Family.burgersShadow.key).mapM (shadowRequest "$.methods.burgers-shadow"),
    prior⟩

/-- Strip the FV1D-only option before the archived argument and output parsers run. -/
def splitGuarantees (args : List String) : Except String (List String × Option String) :=
  go args [] none
where
  go : List String → List String → Option String → Except String (List String × Option String)
    | [], kept, path => .ok (kept.reverse, path)
    | "--guarantees" :: file :: rest, kept, none =>
      if file.isEmpty || file.startsWith "--" then .error "--guarantees needs a file"
      else go rest kept (some file)
    | "--guarantees" :: _, _, _ => .error "--guarantees needs exactly one file and may be specified once"
    | arg :: rest, kept, path => go rest (arg :: kept) path

end CFDLean.Exec.FV.Contracts.Certification

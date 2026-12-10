import CFDLean.Exec.FV.Contracts.ManifestClaims
import CFDLean.Exec.FV.Contracts.APrioriNative
import CFDLean.Exec.FV.Contracts.ManifestEvidence

namespace CFDLean.Exec.FV.Contracts.Certification

open Lean E1 E1.Interval

private def intervalReason : Failure → String
  | .invalidParameters => "invalid-parameters" | .nonfinite => "nonfinite"
  | .shape => "shape" | .resourceLimit => "resource-limit" | .undefinedDivision => "undefined-division"
  | .endpointLimit => "endpoint-limit" | .wordBinding => "word-binding" | .widthBudget => "width-budget"
  | .errorBudget => "error-budget" | .undecidedSign => "undecided-sign"

private def shadowReason : Shadow.Failure → String
  | .norm => "unsupported-norm"
  | .interval reason => "interval/" ++ intervalReason reason
  | .native reason => "native/" ++ match reason with
    | .shape => "shape" | .nonfinite => "nonfinite" | .resourceLimit => "resource-limit"
    | .invalidParameters => "invalid-parameters" | .coefficientWords => "coefficient-words"
    | .wordBinding => "word-binding" | .cflCap => "cfl-cap" | .contractionDomain => "contraction-domain"
    | .contractionGuard stage diagnosis => s!"contraction-guard/{stage}/{repr diagnosis}"
    | .errorBudget => "error-budget"

private def rejection (reason : String) (index : Nat) : Json := Json.mkObj [
  ("status", "rejected"), ("reason", toJson reason), ("first_rejection", toJson index),
  ("prefixes", Json.arr #[])]

private def limiterName : Limiter → String
  | .none => "none" | .minmod => "minmod" | .mc => "mc" | .superbee => "superbee"
  | .vanLeer => "vanleer" | .vanAlbada => "vanalbada"

private def requested (req : GuaranteeRequest) : Family → Bool
  | .burgersDyadic => req.burgers.isSome | .musclDyadic => req.muscl.isSome
  | .eulerDyadic => req.euler.isSome | .burgersShadow => req.shadow.isSome

private def dyadicOptions (req : GuaranteeRequest) : Family → Option DyadicRequest
  | .burgersDyadic => req.burgers | .musclDyadic => req.muscl
  | .eulerDyadic => req.euler | .burgersShadow => none

/-- Determine capacity from the actual checker and mesh before retaining native arrays.
For a time target with an unknown count the callback stops retaining words at this limit. -/
def methodCapacity (family : Family) (cells : Nat) : Nat :=
  if cells == 0 then 0 else
    match family with
    | .eulerDyadic => if cells ≤ 1024 then min 256 (262144 / (3*cells)) else 0
    | .burgersShadow => if cells ≤ 4096 then min 4096 (262144 / cells) else 0
    | _ => if cells ≤ 4096 then min 256 (262144 / cells) else 0

def collectionCapacity (path : Path) (req : Option GuaranteeRequest) (cells : Nat)
    (planned : Option Nat) : Nat := Id.run do
  let some request := req | return 0
  let mut cap := 0
  for family in available path do
    let limit := methodCapacity family cells
    if requested request family && planned.all (fun n => 0 < n && n ≤ limit) then
      cap := max cap limit
  return cap

private def inputs (f : Family) : List String := match f with
  | .burgersDyadic => ["precision", "width_budget", "error_budget", "width_word", "initial_words", "dt_words", "output_words"]
  | .musclDyadic => ["fixed_precision", "selected_limiter", "width_budget", "error_budget", "width_word", "initial_words", "dt_words", "output_words"]
  | .eulerDyadic => ["fixed_precision", "width_budget", "error_budget", "width_word", "gamma_word", "cfl_word", "cfl_max_word", "initial_words", "dt_words", "packed_output_words"]
  | .burgersShadow => ["precision", "weighted_l1_budget", "producer", "initial_center", "centers", "width_word", "coefficient_words", "saved_words", "reconstructed_stages"]

private def familyInfo (db : Json) (path : Path) (f : Family) : Except String Json := do
  let row ← db.getObjVal? f.binding.2.getString!
  return Json.mkObj [
  ("family", toJson f.key), ("available", toJson (f ∈ available path |> decide)),
  ("reason", toJson (unavailableReason path f)), ("catalog_id", toJson f.binding.1),
  ("checker_soundness", toJson f.binding.2.toString), ("catalog_status", ← row.getObjVal? "catalog_status"),
  ("required_inputs", toJson (inputs f))]

private def nativeLimits (family : Family) (count cells captured : Nat) : Bool :=
  0 < count && count ≤ methodCapacity family cells && count == captured

private def accepted (reports : List Json) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("status", toJson "accepted"), ("prefixes", toJson reports)] ++ extra)

private def savedFailure (first : Array Float) (saved : Array (FV1DDriver.SavedStep Float)) :
    Option Rejection := Id.run do
  let mut old := first
  for hi : i in [:saved.size] do
    let s := saved[i]
    if s.number != i+1 then return some ⟨.shape, i+1⟩
    if s.input.map Float.toBits != old.map Float.toBits then return some ⟨.wordBinding, i+1⟩
    old := s.output
  return none

private def issueFamily {path : Path} (w : Witness path) (req : GuaranteeRequest)
    (cells count : Nat) (cfl cflMax : Float) (initial : Array Float)
    (saved : Array (FV1DDriver.SavedStep Float)) : Json := Id.run do
  if !nativeLimits w.family count cells saved.size then return rejection "resource-limit" 0
  match path, w with
  | _, .shadow width method =>
    let some opt := req.shadow | return Json.mkObj [("status", "not-requested")]
    match checkSavedShadow method width opt.precision opt.norm opt.budget opt.centers initial saved with
    | .error e =>
      if let .external _ frames := opt.centers then
        if saved.size < frames.size && e.step == saved.size + 1 && e.reason == .native .shape then
          let row := rejection "extra-external-center-frame" e.step
          return row.setObjVal! "checker_reason" (toJson (shadowReason e.reason))
      return rejection (shadowReason e.reason) e.step
    | .ok issued =>
      let toPoints := fun (a : Array Int) => toJson (a.map toString)
      let producer := match opt.centers with | .internal => "Shadow.produce" | .external .. => "request"
      return accepted issued.serialized [
        ("norm", "weighted-l1"), ("producer", toJson producer), ("precision", toJson opt.precision),
        ("budget", toJson (toString opt.budget)), ("initial_center", toPoints issued.initialPoints),
        ("centers", toJson (issued.steps.map fun s => toPoints s.center)), ("stage_provenance", "reconstructed"),
        ("stage_words", toJson (issued.steps.map fun s => s.native.stages.map (fun stage => stage.map exactWord))),
        ("coefficient_words", toJson (SSPRK3.kernelCoefficientWords.map fun x => toString x.toNat))]
  | _, familyWitness =>
    let some opt := dyadicOptions req familyWitness.family | return Json.mkObj [("status", "not-requested")]
    if (familyWitness.family == .eulerDyadic && opt.precision != eulerPrecision) ||
        (familyWitness.family == .musclDyadic && opt.precision != musclPrecision) then
      return rejection "fixed-precision-mismatch" 0
    let obs := saved.map fun s => Step.mk s.dt s.output
    let invalid := savedFailure initial saved
    match issueDyadic familyWitness opt.precision count opt.limits cfl cflMax initial obs with
    | some (.error e) =>
      let first := match invalid with | some earlier => if earlier.step < e.step then earlier else e | none => e
      return rejection (intervalReason first.reason) first.step
    | some (.ok issued) =>
      if let some e := invalid then return rejection (intervalReason e.reason) e.step
      let limits := [("width_budget", toJson (toString opt.limits.width)),
        ("error_budget", toJson (toString opt.limits.error)), ("precision", toJson opt.precision),
        ("norm", toJson "componentwise-absolute")]
      let margins := if familyWitness.family == .eulerDyadic then
        [("density_margin", toJson (toString eulerMargin)), ("pressure_margin", toJson (toString eulerMargin)),
         ("dx_margin", toJson (toString eulerMargin))] else []
      let limiter := match familyWitness with
        | .muscl _ l _ => [("selected_limiter", toJson (limiterName l))]
        | _ => []
      return accepted issued.serialized (limits ++ margins ++ limiter)
    | none => return Json.mkObj [("status", "unavailable"), ("reason", "checker-unavailable")]

private def outcomes (p : Path) (req : GuaranteeRequest) (cells count : Nat) (cfl cflMax : Float)
    (initial : Array Float) (saved : Array (FV1DDriver.SavedStep Float)) : List (String × Json) :=
  families.filterMap fun f => if !requested req f then none else
    some (f.key, match (witnesses p).find? (fun w => w.family == f) with
      | some w =>
        let cap := methodCapacity f cells
        let slice := if saved.size ≤ cap then saved else saved.extract 0 cap
        issueFamily w req cells count cfl cflMax initial slice
      | none => Json.mkObj [("status", "unavailable"), ("reason", toJson (unavailableReason p f))])

/-- Legacy evidence is referenced at its original scope. Preserve the verdict and
reason emitted by the existing checker, including the absent trajectory request. -/
def legacyReferences (eligible trajectory : Bool) (stage trace : List (String × Json))
    (interval euler : Option (String × Json)) : List (String × Json) :=
  let ref := fun (field scope : String) (data : List (String × Json)) => Json.mkObj
    ([("field", toJson field), ("coverage", toJson scope), ("eligible", toJson eligible)] ++
      data.filter (fun pair => pair.1 == "status" || pair.1 == "reason"))
  [("E1", ref "certification" "first observed FE stage" stage),
   ("E1S", if trajectory then ref "trajectory_certification" "full SSPRK3 trace" trace else
      Json.mkObj [("field", "trajectory_certification"), ("status", "absent"),
        ("eligible", toJson eligible), ("reason", "no trajectory budget requested")])] ++
    [interval, euler].filterMap fun entry => entry.map fun (field, data) =>
      (field, Json.mkObj [("field", toJson field), ("status", (data.getObjVal? "status").toOption.getD .null),
        ("reason", (data.getObjVal? "reason").toOption.getD .null)])

/-- Store one bounded trace for all structurally eligible requested methods. -/
structure GuaranteeCollector (S : Type) where
  observe : FV1DDriver.SavedStep S → IO Unit
  finish : Nat → List (String × Json) → IO Json

def collectGuarantees {S : Type} (p : Path) (req : Option GuaranteeRequest) (cells : Nat)
    (planned : Option Nat) (cfl cflMax : Float) (initial : Array S) (row : S → List Float)
    (provenance : Option (String × String)) : IO (GuaranteeCollector S) := do
  let exact ← IO.ofExcept (exactClaims p)
  let db ← IO.ofExcept claimCatalog
  let methods ← IO.ofExcept (families.mapM (familyInfo db p))
  let pack := fun (a : Array S) => a.flatMap (fun x => (row x).toArray)
  let aPriori ← (req.bind (·.aPriori)).mapM fun selection => collectPrior p selection cells planned (fun _ => pack initial)
  let cap := max (collectionCapacity p req cells planned) (aPriori.map (·.capacity) |>.getD 0)
  let first := if cap == 0 then #[] else pack initial
  let trace ← IO.mkRef (#[] : Array (FV1DDriver.SavedStep Float))
  let observe (s : FV1DDriver.SavedStep S) := do
    if let some checker := aPriori then checker.sample
    if s.number ≤ cap then
      trace.modify (·.push ⟨s.number, s.time, s.dt, s.cfl, s.final, pack s.input, pack s.output⟩)
  let finish (count : Nat) (legacy : List (String × Json)) := do
    let saved ← trace.get
    let result := req.elim [] fun r => outcomes p r cells count cfl cflMax first saved
    let priorProbe := Json.mkObj [("family", "a-priori"), ("available", false),
      ("reason", "quantitative-trajectory-bound-unavailable"), ("status", "unavailable")]
    let issued ← aPriori.mapM fun c => c.finish count saved
    let result := result ++ issued.toList.map (fun entry => ("a-priori", entry.2))
    let prior := issued.map Prod.fst |>.getD priorProbe
    let width := match p.mesh with | .uniform x => some (exactWord x) | .explicit _ => none
    let gamma := match p.model with | .euler g => some (exactWord g) | _ => none
    let coefficients : Array UInt64 := match p.time with
      | .forwardEuler => #[]
      | .ssprk2 => #[(Scalar.half : Float).toBits, (Scalar.half : Float).toBits]
      | .ssprk3 => SSPRK3.kernelCoefficientWords
    let (reconstruction, limiter) := match p.reconstruction with
      | .firstOrder => ("first-order", none)
      | .muscl l => ("muscl", some (limiterName l))
      | .wenoJS5 _ => ("weno-js5", none)
    let replay := Json.mkObj [("initial_words", toJson (first.map exactWord)), ("steps", toJson (saved.map traceWords)),
      ("width_word", toJson width), ("gamma_word", toJson gamma), ("cfl_word", toJson (exactWord cfl)),
      ("cfl_max_word", toJson (exactWord cflMax)), ("field_order", "cell-major conserved components"),
      ("word_encoding", "unsigned binary64 decimal strings"), ("count", toJson count),
      ("blend_coefficient_words", toJson (coefficients.map fun x => toString x.toNat)),
      ("integrator", toJson (FV1DDriver.integratorName p.time)), ("boundary", "periodic"),
      ("reconstruction", toJson reconstruction), ("selected_limiter", toJson limiter)]
    return Json.mkObj [("schema_version", toJson (1 : Nat)), ("exact_real", exact),
      ("qualified_methods", toJson (methods ++ [prior])),
      ("legacy", Json.mkObj legacy), ("results", Json.mkObj result), ("request", toJson (req.map (·.source))),
      ("request_sha256", toJson (req.map (·.digest))), ("replay", if req.isSome then replay else .null),
      ("claimed_build_revision", toJson (provenance.map Prod.fst)), ("executable_sha256", toJson (provenance.map Prod.snd)),
      ("trust_assumptions", toJson ["faithful compiled checker and native execution", "faithful callback word capture",
        "accurate build provenance", "agreement of native Float with Float.Model"]),
      ("outside_provenance_scope", toJson ["timestep choice", "accumulated time", "stopping rule"]), ("reference", "exact discrete evolution from decoded initial and timestep words")]
  return ⟨observe, finish⟩

end CFDLean.Exec.FV.Contracts.Certification

import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersRecord
import CaseFile.Planar
import CaseFile.Sha256

/-! Replay the captured ordinary Cartesian Burgers trace and issue dyadic slot bounds. -/

open Lean
open CFDLean.Exec
open CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.Multidimensional
open CFDLean.Exec.E1.Interval

private def field (value : Json) (name : String) : Except String Json :=
  value.getObjVal? name

private def rawWord (json : Json) : Except String Float := do
  let text ← json.getStr?
  let some bits := text.toNat? | throw "bad-word"
  if bits ≥ 2^64 || toString bits != text then throw "bad-word"
  return Float.ofBits (UInt64.ofNat bits)

private def scalarRow (json : Json) : Except String (Array Float) := do
  (← json.getArr?).mapM fun cell => do
    let row ← cell.getArr?
    if row.size != 1 then throw "scope-mismatch"
    rawWord row[0]!

private def fitSize {α : Type} (size : Nat) (values : Array α) : Except String (Vector α size) :=
  if h : values.size = size then .ok ⟨values, h⟩ else .error "shape"

private def decodeStep (size : Nat) (row : Json) : Except String ObservedStep := do
  let dt ← rawWord (← field row "dt_word")
  let slots ← (← (← field row "slots").getArr?).mapM scalarRow
  unless slots.all (fun slot => slot.size == size) do throw "shape"
  let visits ← (← (← field row "fe_visits").getArr?).mapM (fun visit => field visit "spatial_branches")
  return ⟨dt, ← fitSize 6 slots, ← fitSize 3 visits⟩

private def refusalCode : Refusal → String
  | .interval .nonfinite => "nonfinite-word"
  | .interval .widthBudget | .interval .errorBudget | .componentBudget => "budget-exceeded"
  | .cfl => "cfl"
  | .branchMismatch => "branch-mismatch"
  | .unsupportedRoute => "scope-mismatch"
  | .geometry => "geometry"
  | .ambiguousAdmissibility => "ambiguous-admissibility"
  | .densityMargin => "density-margin"
  | .pressureMargin => "pressure-margin"
  | .unfinishedTrace => "incomplete-run"
  | .nativeProvenance => "unqualified-executable"
  | .interval reason => toString (repr reason)

private def retryable : Refusal → Bool
  | .interval .widthBudget | .interval .undecidedSign | .interval .undefinedDivision => true
  | .ambiguousAdmissibility => true
  | _ => false

private def floatValue (native : Float) : Except String ℚ :=
  (decode native).mapError fun _ => "nonfinite-word"

private def fixedGeometry {n : Nat} (c : CaseFile.Planar.Case) (r : CaseFile.Planar.Resolved n) : Except String Unit := do
  let q ← floatValue (CaseFile.Planar.spacing n)
  unless q == (1 : ℚ) / n && c.shear == 0 do throw "geometry"
  unless r.grid.mesh.volume.toArray.all (fun v => (floatValue v).toOption == some (q * q)) do throw "geometry"
  for f in List.finRange (2 * (n * n)) do
    let axis := ((CFDLean.PeriodicMesh2D.faceIndex n).symm f).1
    let area := r.grid.mesh.interior[f].area
    let x ← floatValue area.1
    let y ← floatValue area.2
    unless (x, y) == (if axis = 0 then (q, 0) else (0, q)) do throw "geometry"

private def pathMethod (c : CaseFile.Planar.Case) :
    Except String (CartesianBurgers.Reconstruction × ℚ × Nat × Nat) := do
  let .burgers := c.model | throw "scope-mismatch"
  unless c.invariantDomain.isNone && c.flux != some .hll && c.time.integrator == "ssprk3" do throw "scope-mismatch"
  match c.scheme with
  | .firstOrder => return (.firstOrder, 0, 160, 320)
  | .muscl "vanleer" => return (.vanLeer, 0, 160, 320)
  | .weno ε =>
    unless c.cells ≥ 5 do throw "scope-mismatch"
    let epsilon ← floatValue ε
    unless 0 < epsilon do throw "invalid-regularization"
    return (.weno, epsilon, 1024, 1536)
  | _ => throw "scope-mismatch"

private def runAt {n : Nat} (h : 2 ≤ n) (p : Nat) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    (initial : Vector ℚ (n * n)) (obs : Array ObservedStep) : Except Refusal (List (ℚ × Array SlotBounds)) :=
  (certifyBurgersPrefixes p h method epsilon (initial.map (constant p)) obs.toList).map (·.reports)

private def slotJson (bound : SlotBounds) : Json :=
  Json.mkObj [("maximum_width", toJson (toString bound.width)),
    ("weighted_l1_upper_bound", toJson (toString bound.weightedL1)),
    ("maximum_component_error", toJson (toString bound.componentError))]

private def checkBurgers (c : CaseFile.Planar.Case) (trace : Json) : Except String Json := do
  let (method, epsilon, first, retry) ← pathMethod c
  let .finalTime target := c.time.stop | throw "scope-mismatch"
  let target ← floatValue target
  if h : 2 ≤ c.cells then
    let r ← CaseFile.Planar.resolve c h
    fixedGeometry c r
    let initial ← scalarRow (← field trace "initial")
    let initial ← fitSize (c.cells * c.cells) (← initial.mapM floatValue)
    let rows ← (← field trace "steps").getArr?
    let obs ← rows.mapM (decodeStep (c.cells * c.cells))
    let final ← floatValue (← rawWord (← field trace "final_time_word"))
    unless final == target && 0 < obs.size do throw "incomplete-run"
    let (precision, reports, initialRefusal) ← match runAt h first method epsilon initial obs with
      | .ok reports => pure (first, reports, none)
      | .error problem =>
        if retryable problem then
          let reports ← (runAt h retry method epsilon initial obs).mapError refusalCode
          pure (retry, reports, some (refusalCode problem))
        else throw (refusalCode problem)
    let exactTime := (reports.map Prod.fst).sum
    let prefixes := reports.zipIdx.map fun ((dt, slots), index) =>
      Json.mkObj [("prefix", toJson (index + 1)), ("exact_dt", toJson (toString dt)),
        ("slots", toJson (slots.map slotJson))]
    return Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("status", toJson "certified"),
      ("scientific_scope", toJson "MD64-B Cartesian Burgers SSPRK3"),
      ("checker_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyBurgersStep_sound"),
      ("prefix_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyBurgersPrefixes_sound"),
      ("executable_sha256", ← field trace "executable_sha256"), ("case_sha256", ← field trace "case_sha256"),
      ("precision", toJson precision), ("initial_precision_refusal", toJson initialRefusal),
      ("target", toJson (toString target)), ("exact_dt_sum", toJson (toString exactTime)),
      ("exact_dt_sum_minus_target", toJson (toString (exactTime - target))), ("prefixes", toJson prefixes)]
  else throw "scope-mismatch"

private def sameTrace (candidate reference : Json) : Except String Unit := do
  unless (← field candidate "executable_sha256") == (← field reference "executable_sha256") do
    throw "unqualified-executable"
  for name in ["driver", "model", "flux", "reconstruction", "limiter", "guard", "prepared", "components",
      "n", "shear_word", "spacing_word", "case_sha256", "area_words", "volume_words", "integrator"] do
    unless (← field candidate name) == (← field reference name) do throw "scope-mismatch"
  let observed ← (← field candidate "steps").getArr?
  let expected ← (← field reference "steps").getArr?
  unless observed.size == expected.size do throw "incomplete-run"
  for i in [:expected.size] do
    let obs ← (← field observed[i]! "slots").getArr?
    let ref ← (← field expected[i]! "slots").getArr?
    unless obs.size == ref.size do throw "shape"
    for j in [:ref.size] do
      unless obs[j]! == ref[j]! do throw s!"stage-word-mismatch prefix {i + 1} slot {j}"
  unless candidate == reference do throw "trace-word-mismatch"

private def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def run (solver casePath tracePath : System.FilePath) (negative : List System.FilePath) : IO Json := do
  let source ← IO.FS.readFile casePath
  let sourceCase ← IO.ofExcept (do
    let (header, schema) ← CaseFile.Planar.caseHeader source
    unless schema == 2 do throw "scope-mismatch"
    CaseFile.Planar.decode2 header)
  let _ ← IO.ofExcept (pathMethod sourceCase)
  let trace ← readJson tracePath
  IO.FS.withTempFile fun _ replayPath => do
    let replayStart ← IO.monoMsNow
    let process ← IO.Process.output {
      cmd := solver.toString
      args := #["--case", casePath.toString, "--md64-trace", replayPath.toString] }
    unless process.exitCode == 0 do throw (IO.userError s!"native-replay: {process.stderr.trimAscii}")
    let nativeMs := (← IO.monoMsNow) - replayStart
    let reference ← readJson replayPath
    IO.ofExcept (sameTrace trace reference)
    let checkStart ← IO.monoMsNow
    let result ← IO.ofExcept (checkBurgers sourceCase trace)
    let checkerMs := (← IO.monoMsNow) - checkStart
    let refusals ← negative.mapM fun path => do
      let altered ← readJson path
      let reason ← match sameTrace altered reference with
        | .error reason => pure reason
        | .ok _ => throw (IO.userError s!"negative trace {path} was accepted")
      return Json.mkObj [("trace", toJson path.toString), ("status", toJson "refused"), ("reason", toJson reason)]
    let digest := CaseFile.Sha256.hash (← IO.FS.readBinFile tracePath)
    return (((result.setObjVal! "trace_sha256" (toJson digest)).setObjVal!
      "native_replay_milliseconds" (toJson nativeMs)).setObjVal! "dyadic_checker_milliseconds"
        (toJson checkerMs)).setObjVal! "negative_controls" (toJson refusals)

def main (args : List String) : IO UInt32 := do
  let solver :: source :: trace :: negatives := args |
    IO.eprintln "usage: md64BurgersReplay FV2D CASE NATIVE-TRACE [NEGATIVE-TRACE ...]"
    return 2
  try
    IO.println (← run solver source trace (negatives.map System.FilePath.mk)).compress
    return 0
  catch err =>
    IO.println (Json.mkObj [("status", toJson "refused"), ("reason", toJson (toString err))]).compress
    return 1

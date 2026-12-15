import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay
import CaseFile.Planar

/-! Replay the captured ordinary Cartesian Burgers trace and issue dyadic slot bounds. -/

open Lean
open CFDLean.Exec
open CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.Multidimensional
open CFDLean.Exec.E1.Interval
open NativeReplay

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

private def checkBurgers (c : CaseFile.Planar.Case) (trace : Json) : Except String Json := do
  let (method, epsilon, first, retry) ← pathMethod c
  let .finalTime target := c.time.stop | throw "scope-mismatch"
  let target ← floatValue target
  if h : 2 ≤ c.cells then
    let r ← CaseFile.Planar.resolve c h
    fixedGeometry c r
    let initial ← nativeRow 1 (← field trace "initial")
    let initial ← fitSize (c.cells * c.cells) (← initial.mapM floatValue)
    let rows ← (← field trace "steps").getArr?
    let obs ← rows.mapM (decodeStep 1 (c.cells * c.cells))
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

private def run (solver casePath tracePath : System.FilePath) (negative : List System.FilePath) : IO Json := do
  let source ← IO.FS.readFile casePath
  let sourceCase ← IO.ofExcept ((do
    let (header, schema) ← CaseFile.Planar.caseHeader source
    unless schema == 2 do throw "scope-mismatch"
    CaseFile.Planar.decode2 header).mapError caseRefusal)
  let _ ← IO.ofExcept (pathMethod sourceCase)
  withReplay solver casePath tracePath ["shear_word", "spacing_word", "area_words", "volume_words"]
    negative (checkBurgers sourceCase)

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

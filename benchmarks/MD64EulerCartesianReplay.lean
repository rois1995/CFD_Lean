import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianRecord
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianControls
import CaseFile.Planar

/-! Replay the captured ordinary Cartesian Euler traces and issue dyadic slot bounds. -/

open Lean CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV.Contracts.Multidimensional
open NativeReplay

private structure Config where
  method : CartesianEuler.Method
  gamma : ℚ
  epsilon : ℚ
  target : ℚ
  first : Nat
  retry : Nat

private def config (c : CaseFile.Planar.Case) : Except String Config := do
  let .euler gamma := c.model | throw "scope-mismatch"
  let .finalTime target := c.time.stop | throw "scope-mismatch"
  unless c.invariantDomain.isNone && c.time.integrator == "ssprk3" && c.flux != some .hll do throw "scope-mismatch"
  let g ← floatValue gamma
  let time ← floatValue target
  unless 1 < g && 0 < time do throw "invalid-parameters"
  match c.scheme with
  | .firstOrder => return ⟨.firstOrder, g, 0, time, 160, 320⟩
  | .muscl "vanleer" => return ⟨.vanLeer, g, 0, time, 160, 320⟩
  | .weno e =>
    unless c.cells ≥ 5 do throw "scope-mismatch"
    let epsilon ← floatValue e
    unless 0 < epsilon do throw "invalid-regularization"
    return ⟨.weno, g, epsilon, time, 1024, 1536⟩
  | _ => throw "scope-mismatch"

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

private def initialEuler (size : Nat) (trace : Json) : Except String (Vector (CartesianEuler.State ℚ) size) := do
  let initial ← (← field trace "initial").getArr?
  let points ← initial.mapM fun row => do
    let words ← nativeRow 4 (.arr #[row])
    fitSize 4 (← words.mapM floatValue)
  fitSize size points

private def runAt {n : Nat} (h : 2 ≤ n) (c : Config) (precision : Nat)
    (initial : Vector (CartesianEuler.State ℚ) (n * n)) (obs : Array ObservedStep) :
    Except Refusal (List (ℚ × Array SlotBounds)) :=
  let shadow := initial.map (·.map (constant precision))
  (certifyTrajectory (certifyEulerCartesianStep precision h c.method c.gamma c.epsilon) shadow obs.toList).map (·.reports)

private def checkEuler (n : Nat) (h : 2 ≤ n) (c : Config) (trace : Json) : Except String Json := do
  let initial ← initialEuler (n * n) trace
  let gamma ← floatValue (← rawWord (← field trace "gamma_word"))
  unless gamma == c.gamma do throw "scope-mismatch"
  let rows ← (← field trace "steps").getArr?
  let obs ← rows.mapM (decodeStep 4 (n * n))
  let final ← floatValue (← rawWord (← field trace "final_time_word"))
  unless final == c.target && 0 < obs.size do throw "incomplete-run"
  let (precision, reports, initialRefusal) ← match runAt h c c.first initial obs with
    | .ok reports => pure (c.first, reports, none)
    | .error problem =>
      if retryable problem then
        let reports ← (runAt h c c.retry initial obs).mapError refusalCode
        pure (c.retry, reports, some (refusalCode problem))
      else throw (refusalCode problem)
  let exactTime := (reports.map Prod.fst).sum
  let prefixes := reports.zipIdx.map fun ((dt, slots), index) =>
    Json.mkObj [("prefix", toJson (index + 1)), ("exact_dt", toJson (toString dt)),
      ("slots", toJson (slots.map slotJson))]
  return Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("status", toJson "certified"),
    ("scientific_scope", toJson "MD64-E Cartesian Euler 2D SSPRK3"),
    ("checker_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianStep_sound"),
    ("prefix_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianPrefixes_sound"),
    ("executable_sha256", ← field trace "executable_sha256"), ("case_sha256", ← field trace "case_sha256"),
    ("gamma", toJson (toString c.gamma)), ("cell_volume", toJson (toString (squareCellVolume n))),
    ("precision", toJson precision), ("initial_precision_refusal", toJson initialRefusal), ("target", toJson (toString c.target)),
    ("exact_dt_sum", toJson (toString exactTime)), ("exact_dt_sum_minus_target", toJson (toString (exactTime - c.target))),
    ("prefixes", toJson prefixes)]

def main (args : List String) : IO UInt32 := do
  if args == ["--controls"] then
    IO.println (← IO.ofExcept checkEulerCartesianControls).compress
    return 0
  let solver :: source :: trace :: negatives := args |
    IO.eprintln "usage: md64EulerCartesianReplay FV2D CASE NATIVE-TRACE [NEGATIVE-TRACE ...]"
    return 2
  try
    let c ← IO.ofExcept ((CaseFile.Planar.decode (← IO.FS.readFile source)).mapError caseRefusal)
    let setup ← IO.ofExcept (config c)
    if h : 2 ≤ c.cells then
      let r ← IO.ofExcept (CaseFile.Planar.resolve c h)
      IO.ofExcept (fixedGeometry c r)
      IO.println (← withReplay solver source trace ["shear_word", "spacing_word", "area_words", "volume_words", "gamma_word"]
        (negatives.map System.FilePath.mk) (checkEuler c.cells h setup)).compress
      return 0
    else throw (IO.userError "scope-mismatch")
  catch err =>
    IO.println (Json.mkObj [("status", toJson "refused"), ("reason", toJson (toString err))]).compress
    return 1

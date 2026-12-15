import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineRecord
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay
import CaseFile

/-! Replay actual ordinary fv1d Euler traces under the frozen MD64 scope. -/

open Lean CFDLean.Exec CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV.Contracts.Multidimensional
open NativeReplay

private structure Config where
  method : EulerLineMethod
  width : ℚ
  gamma : ℚ
  epsilon : ℚ
  target : ℚ
  first : Nat
  retry : Nat

private def config (c : CaseFile.Case) : Except String Config := do
  let .euler gamma := c.model | throw "scope-mismatch"
  let .uniform := c.grading | throw "geometry"
  let .finalTime target := c.time.stop | throw "scope-mismatch"
  unless c.invariantDomain.isNone && c.time.integrator == "ssprk3" do throw "scope-mismatch"
  let g ← floatValue gamma
  let t ← floatValue target
  unless 1 < g && 0 < t do throw "invalid-parameters"
  let width ← floatValue (1 / c.cells.toFloat)
  unless 0 < width && width == (1 : ℚ) / c.cells do throw "geometry"
  match c.scheme with
  | .firstOrder => return ⟨.firstOrder, width, g, 0, t, 160, 320⟩
  | .muscl "vanleer" => return ⟨.vanLeer, width, g, 0, t, 160, 320⟩
  | .weno e =>
    unless c.cells ≥ 5 do throw "scope-mismatch"
    let epsilon ← floatValue e
    unless 0 < epsilon do throw "invalid-regularization"
    return ⟨.weno, width, g, epsilon, t, 1024, 1536⟩
  | _ => throw "scope-mismatch"

private def initialEuler (size : Nat) (trace : Json) : Except String (Array (EulerState ℚ)) := do
  let initial ← (← field trace "initial").getArr?
  unless initial.size == size do throw "shape"
  initial.mapM fun row => do
    let words ← nativeRow 3 (.arr #[row])
    let q ← words.mapM floatValue
    return triple q[0]! q[1]! q[2]!

private def runAt (c : Config) (precision : Nat) (initial : Array (EulerState ℚ)) (obs : Array ObservedStep) :
    Except Refusal (List (ℚ × Array SlotBounds)) :=
  let shadow := materializeEulerArray (initial.map fun q k => constant precision (q k))
  (certifyTrajectory (certifyEulerLineStep precision c.method c.width c.gamma c.epsilon) shadow obs.toList).map (·.reports)

private def checkEuler (n : Nat) (c : Config) (trace : Json) : Except String Json := do
  let initial ← initialEuler n trace
  let widths ← (← field trace "width_words").getArr?
  unless widths.size == n && widths.all (fun w => ((rawWord w).bind floatValue).toOption == some c.width) do
    throw "geometry"
  let gamma ← floatValue (← rawWord (← field trace "gamma_word"))
  unless gamma == c.gamma do throw "scope-mismatch"
  let rows ← (← field trace "steps").getArr?
  let obs ← rows.mapM (decodeStep 3 n)
  let final ← floatValue (← rawWord (← field trace "final_time_word"))
  unless final == c.target && 0 < obs.size do throw "incomplete-run"
  let (precision, reports, initialRefusal) ← match runAt c c.first initial obs with
    | .ok reports => pure (c.first, reports, none)
    | .error problem =>
      if retryable problem then
        let reports ← (runAt c c.retry initial obs).mapError refusalCode
        pure (c.retry, reports, some (refusalCode problem))
      else throw (refusalCode problem)
  let exactTime := (reports.map Prod.fst).sum
  let prefixes := reports.zipIdx.map fun ((dt, slots), index) =>
    Json.mkObj [("prefix", toJson (index + 1)), ("exact_dt", toJson (toString dt)),
      ("slots", toJson (slots.map slotJson))]
  return Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("status", toJson "certified"),
    ("scientific_scope", toJson "MD64-E uniform periodic Euler 1D SSPRK3"),
    ("checker_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLineStep_sound"),
    ("prefix_theorem", toJson "CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLinePrefixes_sound"),
    ("executable_sha256", ← field trace "executable_sha256"), ("case_sha256", ← field trace "case_sha256"),
    ("gamma", toJson (toString c.gamma)), ("width", toJson (toString c.width)), ("precision", toJson precision),
    ("initial_precision_refusal", toJson initialRefusal), ("target", toJson (toString c.target)),
    ("exact_dt_sum", toJson (toString exactTime)), ("exact_dt_sum_minus_target", toJson (toString (exactTime - c.target))),
    ("prefixes", toJson prefixes)]

def main (args : List String) : IO UInt32 := do
  let solver :: source :: trace :: negatives := args |
    IO.eprintln "usage: md64EulerLineReplay FV1D CASE NATIVE-TRACE [NEGATIVE-TRACE ...]"
    return 2
  try
    let c ← IO.ofExcept ((CaseFile.decode (← IO.FS.readFile source)).mapError caseRefusal)
    let setup ← IO.ofExcept (config c)
    IO.println (← withReplay solver source trace ["geometry", "width_words", "gamma_word", "weno_epsilon_word"]
      (negatives.map System.FilePath.mk) (checkEuler c.cells setup)).compress
    return 0
  catch err =>
    IO.println (Json.mkObj [("status", toJson "refused"), ("reason", toJson (toString err))]).compress
    return 1

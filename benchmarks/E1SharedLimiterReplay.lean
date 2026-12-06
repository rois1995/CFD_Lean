import CFDLean.Exec.E1.SharedLimiter
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.E1 CFDLean.Exec.E1.E1M Lean

private def requireCase (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"E1M shared replay: {label}")

private def outputWords (u : Array Float) : Array UInt64 :=
  u.map Float.toBits

private def floatStep (L : Limiter) (dx dt : Float) (u : Array Float) : IO (Array Float) := do
  let shared := sharedLimiterStep L dx dt u
  requireCase "Float words differ from the legacy step"
    (outputWords shared == outputWords (limiterEulerStepArray L dx dt u))
  return shared

private def rationalStep (L : Limiter) (dx dt : Rat) (u : Array Rat) : IO (Array Rat) := do
  let shared := sharedLimiterStep L dx dt u
  requireCase "rational cells differ from the legacy step" (shared == limiterEulerStepArray L dx dt u)
  return shared

private def checkBoth (label : String) (L : Limiter) (dx dt : Float) (u observed : Array Float)
    (budget : Rat) (expected : Bool) : IO Unit :=
  requireCase label (checkSharedLimiterStep L dx dt u observed budget == expected &&
    checkLimiterStep L dx dt u observed budget == expected)

private def fraction (b : Rat) : String := s!"{b.num}/{b.den}"

private def observation (observed : Array Float) (exact : Array Rat) : List (String × Json) :=
  [("words", toJson ((outputWords observed).map UInt64.toNat)), ("rational_cells", toJson (exact.map fraction))]

private def roundedAndControls (L : Limiter) : IO Json := do
  let dx : Float := 3
  let dt : Float := 0.0625
  let u : Array Float := #[-2, -1, 1, 4, 0, -1.5]
  let budget : Rat := 1 / 2^49
  let rounded ← floatStep L dx dt u
  let exact ← rationalStep L 3 (1/16) #[-2,-1,1,4,0,-3/2]
  checkBoth "rounded budget" L dx dt u rounded budget true

  let singleton ← floatStep L dx dt #[1]
  requireCase "singleton word" (outputWords singleton == #[0x3ff0000000000000])
  checkBoth "singleton at zero budget" L dx dt #[1] singleton 0 true

  let pair ← floatStep L 1 dt #[1, 2]
  let pairExact ← rationalStep L 1 (1/16) #[1, 2]
  requireCase "two-cell exact fixture" (outputWords pair == #[0x3ff2000000000000, 0x3ffe000000000000] &&
    pairExact == #[9/8, 15/8])
  checkBoth "two-cell exact step" L 1 dt #[1, 2] pair 0 true

  let negativeZero := Float.ofBits 0x8000000000000000
  let zero ← floatStep L dx negativeZero #[negativeZero]
  checkBoth "signed zero at zero budget" L dx negativeZero #[negativeZero] zero 0 true

  let nan := Float.ofBits 0x7ff8000000000000
  let inf := Float.ofBits 0x7ff0000000000000
  let nanInput := u.set! 0 nan
  let nanOutput := sharedLimiterStep L dx dt nanInput
  let zeroWidth := sharedLimiterStep L (0 : Float) dt u
  let negativeTime := sharedLimiterStep L (1 : Float) (-dt) #[1, 2]
  let overflowInput : Array Float := #[Float.ofBits 0x7fefffffffffffff, 0]
  let overflow := sharedLimiterStep L dx 0 overflowInput
  requireCase "honestly observed overflow" (!overflow.all Float.isFinite)

  let rejected := [
    ("zero budget on a rounded step", dx, dt, u, rounded, 0),
    ("short output", dx, dt, u, rounded.extract 0 (rounded.size - 1), budget),
    ("infinite output", dx, dt, u, rounded.set! 0 inf, budget),
    ("wrong finite word", dx, dt, u, rounded.set! 0 0, budget),
    ("NaN parameter", nan, dt, u, rounded, budget),
    ("NaN input", dx, dt, nanInput, nanOutput, budget),
    ("zero width", (0 : Float), dt, u, zeroWidth, budget),
    ("negative timestep", (1 : Float), -dt, #[1, 2], negativeTime, 0),
    ("empty state", dx, dt, #[], #[], 0),
    ("negative budget", dx, dt, u, rounded, -budget),
    ("opposite zero word", dx, negativeZero, #[negativeZero], #[-zero[0]!], 0),
    ("nonfinite kernel output", dx, (0 : Float), overflowInput, overflow, budget)]
  for (label, x, t, input, observed, b) in rejected do
    checkBoth label L x t input observed b false

  let n := 4096
  let smoke := Array.ofFn fun i : Fin n => (((17 * i.val) % 31).toFloat - 15) / 16
  let smokeDx := 1 / n.toFloat
  let smokeDt := 1 / (8 * n.toFloat)
  let smokeOutput ← floatStep L smokeDx smokeDt smoke
  let legacyStart ← IO.monoNanosNow
  requireCase "legacy smoke budget" (checkLimiterStep L smokeDx smokeDt smoke smokeOutput budget)
  let legacyElapsed := (← IO.monoNanosNow) - legacyStart
  let sharedStart ← IO.monoNanosNow
  requireCase "shared smoke budget" (checkSharedLimiterStep L smokeDx smokeDt smoke smokeOutput budget)
  let sharedElapsed := (← IO.monoNanosNow) - sharedStart
  return Json.mkObj (observation rounded exact ++ [
    ("accepted_cases", toJson (["rounded", "singleton", "two-cell", "signed zero", "4096-cell smoke"] : List String)),
    ("rejected_cases", toJson (rejected.map (·.1))),
    ("legacy_checker_ns", toJson legacyElapsed),
    ("shared_checker_ns", toJson sharedElapsed)])

private def underflow (L : Limiter) : IO Json := do
  let h := Float.ofBits 0x1e30000000000000
  let q : Rat := 1 / 2^540
  let u : Array Float := #[0, h, 2*h, 0]
  let a := u[1]! - u[0]!
  let b := u[2]! - u[1]!
  requireCase "underflow branch flip" (!ScalarSign.isPos (a * b) && ScalarSign.isPos (q * q) &&
    limiterSlope L a b == 0 && limiterSlope L q q == q)
  let output ← floatStep L h 0.0625 u
  let exact ← rationalStep L q (1/16) #[0, q, 2*q, 0]
  let budget := (3/16) * q
  checkBoth "underflow boundary budget" L h 0.0625 u output budget true
  checkBoth "underflow half-budget rejection" L h 0.0625 u output (budget/2) false
  return Json.mkObj (observation output exact ++ [
    ("float_positive_guard", toJson false), ("rational_positive_guard", toJson true),
    ("accepted_budget", toJson (fraction budget)), ("rejected_budget", toJson (fraction (budget/2)))])

def main : IO Unit := do
  let limiters : Array (String × Limiter) :=
    #[("none", .none), ("minmod", .minmod), ("mc", .mc), ("superbee", .superbee),
      ("vanLeer", .vanLeer), ("vanAlbada", .vanAlbada)]
  let cases ← limiters.mapM fun (label, L) => do
    return (label, ← roundedAndControls L)
  IO.println (Json.compress (Json.mkObj [
    ("rounded", Json.mkObj cases.toList),
    ("underflow", Json.mkObj [("vanLeer", ← underflow .vanLeer), ("vanAlbada", ← underflow .vanAlbada)])]))

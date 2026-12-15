import CFDLean.Exec.E1.ExactStep
import CFDLean.Entropy.Scalar.FullyDiscrete

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility
open CFDLean.Scalar.FiniteVolume
open scoped CFDLean.Exec.E1

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def entropyFluxAt (a b : ℚ) : ℚ :=
  (a + b) / 2 * Scalar.rusanov a b - (a^3 / 6 + b^3 / 6) / 2

private def cflPass (u : Array ℚ) (ratio : ℚ) : Bool :=
  (List.finRange u.size).all fun i =>
    ratio * (max |u[prevIdx i]| |u[i]| + max |u[i]| |u[nextIdx i]|) ≤ 1 / 3

private def cellChanges (u : Array ℚ) (ratio : ℚ) : Array ℚ :=
  let dx : ℚ := 1 / u.size
  let next := uniformBurgersFirstOrder dx (dx * ratio) u
  Array.ofFn fun i : Fin u.size =>
    quadraticEntropy next[i.val]! - quadraticEntropy u[i] +
      ratio * (entropyFluxAt u[i] u[nextIdx i] - entropyFluxAt u[prevIdx i] u[i])

private def check (name : String) (u : Array ℚ) (ratio : ℚ) (expected : Array ℚ) : IO Unit := do
  require (cflPass u ratio) (name ++ " CFL")
  let dx : ℚ := 1 / u.size
  let next := uniformBurgersFirstOrder dx (dx * ratio) u
  require (next.sum == u.sum) (name ++ " mass")
  require (cellChanges u ratio == expected) (name ++ " local entropy balance")

def main : IO Unit := do
  check "one cell" #[-1/2] (1/3) #[0]
  check "constant at bound" (Array.replicate 4 (3/4)) (2/9) (Array.replicate 4 0)
  check "zero wave speed" (Array.replicate 4 0) 1 (Array.replicate 4 0)
  let u : Array ℚ := #[0,1,0,-1]
  check "zero time step" u 0 (Array.replicate 4 0)
  let changes : Array ℚ := #[-5/72,-5/72,-7/72,-5/72]
  check "nonconstant at bound" u (1/6) changes
  require (changes.sum / 4 == -11/144) "unexpected strict total dissipation"
  require (!cflPass u (1/6 + 1/1024)) "C5 CFL did not refuse above the limit"
  IO.println "C5 first-order exact rational controls passed"

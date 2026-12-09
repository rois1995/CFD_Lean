import CFDLean.Exec.E1.SSPRK3Checker

open CFDLean.Exec.E1.SSPRK3

private def stageWords (s : Step) : Array (Array UInt64) :=
  #[s.first, s.second, s.blend, s.third, s.output].map (·.map Float.toBits)

def main : IO Unit := do
  let u : Array Float := #[1, 2, 0]
  let b : Rat := 1 / 2^52
  let budgets : Budgets := ⟨b, b, b, b, b⟩
  let first := observe 3 0.25 u budgets
  let second := observe 3 0.125 first.output budgets
  let steps := #[first, second]
  let expected : Array (Array (Array UInt64)) := #[
    #[#[0x3feeaaaaaaaaaaab, 0x3ffc555555555555, 0x3fd1555555555555],
      #[0x3fedaa38e38e38e4, 0x3ff9e28e38e38e39, 0x3fdd215555555555],
      #[0x3fef6a8e38e38e39, 0x3ffe78a38e38e38e, 0x3fbd215555555555],
      #[0x3fee36b50e699cf9, 0x3ffb57de579d4ce8, 0x3fd6331c84b7926f],
      #[0x3feecf235ef11350, 0x3ffce53ee513889a, 0x3fcd997b5b9f6de9]],
    #[#[0x3fee4910fd65f030, 0x3ffb95e4853df10f, 0x3fd5164bf03c5b60],
      #[0x3fedd5db13ae5d75, 0x3ffa77e2982c68b1, 0x3fda74bf77f1a24d],
      #[0x3fee90d14c2065d9, 0x3ffc49e7d1d9c0a0, 0x3fd1b6be205831cb],
      #[0x3fee134afc1ccd96, 0x3ffb11eef8e9fbf1, 0x3fd791ae241e750e],
      #[0x3fee51e872638f7e, 0x3ffbadb447a28028, 0x3fd4a55dfcaee05a]]]
  unless steps.map stageWords == expected do
    throw (IO.userError "E1S stage word mismatch")
  let check := checkTrace 3 2 u
  unless check 2 kernelCoefficientWords steps == some [0, 57 / 2^53, 57 / 2^52] do
    throw (IO.userError "E1S two-timestep prefix bounds mismatch")
  unless CFDLean.Exec.E1.Propagation.stateOK 2 3 u &&
      !CFDLean.Exec.E1.Propagation.stateOK 2 2 u do
    throw (IO.userError "E1S state check did not distinguish cell counts")
  let nonfinite : Array Float := #[Float.ofBits 0x7ff8000000000000, 2, 0]
  let rejected : List (String × Option (List Rat)) := [
    ("CFL", check 1 coefficientWords #[observe 3 1 u ⟨1, 1, 1, 1, 1⟩]),
    ("box", checkTrace 3 1.5 u 2 coefficientWords steps),
    ("nonfinite input", checkTrace 3 2 nonfinite 1 coefficientWords #[observe 3 0.25 nonfinite budgets]),
    ("wrong coefficient word", check 2 (coefficientWords.set! 2 0) steps),
    ("wrong stage word", check 1 coefficientWords #[{first with output := u}]),
    ("step count", check 3 coefficientWords steps),
    ("cell size", check 1 coefficientWords #[{first with second := #[1, 2]}]),
    ("zero Euler budget", check 1 coefficientWords #[{first with budget := {budgets with e1 := 0}}]),
    ("zero affine budget", check 1 coefficientWords #[{first with budget := {budgets with r3 := 0}}])]
  for (label, result) in rejected do
    unless result.isNone do throw (IO.userError s!"E1S accepted {label}")
  IO.println "E1S verified all 30 stage words, both prefix bounds and the rejection cases"

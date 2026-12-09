import CFDLean.Exec.E1.LimiterChecker

open CFDLean.Exec CFDLean.Exec.E1.E1M
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

-- Independent exact cells and binary64 words pinned by e1m_limiter_oracle.py.
private def fixtures : Array (Limiter × Array Rat × Array UInt64) := #[
  (.none, #[-6097/3072, -11905/12288, 31/32, 47383/12288, 1021/6144, -4723/3072],
    #[0xbfffc15555555555, 0xbfef00aaaaaaaaab, 0x3fef000000000000,
      0x400ed92aaaaaaaab, 0x3fc5455555555555, 0xbff8995555555555]),
  (.minmod, #[-6083/3072, -125/128, 751/768, 11671/3072, 209/1024, -1561/1024],
    #[0xbfffaeaaaaaaaaab, 0xbfef400000000000, 0x3fef4aaaaaaaaaab,
      0x400e64aaaaaaaaab, 0x3fca200000000000, 0xbff8640000000000]),
  (.mc, #[-6113/3072, -2977/3072, 987/1024, 15705/4096, 395/2048, -6275/4096],
    #[0xbfffd6aaaaaaaaab, 0xbfef02aaaaaaaaab, 0x3feed80000000000,
      0x400eac8000000000, 0x3fc8b00000000000, 0xbff8830000000000]),
  (.superbee, #[-2, -739/768, 365/384, 185/48, 73/384, -1177/768],
    #[0xc000000000000000, 0xbfeecaaaaaaaaaab, 0x3fee6aaaaaaaaaab,
      0x400ed55555555555, 0x3fc8555555555555, 0xbff8855555555555]),
  (.vanLeer, #[-219703/110592, -41989/43200, 8353/8640, 2220281/580800, 8901/45056, -378789/247808],
    #[0xbfffc925ed097b42, 0xbfef1a5bc7dea00c, 0x3feeefe1a8c536fe,
      0x400e95170c0b9f4c, 0x3fc949745d1745d1, 0xbff874f9a723f78a]),
  (.vanAlbada, #[-9523/4800, -65849/67600, 7561/7800, 164874215/43228848, 5873/29200, -13014859/8526400],
    #[0xbfffbe4b17e4b17e, 0xbfef2bceccadc6ec, 0x3fef04fd1c9e96b6,
      0x400e830b04b4102c, 0x3fc9bea1e04c4f1d, 0xbff86c36558560a3]),
]

private def verify (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"E1M {label}")

private def checkFixture (L : Limiter) (exact : Array Rat) (words : Array UInt64) : IO Unit := do
  let dx : Float := 3
  let dt : Float := 0.0625
  let input : Array Float := #[-2, -1, 1, 4, 0, -1.5]
  let output := limiterEulerStepArray L dx dt input
  let budget : Rat := 1 / 2^49
  let check := checkLimiterStep L
  let nan := Float.ofBits 0x7ff8000000000000
  let inf := Float.ofBits 0x7ff0000000000000
  verify "rounded rational cells" (limiterEulerStepArray L (3 : Rat) (1/16) #[-2,-1,1,4,0,-3/2] == exact)
  verify "rounded output words" (output.map Float.toBits == words)
  verify "rounded budget" (check dx dt input output budget)

  let singleton := limiterEulerStepArray L dx dt #[1]
  verify "singleton at zero budget" (singleton.map Float.toBits == #[0x3ff0000000000000] &&
    check dx dt #[1] singleton 0)
  let pair := limiterEulerStepArray L (1 : Float) dt #[1, 2]
  verify "two-cell exact replay" (limiterEulerStepArray L (1 : Rat) (1/16) #[1,2] == #[9/8,15/8] &&
    pair.map Float.toBits == #[0x3ff2000000000000, 0x3ffe000000000000] && check 1 dt #[1,2] pair 0)

  let negativeZero := Float.ofBits 0x8000000000000000
  let zero := limiterEulerStepArray L dx negativeZero #[negativeZero]
  verify "signed zero at zero budget" (check dx negativeZero #[negativeZero] zero 0)
  let overflowInput : Array Float := #[Float.ofBits 0x7fefffffffffffff, 0]
  let overflow := limiterEulerStepArray L dx 0 overflowInput
  verify "nonfinite kernel output" (!overflow.all Float.isFinite && !check dx 0 overflowInput overflow budget)
  let nanInput := input.set! 0 nan
  let rejected := [
    ("zero budget on a rounded step", check dx dt input output 0),
    ("short output", check dx dt input (output.extract 0 (output.size - 1)) budget),
    ("infinite output", check dx dt input (output.set! 0 inf) budget),
    ("wrong finite word", check dx dt input (output.set! 0 0) budget),
    ("NaN parameter", check nan dt input output budget),
    ("NaN input", check dx dt nanInput (limiterEulerStepArray L dx dt nanInput) budget),
    ("zero width", check 0 dt input (limiterEulerStepArray L 0 dt input) budget),
    ("negative timestep", check 1 (-dt) #[1, 2] (limiterEulerStepArray L (1 : Float) (-dt) #[1, 2]) 0),
    ("empty state", check dx dt #[] #[] 0),
    ("negative budget", check dx dt input output (-budget)),
    ("opposite zero word", check dx negativeZero #[negativeZero] #[-zero[0]!] 0)]
  for (label, accepted) in rejected do
    verify s!"accepted {label}" (!accepted)

private def checkBranchFlip (L : Limiter) : IO Unit := do
  let h := Float.ofBits 0x1e30000000000000
  let q : Rat := 1 / 2^540
  let u : Array Float := #[0, h, 2*h, 0]
  let a := u[1]! - u[0]!
  let b := u[2]! - u[1]!
  verify "underflowed guard" (!ScalarSign.isPos (a * b) && ScalarSign.isPos (q * q))
  verify "underflowed slope" (limiterSlope L a b == 0 && limiterSlope L q q == q)
  let output := limiterEulerStepArray L h 0.0625 u
  verify "underflow output words" (output.map Float.toBits ==
    #[0x0000000000000000, 0x1e30000000000000, 0x1e40000000000000, 0x0000000000000000])
  verify "underflow exact cells" (limiterEulerStepArray L q (1/16) #[0,q,2*q,0] ==
    (#[1/256,119/128,481/256,3/16] : Array Rat).map (q * ·))
  let budget := (3/16) * q
  verify "underflow boundary budget" (checkLimiterStep L h 0.0625 u output budget)
  verify "underflow half-budget rejection" (!checkLimiterStep L h 0.0625 u output (budget/2))

def main : IO Unit := do
  let n := 4096
  let input := Array.ofFn fun i : Fin n => (((17 * i.val) % 31).toFloat - 15) / 16
  let dx : Float := 1 / n.toFloat
  let dt : Float := 1 / (8 * n.toFloat)
  for (L, exact, words) in fixtures do
    checkFixture L exact words
    let output := limiterEulerStepArray L dx dt input
    let start ← IO.monoNanosNow
    verify s!"{repr L} smoke budget" (checkLimiterStep L dx dt input output (1 / 2^49))
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"E1M {repr L}: {n} cells, checker {elapsed} ns"
  checkBranchFlip .vanLeer
  checkBranchFlip .vanAlbada
  IO.println "E1M replay passed all exact cells, output words, branch flips and checker decisions"

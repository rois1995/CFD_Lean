import CaseFile
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.StageBounds

open CFDLean.Exec E1.Interval FV.Contracts.HighOrderBinary64

def main (args : List String) : IO Unit := do
  let [file, countText] := args | throw (IO.userError "expected case path and step count")
  let some count := countText.toNat? | throw (IO.userError "expected natural step count")
  let config ← IO.ofExcept (CaseFile.decode (← IO.FS.readFile file))
  let resolved ← IO.ofExcept (CaseFile.resolve config)
  let mut native := resolved.initial.map fun row => row[0]!
  let mut state : IntervalState 5120 ← IO.ofExcept (native.mapM fun word => do
    let value ← (decode word).mapError fun e => toString (repr e)
    return (⟨singleton value⟩ : Eval 5120))
  let point (value : ℚ) : Eval 5120 := ⟨singleton value⟩
  let dx : ℚ := 1 / 64
  let dt : ℚ := 1 / 256
  let started ← IO.monoMsNow
  let mut peakWidth : ℚ := 0
  let mut peakDiscrepancy : ℚ := 0
  for i in [0:count] do
    let exact ← IO.ofExcept ((intervalStages (musclIntervalFE (point dx) (point dt)
      (fun _ _ => .ok ()) (fun _ _ => .ok ())) (fun _ _ => .ok ()) state).mapError fun e => toString (repr e))
    let words := nativeStages .musclVanLeer 0 (1/64 : Float) (1/256 : Float) native
    for slot in List.finRange 6 do
      let budget : Budgets := ⟨1 / (2 ^ 24), 1 / (2 ^ 26)⟩
      let bound ← IO.ofExcept ((boundSlot dx budget words[slot] exact[slot]).mapError fun e =>
        s!"step {i+1}, slot {slot.val}: {repr e}")
      peakWidth := max peakWidth bound.width
      peakDiscrepancy := max peakDiscrepancy bound.weightedL1
    state := exact[5]
    native := words[5]
    if (i + 1) % 100 == 0 then IO.println s!"prefix={i+1} elapsed_ms={(← IO.monoMsNow)-started}"
  IO.println s!"steps={count} p=5120 elapsed_ms={(← IO.monoMsNow)-started} peak_width={peakWidth} peak_discrepancy={peakDiscrepancy}"

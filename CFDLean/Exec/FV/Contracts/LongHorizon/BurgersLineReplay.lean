import CFDLean.Exec.E1.SharedInterval
import CFDLean.Exec.FV.Contracts.LongHorizon.ArithmeticStep
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.NativeChecks
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.WenoInterval

/-! Replay the scalar shared SSPRK3 tableau with segment-independent interval state. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean Multidimensional CFDLean.Exec.E1.Interval
open CFDLean.Exec.FV1D.Compatibility
open scoped CFDLean.Exec.E1.Interval

structure BurgersLineReplay where
  reconstruction : CaseFile.Reconstruction
  width : ℚ
  epsilon : ℚ

def BurgersLineReplay.initial {p : Nat} (cells : Nat) (data : Json) : Except String (Array (Eval p)) := do
  let native ← NativeReplay.nativeRow 1 data
  unless native.size == cells do throw "shape"
  native.mapM fun word => do return constant p (← NativeReplay.floatValue word)

private def intervalFailure (failure : HighOrderBinary64.StageFailure) : ArithmeticRefusal :=
  let problem := match failure.reason with
    | .interval error => ArithmeticRefusal.interval error
    | .branchMismatch => ⟨.numerical, "native-branch-mismatch", none⟩
    | .certificateCfl => ⟨.inconclusive, "interval-inconclusive", none⟩
  { problem with slot := some failure.slot }

private def intervalForward {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon dt : Eval p)
    (native : HighOrderBinary64.Frame) : HighOrderBinary64.IntervalAction p :=
  match method with
  | .firstOrder => fun _ state => .ok (Method.sharedStep .forwardEuler dx dt state)
  | .muscl _ => HighOrderBinary64.musclIntervalFE dx dt (fun _ _ => .ok ()) (HighOrderBinary64.branchAudit native)
  | .weno _ => HighOrderBinary64.wenoIntervalFE epsilon dx dt native[0].size (fun _ _ => .ok ())

private def faceTraces {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon : Eval p)
    (state : Array (Eval p)) (i : Fin state.size) : Eval p × Eval p :=
  let width (_ : Fin state.size) := dx
  let reconstruct : ScalarReconstruction (Periodic1D.mesh width (1 : Eval p)) :=
    match method with
    | .firstOrder => firstOrder
    | .muscl _ => Internal.muscl1D .uniformBurgers (limiterSlope .vanLeer)
    | .weno _ => Periodic1D.wenoJS5 epsilon
  (reconstruct (fun j => state[j]) i (i, false), reconstruct (fun j => state[j]) i (i, true))

private def stageCfl {p : Nat} (method : CaseFile.Reconstruction) (dx epsilon dt : Eval p)
    (states : _root_.Vector (Array (Eval p)) 6) : Except ArithmeticRefusal ℚ := do
  let inputSlots : _root_.Vector (Fin 6) 3 := #v[0, 1, 3]
  let mut greatest : ℚ := 0
  for visit in List.finRange 3 do
    let index := inputSlots[visit]
    let state := states[index]
    for i in List.finRange state.size do
      let (left, right) := faceTraces method dx epsilon state i
      let speed := CFDLean.Exec.Scalar.max (CFDLean.Exec.Scalar.abs left) (CFDLean.Exec.Scalar.abs right)
      let cfl ← fromEval (dt * speed / dx)
      greatest := max greatest (← requireUpper cfl (1/2) "cfl" index.val)
  return greatest

def BurgersLineReplay.check {p : Nat} (config : BurgersLineReplay)
    (previous : Array (Eval p)) (observed : ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Array (Eval p))) := do
  let dt ← (decode observed.timestep).mapError ArithmeticRefusal.interval
  unless 0 < config.width && 0 < dt do throw ⟨.invalid, "invalid-parameters", none⟩
  let dx := constant p config.width
  let eps := constant p config.epsilon
  let time := constant p dt
  let states ← (HighOrderBinary64.intervalStages
    (intervalForward config.reconstruction dx eps time observed.slots) (fun _ _ => .ok ()) previous)
    |>.mapError intervalFailure
  let cfl ← stageCfl config.reconstruction dx eps time states
  let slots ← (List.finRange 6).mapM fun i => do
    let bounds ← checkedFrame config.width i.val observed.slots[i] states[i]
    return ({ bounds } : ArithmeticSlot)
  return ⟨dt, states[5], slots.toArray, cfl⟩

end CFDLean.Exec.FV.Contracts.LongHorizon

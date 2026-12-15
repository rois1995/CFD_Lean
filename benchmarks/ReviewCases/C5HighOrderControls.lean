import CFDLean.Exec.FV.Contracts.Entropy.HighOrder
import Lean.Data.Json

open CFDLean.Exec CFDLean.Exec.FV.Contracts.Entropy
open CFDLean.Scalar.FiniteVolume Lean
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def epsilon : ℚ := 1 / 2^20

private def methodName : Method → String
  | .musclVanLeer => "muscl"
  | .wenoJS5 => "weno"

private def emitData (values : Array ℚ) : Json := toJson (values.map toString)

private def rotate (u : Array ℚ) (shift : Nat) : Array ℚ :=
  Array.ofFn fun i : Fin u.size => u[(i.val + shift) % u.size]!

private def fixture (n : Nat) (sign : ℚ) (asymmetric : Bool) : Array ℚ :=
  Array.ofFn fun i : Fin n =>
    let x : ℚ := (2 * (i.val : ℚ) + 1) / (2 * (n : ℚ))
    if asymmetric then 1 + sign * 128 * (x * (1 - x))^4 * (x - 1/2)
    else 1 + sign * 4 * (x * (1 - x))^3

private def stage (method : Method) (dx dt : ℚ) (u : Array ℚ) :
    IO (Array ℚ × StageDecision) :=
  match checkedHighOrderStage method epsilon dx dt 1 u with
  | .ok result => pure result
  | .error why => throw (IO.userError s!"unexpected refusal {repr why}")

private def search (method : Method) : IO (Nat × Array Json) := do
  let mut count := 0
  let mut rows : Array Json := #[]
  for n in ([8,16,32,64] : List Nat) do
    let dx : ℚ := 1 / (n : ℚ)
    for asymmetric in [true,false] do
      for sign in ([-1,1] : List ℚ) do
        for shift in [0,1] do
          let u := rotate (fixture n sign asymmetric) shift
          let faces := candidateFaces method epsilon dx u
          let radius := u.foldl (fun m x => max m |x|) 0
          for c in ([1/16,1/8,1/6] : List ℚ) do
            let dt := c / radius * dx
            require (firstOrderAdmitted dx dt u) "the frozen search violated the first-order CFL"
            let unguarded := candidateAdvance method epsilon dx dt u faces
            let increase := stateEntropy dx unguarded > stateEntropy dx u
            let .ok (checked, decision) := selectCandidate dx dt 1 u (fun _ =>
                (candidateGuard (dt / dx) (fun i => u[i]) faces.get).map (fun _ => fun _ => unguarded)) |
              throw (IO.userError "the frozen search could not take the checked stage")
            require (stateMass dx checked == stateMass dx u) "checked stage changed mass"
            require (stateEntropy dx checked ≤ stateEntropy dx u) "checked stage increased entropy"
            if increase then
              count := count + 1
              if count == 1 then
                let (actual, choice) ← stage method dx dt u
                require (actual == checked && choice == decision) "production callback differed on the counterexample"
              match decision with
              | .highOrder => throw (IO.userError "the counterexample was incorrectly accepted at high order")
              | .firstOrder _ =>
                require (checked == FV1D.Compatibility.uniformBurgersFirstOrder dx dt u) "fallback changed profile"
            else
              require (decision == .highOrder && checked == unguarded) "safe high-order update was discarded"
            rows := rows.push (Json.mkObj [
              ("method", toJson (methodName method)), ("n", toJson n),
              ("asymmetric", toJson asymmetric), ("sign", toJson (toString sign)),
              ("shift", toJson shift), ("c", toJson (toString c)), ("dt", toJson (toString dt)),
              ("input", emitData u), ("faces", emitData faces.toArray), ("output", emitData unguarded),
              ("change", toJson (toString (stateEntropy dx unguarded - stateEntropy dx u)))])
  return (count, rows)

private def requireRefusal {β : Type} (out : Except Refusal β) (expected : Refusal) : IO Unit :=
  match out with
  | .error found => require (found == expected) s!"unexpected refusal {repr found}"
  | .ok _ => throw (IO.userError "refused stage published a successor")

private def synthetic : IO Unit := do
  let u : Array ℚ := #[1,0]
  let g := arrayGrid u.size
  let dx : ℚ := 1/2
  let isNegative : _root_.Vector ℚ 2 := #v[0,1]
  let large : _root_.Vector ℚ 2 := #v[1,0]
  match candidateGuard (1/8) (fun i => u[i]) isNegative.get with
  | .error .negativeProductionMargin => pure ()
  | _ => throw (IO.userError "negative margin did not refuse first")
  let propose (ratio : ℚ) : Except FluxRefusal (Unit → Array ℚ) := do
    candidateGuard ratio (fun i => u[i]) large.get
    return fun _ => Array.ofFn (conservativeUpdate g ratio (fun i => u[i]) large.get)
  requireRefusal (selectCandidate dx (3/4) 1 u (fun _ => propose (3/2)))
    ⟨1, .firstOrderCfl, some .quadraticRemainder⟩
  let .ok (equal, .highOrder) := selectCandidate dx dx 1 u (fun _ => propose 1) |
    throw (IO.userError "threshold equality did not accept")
  require (equal != u && stateEntropy dx equal == stateEntropy dx u) "wrong nonconstant equality"

private def checkRetainedAction (method : Method) (dx : ℚ) (seeds : Array ℚ) : IO Unit := do
  for j in ([3,4,5,6] : List Nat) do
    let ratio : ℚ := 1 / ((2 : ℚ)^j * (7/4))
    let dt : ℚ := ratio * dx
    for shift in [:seeds.size] do
      let u := rotate seeds shift
      let (next, choice) ← stage method dx dt u
      require (choice == .highOrder) "positive control did not retain high order"
      let low : Array ℚ := FV1D.Compatibility.uniformBurgersFirstOrder dx dt u
      require (next != low) "high-order update equaled first order"
      if j == 3 && shift == 0 then
        require (next == method.forward epsilon dx dt u.size u) "high-order update differed from the ordinary profile"

private def checkInvalidInputs (method : Method) : IO Unit := do
  let invalid : Array ℚ := #[0,1,0,-1]
  let negative : Except Refusal (CheckedSchedule ℚ StageDecision) :=
    checkedHighOrder .ssprk3 method epsilon (1/4) (-1/24) invalid
  requireRefusal negative ⟨0, .negativeTimestep, none⟩
  for badWidth in ([0,-1/4] : List ℚ) do
    let bad : Except Refusal (CheckedSchedule ℚ StageDecision) :=
      checkedHighOrder .ssprk3 method epsilon badWidth (1/24) invalid
    requireRefusal bad ⟨0, .invalidWidth, none⟩

private def checkRetainedSchedule (dx : ℚ) (seeds : Array ℚ) : IO Unit := do
  let dt : ℚ := dx * (1/8) / (7/4)
  let .ok high := checkedHighOrder .ssprk3 .musclVanLeer epsilon dx dt seeds |
    throw (IO.userError "the frozen MUSCL SSPRK3 control was refused")
  let .ok low := checkedFirstOrder .ssprk3 dx dt seeds |
    throw (IO.userError "the comparison first-order SSPRK3 control was refused")
  let continued := high.stages.filter (fun f => f.decision == some .highOrder)
  require (continued.size == 3 && high.result != low.result) "the full SSP high-order update was lost"
  require (stateMass dx high.result == stateMass dx seeds && stateEntropy dx high.result ≤ stateEntropy dx seeds)
    "the full SSP entropy or mass check failed"

private def positiveControls : IO Unit := do
  let seeds : Array ℚ := #[1,5/4,3/2,7/4,3/2,5/4,1,3/4]
  let dx : ℚ := 1/8
  for method in ([.musclVanLeer, .wenoJS5] : List Method) do
    checkRetainedAction method dx seeds
    checkInvalidInputs method
  checkRetainedSchedule dx seeds

def main : IO Unit := do
  synthetic
  positiveControls
  let (muscl, musclRows) ← search .musclVanLeer
  let (weno, wenoRows) ← search .wenoJS5
  require (muscl == 60 && weno == 86 && musclRows.size == 96 && wenoRows.size == 96)
    "the frozen search no longer reproduces both families of counterexamples"
  IO.println (Json.mkObj [("muscl_increasing", toJson muscl), ("weno_increasing", toJson weno),
    ("rows", Json.arr (musclRows ++ wenoRows))]).compress

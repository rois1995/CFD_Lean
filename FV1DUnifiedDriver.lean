import Driver
import FV1DDriverStages
import CaseFile.Schema

/-! Unified native driver options, CFL and stage checks. -/

namespace FV1DDriver
open CFDLean.Exec CFDLean.Exec.FV1D

inductive Schedule where
  | fixedSteps (count : Nat)
  | fixedTime (target : Float)
  | adaptive (target : Float)

def Schedule.name : Schedule → String
  | .fixedSteps _ => "fixed-steps"
  | .fixedTime _ => "fixed-to-final-time"
  | .adaptive _ => "adaptive-clipped"

def Schedule.target : Schedule → Option Float
  | .fixedSteps _ => none
  | .fixedTime t | .adaptive t => some t

def Schedule.isFixed : Schedule → Bool
  | .adaptive _ => false
  | _ => true

structure NumericalOptions where
  cfl : Float
  cflMax : Float
  integrator : TimeIntegrator
  schedule : Schedule

def integratorName : TimeIntegrator → String
  | .forwardEuler => "forward-euler"
  | .ssprk2 => "ssprk2"
  | .ssprk3 => "ssprk3"

inductive Model where
  | burgers
  | euler

/-- The frozen FV1D-U coverage table, grouped only where the result IDs coincide. -/
def refinementIds (model : Model) (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) : List String :=
  let ids := match model, r, s, mesh with
    | .burgers, .firstOrder, .forwardEuler, .uniform _ => ["FVA-B", "E0-S"]
    | .burgers, .firstOrder, .forwardEuler, .explicit _ => ["FVNA-F"]
    | .burgers, .firstOrder, _, .uniform _ => ["E0-S"]
    | .burgers, .firstOrder, _, .explicit _ => ["U-B1"]
    | .burgers, .muscl _, _, .uniform _ => ["E0c-S"]
    | .burgers, .muscl _, _, .explicit _ => ["FVNA-M"]
    | .burgers, .wenoJS5 _, .forwardEuler, .uniform _ => ["B-F", "G-P"]
    | .burgers, .wenoJS5 _, .forwardEuler, .explicit _ => ["B-F"]
    | .burgers, .wenoJS5 _, .ssprk2, _ => ["U-B1"]
    | .burgers, .wenoJS5 _, .ssprk3, .uniform _ => ["B-3", "G-P"]
    | .burgers, .wenoJS5 _, .ssprk3, .explicit _ => ["B-3"]
    | .euler, .firstOrder, .forwardEuler, .uniform _ => ["FVA-E"]
    | .euler, .firstOrder, .forwardEuler, .explicit _ => ["FVNA-F"]
    | .euler, .muscl .minmod, .forwardEuler, _ => ["E-F"]
    | .euler, .muscl .minmod, _, _ => ["U-S1"]
    | .euler, .muscl _, .forwardEuler, _ => ["U-L2"]
    | .euler, .muscl _, _, _ => ["U-L2", "U-S1"]
    | .euler, .wenoJS5 _, .forwardEuler, .uniform _ => ["E-F", "G-P"]
    | .euler, .wenoJS5 _, .forwardEuler, .explicit _ => ["E-F"]
    | .euler, _, _, _ => ["U-S1"]
  ids ++ ["U-I"]

/-- Speed and the left owner of its face, or the owner of an invalid speed. -/
abbrev Radius := Except Nat (Float × Nat)

private def faceMaximum {S : Type} {n : Nat} (pair : Fin n → S × S)
    (speed : S → Float) : Radius := do
  let endpoints := Vector.ofFn pair
  let mut result := (0.0, 0)
  for i in List.finRange n do
    let a := speed endpoints[i].2
    let b := speed endpoints[nextIdx i].1
    if !a.isFinite || !b.isFinite || a < 0 || b < 0 then throw i.val
    let radius := max a b
    if radius > result.1 then result := (radius, i.val)
  return result

def burgersRadius (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (u : Array Float) : Radius :=
  let w := mesh.toWidths u.size
  let pair (i : Fin u.size) := match r, mesh with
    | .firstOrder, _ => (u[i], u[i])
    | .muscl l, .uniform _ => (limFaceMinus l u i, limFacePlus l u i)
    | .muscl l, .explicit _ => (nuRightState l w u (prevIdx i), nuLeftState l w u i)
    | .wenoJS5 ε, _ => wenoCell ε (fun j => widthAt w j.val) (fun j => u[j]) i
  faceMaximum pair Float.abs

def eulerRadius (r : ReconstructionOption Float) (mesh : MeshOption Float) (γ : Float)
    (valid : EulerState Float → Bool) (u : Array (EulerState Float)) : Radius :=
  let model := euler (1 : Float) 2 γ Float.abs Float.sqrt max
  faceMaximum (eulerSelectedPair r valid (mesh.toWidths u.size) u) (fun q => model.speed q q)

structure Physics (S : Type) where
  valid : S → Bool
  invalid : String
  radius : Array S → Radius
  fe : Float → Array S → Array S
  blend : Float → Array S → Float → Array S → Array S
  step : Float → Array S → Array S

private def checkState {S : Type} (physics : Physics S) (step : Nat) (stage : String)
    (u : Array S) : Except String Unit := do
  if let some cell := u.findIdx? (fun q => !physics.valid q) then
    throw s!"step {step} stage {stage} cell {cell}: {physics.invalid}"

private def checkedRadius {S : Type} (physics : Physics S) (step : Nat) (stage : String)
    (u : Array S) : Except String (Float × Nat) := do
  checkState physics step stage u
  (physics.radius u).mapError fun cell =>
    s!"step {step} stage {stage} cell {cell}: invalid Rusanov face speed"

/-- Nat is unbounded. Decode an integral binary64 value without a saturating UInt64 conversion. -/
private def stepCount (ratio : Float) : Except String Nat := do
  if !ratio.isFinite then throw "fixed timestep count must be finite"
  let bits := (max 1 ratio.ceil).toBits.toNat
  let significand := bits % 2^52 + 2^52
  let exponent := bits / 2^52 % 2048
  return if exponent >= 1075 then significand * 2^(exponent - 1075)
    else significand / 2^(1075 - exponent)

/-- Largest number of time steps a run may plan or take. -/
def maxSteps : Nat := 10 ^ 9

private def stepCapMessage : String := s!"the run needs more than {maxSteps} time steps (step limit)"

structure Plan where
  count : Option Nat
  dt : Option Float

def planRun {S : Type} (options : NumericalOptions) (h : Float) (physics : Physics S)
    (u : Array S) : Except String Plan := do
  if let .fixedSteps 0 := options.schedule then
    checkState physics 0 "initial" u
    return ⟨some 0, none⟩
  let (speed, _) ← checkedRadius physics 0 "initial" u
  let limit := options.cfl * h
  if !limit.isFinite || limit <= 0 then throw "CFL times minimum width must be finite and positive"
  let initialDt := limit / speed
  match options.schedule with
  | .adaptive _ => return ⟨none, none⟩
  | .fixedSteps n =>
    if speed == 0 then throw "zero initial speed requires time.final_time"
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    if n > maxSteps then throw stepCapMessage
    return ⟨some n, some initialDt⟩
  | .fixedTime target =>
    if speed == 0 then return ⟨some 1, some target⟩
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    let n ← stepCount (target / initialDt)
    if n > maxSteps then throw stepCapMessage
    return ⟨some n, some (target / n.toFloat)⟩

structure StageCfl where
  maximum : Float := 0
  abovePlanned : Nat := 0

private def advance {S : Type} (physics : Physics S) (options : NumericalOptions) (h dt : Float)
    (step : Nat) (u : Array S) : Except String (Array S × StageCfl) := do
  let observe (stage : Nat) (v : Array S) : StateT StageCfl (Except String) Unit := do
    let (speed, cell) ← checkedRadius physics step (toString stage) v
    let used := dt * speed / h
    -- Allow roundoff from the separately rounded product and quotient at the CFL boundary.
    if !used.isFinite || dt * speed > options.cflMax * h * (1 + 1e-12) then
      throw s!"step {step} stage {stage} cell {cell}: CFL stop (nu_eff={sci used}, NU={sci options.cfl}, NUMAX={sci options.cflMax})"
    let excess := if used > options.cfl * (1 + 1e-12) && used <= options.cflMax then 1 else 0
    modify fun summary => ⟨max used summary.maximum, summary.abovePlanned + excess⟩
  let (_, summary) ← (stages options.integrator observe (physics.fe dt) physics.blend u).run {}
  let next := physics.step dt u
  checkState physics step "final" next
  return (next, summary)

structure SavedStep (S : Type) where
  number : Nat
  time : Float
  dt : Float
  cfl : Float
  final : Bool
  input : Array S
  output : Array S

def evolve {S : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (h : Float) (initial : Array S) (save : SavedStep S → IO Unit) :
    IO (Except String (Nat × Float × Array S × StageCfl)) := do
  if plan.count == some 0 then return .ok (0, 0, initial, {})
  let target := options.schedule.target
  let mut t := 0.0
  let mut u := initial
  let mut steps := 0
  let mut summary : StageCfl := {}
  repeat
    let i := steps + 1
    if i > maxSteps then return .error stepCapMessage
    let remaining := target.getD 0 - t
    let dt ← match plan.dt with
      | some dt => pure dt
      | none =>
        match checkedRadius physics i "1" u with
        | .error msg => return .error msg
        | .ok (speed, _) => pure (if speed == 0 then remaining else min (options.cfl * h / speed) remaining)
    let time := match plan.count, target with
      | some k, some finish => if i == k then finish else i.toFloat * dt
      | some _, none => i.toFloat * dt
      | none, some finish => if dt == remaining then finish else min finish (t + dt)
      | none, none => t + dt
    if !dt.isFinite || dt <= 0 || !time.isFinite || time <= t || t + dt <= t then
      return .error s!"step {i} stage 1: timestep cannot advance time"
    let final := plan.count.elim (target.any (time >= ·)) (i == ·)
    match advance physics options h dt i u with
    | .error msg => return .error msg
    | .ok (next, stageCfl) =>
      save ⟨i, time, dt, stageCfl.maximum, final, u, next⟩
      summary := ⟨max summary.maximum stageCfl.maximum, summary.abovePlanned + stageCfl.abovePlanned⟩
      if final then return .ok (i, time, next, summary)
      steps := i
      t := time
      u := next

end FV1DDriver

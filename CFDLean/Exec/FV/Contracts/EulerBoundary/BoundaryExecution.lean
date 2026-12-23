import CFDLean.Exec.FV.BoundaryTransfer
import CFDLean.Exec.FV.Contracts.EulerBoundary.Open
import CFDLean.Exec.FV.Contracts.EulerFace.CellReplay
import CFDLean.Exec.E1.ExactStep

/-! Resolve one physical boundary incidence, retaining its demanded samples. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area)
open Mesh2D.Euler (State normalMomentum pressure)
open CartesianEuler (pack)
open scoped E1

inductive RefusalSite where
  | interior (face node : Nat)
  | boundary (face node : Nat)
  | chain (cell : Nat) (axis : String) (sample edge : Nat) (areaReversed : Bool)
  deriving Repr

inductive RefusalPass where
  | high
  | low
  deriving Repr

inductive MeanBudgetSite where
  | epoForward
  | classicLow
  | reconstructionLowWeak
  | reconstructionConstantLow
  | reconstructionHighUnavailable
  | reconstructionSearchBaseline
  | reconstructionSelected
  deriving Repr

structure MeanBudgetRefusal where
  site : MeanBudgetSite
  operands : Lean.Json

structure RefusalEvidence where
  pair : Option Lean.Json := none
  site : Option RefusalSite := none
  pass : Option RefusalPass := none
  branch : Option String := none
  timeWord : Option String := none
  budgetRungs : Array (Nat × E1.Interval.Result) := #[]
  budgetConstructionErrors : Array (Nat × String) := #[]
  meanBudget : Option MeanBudgetRefusal := none

instance : Repr RefusalEvidence where
  reprPrec data _ := repr (data.pair.map Lean.Json.compress, data.site, data.pass, data.branch, data.timeWord)

structure FaceFailure where
  reason : String
  field : Option ExteriorField := none
  attempts : Array ExteriorField := #[]
  node : Option Nat := none
  cell : Option Nat := none
  evidence : RefusalEvidence := {}
  deriving Repr

def FaceFailure.atSite (problem : FaceFailure) (site : RefusalSite) : FaceFailure :=
  { problem with evidence := { problem.evidence with site := some site } }

def FaceFailure.inPass (problem : FaceFailure) (pass : RefusalPass) : FaceFailure :=
  { problem with evidence := { problem.evidence with pass := some pass } }

def FaceFailure.atBranch (problem : FaceFailure) (branch : String) : FaceFailure :=
  { problem with evidence := { problem.evidence with branch := some branch } }

def FaceFailure.atTime (problem : FaceFailure) (time : Float) : FaceFailure :=
  { problem with evidence := { problem.evidence with timeWord := some (CaseFile.word time) } }

private def sampleReason : SampleRefusal → String
  | .missingInflow => "missing-inflow-data"
  | .missingOutflow => "missing-outflow-pressure"
  | .missingFarField => "missing-far-field-data"
  | .nonfinite => "nonfinite-required-boundary-sample"
  | .nonpositive => "nonpositive-required-boundary-sample"
  | .stagnant => "stagnant-open"
  | .sonic => "sonic-open"
  | .incompatibleInflow => "incompatible-supersonic-inflow"

inductive ResolvedBoundary (α : Type) where
  | slipWall (realization : WallRealization)
  | symmetry
  | openBoundary (data : OpenData α)
  | farField (data : BoundaryPrimitive α)
  | copyOwner

def ResolvedBoundary.name {α : Type} : ResolvedBoundary α → String
  | .slipWall .pressure => "slip-wall-pressure"
  | .slipWall .reflectedRusanov => "slip-wall-reflected"
  | .symmetry => "symmetry"
  | .openBoundary data => data.name
  | .farField _ => "far-field"
  | .copyOwner => "copy-owner"

def ResolvedBoundary.reflected {α : Type} : ResolvedBoundary α → Bool
  | .slipWall .reflectedRusanov | .symmetry => true
  | _ => false

private def primitiveSamples {α : Type} (w : BoundaryPrimitive α) : Array (ExteriorField × α) :=
  #[(.rho, w.density), (.p, w.pressure), (.vx, w.velocity.1), (.vy, w.velocity.2)]

def ResolvedBoundary.samples {α : Type} : ResolvedBoundary α → Array (ExteriorField × α)
  | .openBoundary (.subsonicInflow w) | .openBoundary (.supersonicInflow w) | .farField w =>
    primitiveSamples w
  | .openBoundary (.subsonicOutflow p) => #[(.p, p)]
  | _ => #[]

def admissibleQ (gamma : ℚ) (u : State ℚ) : Bool :=
  1 < gamma && 0 < u 0 && 0 < pressure gamma u

def admissibleFloat (gamma : Float) (u : CartesianEuler.State Float) : Bool :=
  let p := pressure gamma u.get
  u.toArray.all Float.isFinite && (0 : Float) < u[0] && p.isFinite && (0 : Float) < p

def resolveBoundary {α : Type} (gamma : ℚ) (area : Area ℚ) (owner : State ℚ)
    (policy : Policy) (sample : ExteriorField → Option α) (decode : α → Option ℚ) :
    Except FaceFailure (ResolvedBoundary α) := do
  unless 0 < areaSquare area do throw { reason := "invalid-boundary-geometry" }
  unless admissibleQ gamma owner do throw { reason := "invalid-boundary-state" }
  let resolved : Sampling (ResolvedBoundary α) := match policy with
    | .slipWall realization => pure (.slipWall realization)
    | .symmetry => pure .symmetry
    | .openBoundary => ResolvedBoundary.openBoundary <$> prepareOpen gamma area owner sample decode
    | .farField => ResolvedBoundary.farField <$> prepareFarField sample decode
    | .copyOwner => pure .copyOwner
  let (result, attempts) := resolved.run.run #[]
  result.mapError fun error => { reason := sampleReason error.reason, field := error.field, attempts }

def exactWord (value : Float) : Except FaceFailure ℚ :=
  (E1.value value).elim (.error { reason := "nonfinite-word" }) Except.ok

def exactArea (area : Area Float) : Except FaceFailure (Area ℚ) := do
  return (← exactWord area.1, ← exactWord area.2)

def exactState (u : CartesianEuler.State Float) : Except FaceFailure (State ℚ) :=
  (EulerFace.decodeState u.get).mapError fun _ => { reason := "nonfinite-word" }

variable {α : Type} [Scalar α] [∀ k, OfNat α k]

def fixedRusanov (model : Model α (Area α) (CartesianEuler.State α)) (rate : α)
    (area : Area α) (left right : CartesianEuler.State α) : CartesianEuler.State α :=
  rusanov { model with speed := fun _ _ _ => rate } (1/2) area left right

/-- Preserve the physical law independently of the selected two-state flux. -/
def boundaryTransfer (gamma : α) (area : Area α) (owner : CartesianEuler.State α)
    (wallRate : α) (resolved : ResolvedBoundary α) : BoundaryTransfer (CartesianEuler.State α) :=
  match resolved with
  | .slipWall .pressure => .prescribed (pack (pressureWall (pressure gamma owner.get) area))
  | .slipWall .reflectedRusanov | .symmetry =>
    .prescribed (pack (reflectedWall gamma area wallRate owner.get))
  | .openBoundary data => .prescribed (pack (openTransfer gamma area owner.get data))
  | .farField w => .exterior (pack (w.conserved gamma))
  | .copyOwner => .exterior owner

def realizedTransfer (model : Model α (Area α) (CartesianEuler.State α))
    (gamma : α) (area : Area α) (owner : CartesianEuler.State α) (rate : α)
    (resolved : ResolvedBoundary α) : CartesianEuler.State α :=
  (boundaryTransfer gamma area owner rate resolved).evaluate (fixedRusanov model rate) area owner

private def boundaryEndpoint (gamma : α) (area : Area α)
    (owner : CartesianEuler.State α) (resolved : ResolvedBoundary α) :
    CartesianEuler.State α :=
  match resolved with
  | .openBoundary (.subsonicInflow w) =>
    let v := incomingVelocity area (normalMomentum owner.get area / owner[0]) w.velocity
    pack ({w with velocity := v}.conserved gamma)
  | .openBoundary (.supersonicInflow w) | .farField w => pack (w.conserved gamma)
  | _ => owner

def checkReflection (gamma : ℚ) (area : Area ℚ) (owner : State ℚ) (rate : ℚ) :
    Except FaceFailure Unit := do
  unless |normalMomentum owner area / owner 0| ≤ rate do
    throw { reason := "wall-speed-too-small" }
  unless 0 < reflectedPressure gamma area rate owner do
    throw { reason := "nonpositive-wall-pressure" }

structure NativeBoundary where
  policy : Policy
  resolved : ResolvedBoundary Float
  coefficient : Float
  effectivePressure : Option Float
  transfer : CartesianEuler.State Float

/-- A flux selector may supply a coefficient only for a state-providing boundary.
Direct transfers retain their wall or open-boundary rate, with no selector evidence. -/
def prepareNativeBoundaryWith {E : Type} (model : Model Float (Area Float) (CartesianEuler.State Float))
    (select : Area Float → CartesianEuler.State Float → CartesianEuler.State Float →
      Except FaceFailure (Float × E))
    (gamma : Float) (area : Area Float) (owner : CartesianEuler.State Float)
    (policy : Policy) (sample : ExteriorField → Option Float) : Except FaceFailure (NativeBoundary × Option E) := do
  let g ← exactWord gamma
  let a ← exactArea area
  let u ← exactState owner
  let resolved ← resolveBoundary g a u policy sample E1.value
  let opposite := boundaryEndpoint gamma area owner resolved
  unless admissibleFloat gamma owner do throw { reason := "inadmissible-native-boundary-owner" }
  let oppositeExact ← exactState opposite
  unless admissibleFloat gamma opposite && admissibleQ g oppositeExact do
    throw { reason := "inadmissible-native-boundary-exterior", attempts := resolved.samples.map Prod.fst }
  let (rate, selected) ← match resolved with
    | .farField _ | .copyOwner =>
      let (rate, evidence) ← (select area owner opposite).mapError (·.atBranch resolved.name)
      pure (rate, some evidence)
    | _ => pure (model.speed area owner opposite, none)
  let exactRate ← exactWord rate
  unless 0 < exactRate do throw { reason := "nonpositive-face-rate" }
  let effective ← match resolved with
    | .slipWall .pressure => pure (some (pressure gamma owner.get))
    | .slipWall .reflectedRusanov | .symmetry => do
      checkReflection g a u exactRate
      let p := reflectedPressure gamma area rate owner.get
      unless p.isFinite && 0 < p do throw { reason := "nonpositive-wall-pressure" }
      pure (some p)
    | _ => pure none
  let transfer := match effective with
    | some p => pack (pressureWall p area)
    | none => realizedTransfer model gamma area owner rate resolved
  unless transfer.toArray.all Float.isFinite do throw { reason := "nonfinite-transfer" }
  return (⟨policy, resolved, rate, effective, transfer⟩, selected)

def prepareNativeBoundary (model : Model Float (Area Float) (CartesianEuler.State Float))
    (gamma : Float) (area : Area Float) (owner : CartesianEuler.State Float)
    (policy : Policy) (sample : ExteriorField → Option Float) : Except FaceFailure NativeBoundary :=
  Prod.fst <$> prepareNativeBoundaryWith model (fun a l r => pure (model.speed a l r, ()))
    gamma area owner policy sample

structure ReferenceBoundary where
  resolved : ResolvedBoundary ℚ
  transfer : CartesianEuler.State ℚ
  faceEvidence : Option EulerFace.FaceEvidence

def prepareReferenceBoundary (model : Model ℚ (Area ℚ) (CartesianEuler.State ℚ))
    (gamma : ℚ) (area : Area ℚ) (owner : CartesianEuler.State ℚ)
    (hint : NativeBoundary) : Except FaceFailure ReferenceBoundary := do
  let rate ← exactWord hint.coefficient
  let samples ← hint.resolved.samples.mapM fun (field, word) => do
    return (field, ← exactWord word)
  let resolved ← (resolveBoundary gamma area owner.get hint.policy
    (fun field => (samples.find? fun entry => entry.1 == field).map Prod.snd) some).mapError fun e =>
      if e.reason == "invalid-boundary-state" || e.reason == "invalid-boundary-geometry"
      then e else { e with reason := "reference-branch-mismatch" }
  unless resolved.name == hint.resolved.name && resolved.samples.map Prod.fst == samples.map Prod.fst do
    throw { reason := "reference-branch-mismatch" }
  if resolved.reflected then checkReflection gamma area owner.get rate
  let ev ← match resolved with
    | .farField w => do
      let data : EulerFace.FaceData := ⟨gamma, area, rate, owner.get, w.conserved gamma⟩
      some <$> ((EulerFace.checkReferenceFace data).result.mapError fun _ => { reason := "far-field-entropy-refused" })
    | _ => pure none
  return ⟨resolved, realizedTransfer model gamma area owner rate resolved, ev⟩

end CFDLean.Exec.FV.Contracts.EulerBoundary

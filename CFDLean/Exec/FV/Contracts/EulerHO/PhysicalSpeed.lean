import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage
import CFDLean.Exec.FV.Contracts.EulerHO.BudgetEnclosure
import CFDLean.Exec.FV.Contracts.EulerBoundary.Diagnostics
import CFDLean.Exec.FV.Contracts.EulerFace.AreaWave

/-! The selected full-area coefficient feeds both the flux and the stage rate. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary EulerFace Mesh2D

private def areaSeed (data : FaceData) : Except WaveRefusal (WaveChoice × List Nat) :=
  match selectAreaWaveBound 160 data with
  | .ok picked => .ok (picked, [160])
  | .error .ambiguousVacuum | .error .pressureBudget =>
    (selectAreaWaveBound 320 data).map (fun picked => (picked, [160, 320]))
  | .error error => .error error

/-- The factor maps the pair check's units to the applied area coefficient.
For an oblique area the pair is checked directly in the applied units. -/
structure PhysicalSpeedSelection where
  choice : Selection
  normal : Area Rat
  measure : Rat

inductive RefusalPairRoute where
  | axisAligned
  | oblique
  | epoDirect

private def RefusalPairRoute.name : RefusalPairRoute → String
  | .axisAligned => "axis-aligned"
  | .oblique => "oblique"
  | .epoDirect => "epo-direct"

def pairRefusalJson (route : RefusalPairRoute) (policy : String)
    (area : Area Float) (left right : NativeState) (data : FaceData) (measure : ℚ)
    (reversed : Bool) (refused : CheckedCoefficientRefusal) (coefficientSource : String)
    (seed : Option WaveChoice := none) (seedPrecisions : List Nat := []) : Json :=
  Json.mkObj [
    ("route", toJson route.name), ("policy", toJson policy), ("gamma", toJson (rationalString data.gamma)),
    ("area_words", toJson #[CaseFile.word area.1, CaseFile.word area.2]),
    ("left_words", toJson (nativeWords left)), ("right_words", toJson (nativeWords right)),
    ("reversed", toJson reversed),
    ("normal", toJson #[rationalString data.normal.1, rationalString data.normal.2]),
    ("measure", toJson (rationalString measure)),
    ("coefficient_word", toJson (CaseFile.word refused.word)),
    ("coefficient_source", toJson coefficientSource),
    ("effective_speed", toJson ((E1.value refused.word).map fun q => rationalString (q / measure))),
    ("seed_word", toJson (seed.map fun value => CaseFile.word value.coefficient)),
    ("seed_precision_bits", toJson seedPrecisions),
    ("check", (faceControlResult ⟨refused.precisions, .error refused.reason⟩).1)]

/-- Axis-aligned faces retain F7's normalized route. The oblique route
checks the pair directly with its exact oriented area and applied coefficient. -/
def physicalSpeed (policy : Option SpeedPolicy) (gamma : Rat) (model : FaceModel) :
    FaceSelector (Option PhysicalSpeedSelection) :=
  fun area left right => do
    let some policy := policy | return (model.speed area left right, none)
    let original ← exactArea area
    let l ← exactState left
    let r ← exactState right
    let reversed := original.1 < 0 || (original.1 == 0 && original.2 < 0)
    let canonical := if reversed then (-original.1, -original.2) else original
    let (a, b) := if reversed then (r, l) else (l, r)
    let (normal, measure) := if canonical.2 == 0 then ((1, 0), canonical.1)
      else if canonical.1 == 0 then ((0, 1), canonical.2) else (canonical, 1)
    unless 0 < measure do throw { reason := "invalid-face-geometry" }
    let data : FaceData := ⟨gamma, normal, 0, a, b⟩
    let seedChoice := fun (_ : Unit) =>
      if canonical.1 == 0 || canonical.2 == 0 then waveSeed data measure else areaSeed data
    let picked ← (selectSpeedEvidenceUsing policy data measure
        (fun () => model.speed area left right) none seedChoice).mapError fun refusal =>
      let route : RefusalPairRoute := if canonical.1 == 0 || canonical.2 == 0 then .axisAligned else .oblique
      let pair := refusal.coefficient.map fun checked =>
        pairRefusalJson route policy.name area left right data measure reversed checked
          "selected-coefficient" refusal.seed refusal.seedPrecisions
      { reason := refusal.reason, evidence := { pair } }
    return (picked.coefficient, some ⟨picked, normal, measure⟩)

end CFDLean.Exec.FV.Contracts.EulerHO

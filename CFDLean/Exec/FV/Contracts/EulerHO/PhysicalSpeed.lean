import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage
import CFDLean.Exec.FV.Contracts.EulerFace.AreaWave

/-! The selected full-area coefficient feeds both the flux and the stage rate. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary EulerFace Mesh2D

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
    let picked ← (selectSpeedUsing policy data measure (fun () => model.speed area left right) none seedChoice)
      |>.mapError fun reason => { reason }
    return (picked.coefficient, some ⟨picked, normal, measure⟩)

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalSpeed

open CFDLean CFDLean.Exec CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.EulerHO
open CFDLean.Exec.FV.Contracts.EulerBoundary
open CFDLean.Exec.FV.Contracts.EulerFace

private def expect {α : Type} (value : Except FaceFailure α) : IO α :=
  IO.ofExcept (value.mapError (IO.userError ∘ (·.reason)))

def main : IO Unit := do
  let gamma : Float := 1.5
  let model := CartesianEuler.model gamma Float.abs Float.sqrt max (admissibleFloat gamma)
  let left : NativeState := #v[1, 0.125, 0.0625, 2]
  let right : NativeState := #v[1.125, 0.0625, 0.125, 1.75]
  let area : Mesh2D.Area Float := (1, -0.5)
  let (wave, chosen) ← expect (physicalSpeed (some .waveBound) 1.5 model area left right)
  let some chosen := chosen | throw (IO.userError "wave-bound face lacked evidence")
  let some seed := chosen.choice.seed | throw (IO.userError "oblique wave enclosure missing")
  let decoded ← expect (exactWord wave)
  unless seed.enclosure.radiusUpper ≤ decoded && chosen.choice.effectiveSpeed == decoded && chosen.measure == 1 do
    throw (IO.userError "wave coefficient could not be tied to the applied area rate")
  let (reversed, _) ← expect (physicalSpeed (some .waveBound) 1.5 model (-area.1, -area.2) right left)
  unless wave.toBits == reversed.toBits do throw (IO.userError "orientation changed selected wave coefficient")
  let (greedy, chosen) ← expect (physicalSpeed (some .greedy) 1.5 model area left right)
  let some chosen := chosen | throw (IO.userError "greedy face lacked evidence")
  unless greedy ≤ wave && !chosen.choice.probes.isEmpty do
    throw (IO.userError "greedy policy did not search below the oblique seed")
  match physicalSpeed (some .waveBound) 1.75 model area left right with
  | .error problem => unless problem.reason == "wave-bound-gamma" do throw (IO.userError problem.reason)
  | .ok _ => throw (IO.userError "oblique wave bound failed to guard its gas domain")
  IO.println "oblique wave bound, orientation, greedy probes and gamma refusal passed"

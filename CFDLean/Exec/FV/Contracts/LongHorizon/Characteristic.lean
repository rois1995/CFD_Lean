import CFDLean.Exec.FV.Contracts.LongHorizon.Basis
import CFDLean.Exec.FV.Contracts.LongHorizon.EulerLineReplay

/-! E1W-E frozen Euler coordinates for the experimental enclosure comparison. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open scoped CFDLean.Exec.E1.Interval

/-- Use the same frozen rational velocity and sound speed as the historical
E1W-E basis. The basis and analytic inverse share exactly those inputs. -/
def eulerCharacteristicBasis {p : Nat} (gamma : ℚ) (state : EulerState (Eval p)) :
    Except ArithmeticRefusal (Basis 3) := do
  let g := Multidimensional.constant p gamma
  let density ← fromEval (state 0)
  let gasPressure ← fromEval (pressure (Multidimensional.constant p 1) CFDLean.Exec.Scalar.two g state)
  unless 1 < gamma && 0 < density.lower && 0 < gasPressure.lower do
    throw ⟨.inconclusive, "characteristic-domain", none⟩
  let velocity := (← fromEval (state 1 / state 0)).lower
  let speed := (← fromEval (evalSqrt (g * pressure (Multidimensional.constant p 1) CFDLean.Exec.Scalar.two g state / state 0))).lower
  unless 0 < speed do throw ⟨.inconclusive, "characteristic-domain", none⟩
  let kinetic := velocity * velocity / 2
  let thermal := speed * speed / (gamma - 1)
  let enthalpy := kinetic + thermal
  let acousticDensity := kinetic / thermal
  let acousticMomentum := -velocity / thermal
  let acousticEnergy := 1 / thermal
  let oddDensity := -velocity / speed
  let oddMomentum := 1 / speed
  let physical : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![1, 1, 1], ![velocity - speed, velocity, velocity + speed],
      ![enthalpy - velocity * speed, kinetic, enthalpy + velocity * speed]]
  let characteristic : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![(acousticDensity - oddDensity) / 2, (acousticMomentum - oddMomentum) / 2, acousticEnergy / 2],
      ![1 - acousticDensity, -acousticMomentum, -acousticEnergy],
      ![(acousticDensity + oddDensity) / 2, (acousticMomentum + oddMomentum) / 2, acousticEnergy / 2]]
  let basis : Basis 3 := ⟨characteristic, physical⟩
  unless basis.valid do throw ⟨.invalid, "invalid-basis", none⟩
  return basis

private def maximumWidth {p : Nat} (state : EulerState (Eval p)) : Except ArithmeticRefusal ℚ := do
  let boxes ← (List.finRange 3).mapM fun i => fromEval (state i)
  return boxes.foldl (fun widest box => max widest (box.upper - box.lower)) 0

def checkEulerCharacteristic {p : Nat} (config : EulerLineReplay) (bases : Array (Basis 3))
    (previous : Array (EulerState (Eval p))) (observed : Multidimensional.ObservedStep) :
    Except ArithmeticRefusal (ArithmeticStep (Array (EulerState (Eval p)))) := do
  let accepted ← config.check previous observed
  unless accepted.enclosure.size == bases.size do throw ⟨.invalid, "shape", none⟩
  let changed ← (bases.zip accepted.enclosure).mapM fun (basis, state) => do
    let (forward, recovered) ← (changeBoxBasis basis state).mapError fun reason => ⟨.invalid, reason, none⟩
    return (recovered, ← maximumWidth forward, ← maximumWidth recovered)
  let expected := Multidimensional.materializeEulerArray (changed.map Prod.fst)
  let width := changed.foldl (fun widest entry => max widest entry.2.1) 0
  let restoredWidth := changed.foldl (fun widest entry => max widest entry.2.2) 0
  return { accepted with enclosure := expected, basisWidth := some width, restoredBasisWidth := some restoredWidth }

end CFDLean.Exec.FV.Contracts.LongHorizon

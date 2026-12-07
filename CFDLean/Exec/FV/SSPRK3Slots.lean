import CFDLean.Exec.FV.Tableau

namespace CFDLean.Exec.FV

/-- The five computed slots of the pure autonomous SSPRK3 schedule. -/
def ssprk3Slots {α X : Type} [Scalar α] (one : α)
    (step : X → X) (blend : α → X → α → X → X) (u : X) : Vector X 5 :=
  let tab := ssprk3Tableau one
  let slots : Vector X 6 := runTableau.evaluate (M := Id) tab
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => step) (fun _ => blend)
    () () u tab.count (Nat.le_refl _)
  #v[slots[1], slots[2], slots[3], slots[4], slots[5]]

theorem ssprk3Slots_eq {α X : Type} [Scalar α] (one : α)
    (step : X → X) (blend : α → X → α → X → X) (u : X) :
    ssprk3Slots one step blend u =
      (let first := step u
       let second := step first
       let stage := blend Scalar.threeQuarters u Scalar.quarter second
       let third := step stage
       #v[first, second, stage, third, blend Scalar.third u Scalar.twoThirds third]) := by
  rfl

end CFDLean.Exec.FV

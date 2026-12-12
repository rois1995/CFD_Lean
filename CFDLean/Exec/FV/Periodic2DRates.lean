import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.Indexed2D
import CFDLean.Exec.PeriodicBurgers

/-! The validated periodic Burgers face coefficient for the common cell-rate path. -/

namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open FV

variable {α : Type} [Scalar α]

/-- Use the legacy integrated Burgers dissipation on the whole ordered pair of traces. -/
def faceRate (valid : α → Bool) : FaceRate (Mesh2D.Area α) α α :=
  fun area left right =>
    let value := dissipation area left right
    if valid left && valid right && valid value then some value else none

end CFDLean.Exec.Mesh2D.PeriodicBurgers

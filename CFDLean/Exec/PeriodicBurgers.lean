import CFDLean.Exec.PeriodicMUSCL
import CFDLean.Exec.FV.Tableau
import CFDLean.Exec.FV.Instances.Burgers

/-! Indexed Rusanov stepping for Burgers with physical flux in the direction (1, 1). -/
namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open PeriodicMUSCL

variable {α : Type} [Scalar α]

/-- Integrated local speed for the same ordered traces used by the transfer. -/
def dissipation (area : Area α) (left right : α) : α :=
  FV.Instances.burgersDiagonal.speed area left right

end CFDLean.Exec.Mesh2D.PeriodicBurgers

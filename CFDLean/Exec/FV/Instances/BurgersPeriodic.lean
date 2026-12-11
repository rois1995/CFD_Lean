import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.FV.TimeCompatibility
import CFDLean.Exec.FV.Instances.Burgers

/-! Shared uniform periodic Burgers finite-volume step and autonomous time update. -/

namespace CFDLean.Exec.FV1D.Compatibility

open FV

variable {α : Type} [Scalar α]

/-- Preserve the unit-face flux and speed expressions used by the one-dimensional profiles. -/
def legacyBurgers : FV.Model α α α :=
  let model : FV.Model α α α := FV.Instances.burgers
  { model with
    flux := fun _ => Scalar.burgersFlux
    speed := fun _ l r => Scalar.max (Scalar.abs l) (Scalar.abs r)
    admissible := fun _ => (true : Bool) = true }

def uniformBurgersFirstOrder (dx dt : α) (u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
    (scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

/-- Use the same uniform first-order spatial operator in every autonomous stage. -/
def uniformBurgersSchedule (method : TimeIntegrator) (dx dt : α) (a : Array α) : Array α :=
  runLegacySchedule method (uniformBurgersFirstOrder dx dt) axpby a

end CFDLean.Exec.FV1D.Compatibility

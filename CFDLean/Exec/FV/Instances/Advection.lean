import CFDLean.Exec.FV.Periodic1D

namespace CFDLean.Exec.FV.Instances

def advection {α : Type} [Scalar α] (velocity : α) : Model α α α where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux area value := (velocity * area) * value
  speed area _ _ := Scalar.abs (velocity * area)
  admissible := fun _ => True
  testAdmissible := fun _ => true

end CFDLean.Exec.FV.Instances

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} [Scalar α] [LE α] [DecidableLE α] [OfNat α 1] {n : Nat}
variable (width : Fin n → α) (velocity : α) (reconstruct : ScalarReconstruction (mesh width 1))

abbrev advectionStep :=
  advancePeriodic width 1 (Instances.advection velocity) (scalarComponents α) reconstruct
    (fun c => #[c]) (upwind fun area => velocity * area)

abbrev advectionRun :=
  periodicRun width 1 (Instances.advection velocity) (scalarComponents α) reconstruct
    (fun c => #[c]) (upwind fun area => velocity * area)

end CFDLean.Exec.FV.Periodic1D

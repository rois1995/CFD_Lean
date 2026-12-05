import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.FV1D

namespace CFDLean.Exec.FV.Instances

def burgers {α : Type} [Scalar α] : Model α α α :=
  let legacy : FV1D.Model α α := FV1D.burgers
  { zero := 0
    add := legacy.add
    sub := legacy.sub
    scale := legacy.scale
    flux := fun area u => area * legacy.flux u
    speed := fun area l r => Scalar.abs area * legacy.speed l r
    admissible := fun _ => True
    testAdmissible := fun _ => true }

end CFDLean.Exec.FV.Instances

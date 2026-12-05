import CFDLean.Exec.FV.Kernel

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

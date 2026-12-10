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

def burgersDiagonal {α : Type} [Scalar α] : Model α (α × α) α :=
  let scalar : Model α α α := burgers
  { zero := scalar.zero
    add := scalar.add
    sub := scalar.sub
    scale := scalar.scale
    flux := fun area => scalar.flux (area.1 + area.2)
    speed := fun area => scalar.speed (area.1 + area.2)
    admissible := scalar.admissible
    testAdmissible := scalar.testAdmissible }

def burgersDiagonalTransfer {α : Type} [Scalar α] : NumericalTransfer (α × α) α :=
  Internal.rusanovScalar2DProfile .periodicBurgers2D burgersDiagonal Scalar.burgersFlux
    (fun area value => (area.1 + area.2) * value)

theorem burgersDiagonalTransfer_apply {α : Type} [Scalar α] (area : α × α) (left right : α) :
    burgersDiagonalTransfer area left right =
      (area.1 + area.2) * ((Scalar.burgersFlux left + Scalar.burgersFlux right) / Scalar.two) -
        (burgersDiagonal.speed area left right / Scalar.two) * (right - left) := rfl

end CFDLean.Exec.FV.Instances

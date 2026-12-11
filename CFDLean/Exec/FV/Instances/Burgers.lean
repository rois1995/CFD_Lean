import CFDLean.Exec.FV.Kernel

namespace CFDLean.Exec.FV.Instances

def burgers {α : Type} [Scalar α] : Model α α α where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux area u := area * Scalar.burgersFlux u
  speed area l r := Scalar.abs area * Scalar.max (Scalar.abs l) (Scalar.abs r)
  admissible := fun _ => True
  testAdmissible := fun _ => true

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

theorem burgersDiagonal_eq_model {α : Type} [Scalar α] :
    (burgersDiagonal : Model α (α × α) α) =
      { zero := 0
        add := (· + ·)
        sub := (· - ·)
        scale := (· * ·)
        flux := fun area u => (area.1 + area.2) * Scalar.burgersFlux u
        speed := fun area l r => Scalar.abs (area.1 + area.2) * Scalar.max (Scalar.abs l) (Scalar.abs r)
        admissible := fun _ => True
        testAdmissible := fun _ => true } := rfl

def burgersDiagonalTransfer {α : Type} [Scalar α] : NumericalTransfer (α × α) α :=
  rusanovFromCenter burgersDiagonal
    (fun area left right =>
      (area.1 + area.2) * ((Scalar.burgersFlux left + Scalar.burgersFlux right) / Scalar.two))
    (· / Scalar.two)

theorem burgersDiagonalTransfer_apply {α : Type} [Scalar α] (area : α × α) (left right : α) :
    burgersDiagonalTransfer area left right =
      (area.1 + area.2) * ((Scalar.burgersFlux left + Scalar.burgersFlux right) / Scalar.two) -
        (Scalar.abs (area.1 + area.2) * Scalar.max (Scalar.abs left) (Scalar.abs right) / Scalar.two) *
          (right - left) := rfl

end CFDLean.Exec.FV.Instances

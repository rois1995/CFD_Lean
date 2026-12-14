import CFDLean.Exec.FV.Periodic1D

namespace CFDLean.Exec.FV1D

/-- State arithmetic and the two model functions consumed by one Rusanov step. -/
structure Model (α S : Type) where
  add : S → S → S
  sub : S → S → S
  scale : α → S → S
  flux : S → S
  speed : S → S → α

variable {α S : Type}

/-- Lift a unit-face model to the shared transfer and supply the domain data for the caller. -/
@[inline] def Model.toShared {Area : Type} (model : Model α S) (zero : S) (valid : S → Bool) :
    FV.Model α Area S where
  zero := zero
  add := model.add
  sub := model.sub
  scale := model.scale
  flux := fun _ => model.flux
  speed := fun _ => model.speed
  admissible := fun u => valid u = true
  testAdmissible := valid

/-- The transfer depends only on the arithmetic, flux and wave speed of the lifted model. -/
theorem Model.rusanov_toShared_eq_components {Area : Type} [Mul α]
    (model : Model α S) (zero : S) (valid : S → Bool) (area : Area) (half : α) (L R : S) :
    FV.rusanov (model.toShared zero valid) half area L R =
      model.sub (model.scale half (model.add (model.flux L) (model.flux R)))
        (model.scale (model.speed L R * half) (model.sub R L)) := rfl

def burgers [Scalar α] : Model α α where
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux := Scalar.burgersFlux
  speed := fun l r => Scalar.max (Scalar.abs l) (Scalar.abs r)

/-- Density, momentum density and total energy density, in the order used by M1's FV1D adapter. -/
abbrev EulerState (α : Type) := Fin 3 → α

def triple (r m e : α) : EulerState α := Fin.cases r (Fin.cases m (fun _ => e))

def pressure [Sub α] [Mul α] [Div α] (one two γ : α) (u : EulerState α) : α :=
  (γ-one)*(u 2 - u 1*u 1/(two*u 0))

def euler [Add α] [Sub α] [Mul α] [Div α] (one two γ : α) (abs sqrt : α → α)
    (max : α → α → α) : Model α (EulerState α) where
  add x y k := x k + y k
  sub x y k := x k - y k
  scale a x k := a*x k
  flux x :=
    let p := pressure one two γ x
    let v := x 1/x 0
    triple (x 1) (x 1*v+p) ((x 2+p)*v)
  speed x y :=
    let endpoint := fun u : EulerState α => abs (u 1/u 0) + sqrt (γ*pressure one two γ u/u 0)
    max (endpoint x) (endpoint y)

end CFDLean.Exec.FV1D

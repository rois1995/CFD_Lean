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

/-- Use the shared transfer with one unit face and the same scalar operations. -/
def face [Mul α] (M : Model α S) (half : α) (L R : S) : S :=
  let model : FV.Model α Unit S := {
    zero := L
    add := M.add
    sub := M.sub
    scale := M.scale
    flux := fun _ => M.flux
    speed := fun _ => M.speed
    admissible := fun _ => True
    testAdmissible := fun _ => true }
  -- Rusanov uses the flux, speed and state operations of this model.
  FV.rusanov model half () L R

theorem face_eq_components [Mul α] (M : Model α S) (half : α) (L R : S) :
    face M half L R =
      M.sub (M.scale half (M.add (M.flux L) (M.flux R)))
        (M.scale (M.speed L R * half) (M.sub R L)) := rfl

/-- Use one indexed face per cell with the historical one-dimensional model arithmetic. -/
def firstOrderArray [Mul α] [Div α] (M : Model α S) (half dt : α) (old : Array S)
    (width : Fin old.size → α) : Array S :=
  FV.Periodic1D.advanceArray M.sub M.scale dt width
    (fun i => face M half old[i] old[nextIdx i]) (fun i => old[i])

theorem firstOrderArray_eq_components [Mul α] [Div α] (M : Model α S)
    (half dt : α) (old : Array S) (width : Fin old.size → α) :
    firstOrderArray M half dt old width = Array.ofFn (fun i : Fin old.size =>
      let left := old[(i.val + old.size - 1) % old.size]'(pred_mod_lt i)
      let right := old[(i.val + 1) % old.size]'(succ_mod_lt i)
      M.sub old[i] (M.scale (dt / width i) (M.sub (face M half old[i] right) (face M half left old[i])))) := by
  unfold firstOrderArray
  rw [FV.Periodic1D.advanceArray_eq]
  apply congrArg (Array.ofFn (n := old.size))
  funext i
  rw [FV.Periodic1D.gather_apply]
  have previousRight : old[nextIdx (prevIdx i)] = old[i] :=
    congrArg (fun j : Fin old.size => old[j]) (FV.Periodic1D.next_previous i)
  change M.sub old[i] (M.scale (dt / width i)
    (M.sub (face M half old[i] old[nextIdx i])
      (face M half old[prevIdx i] old[nextIdx (prevIdx i)]))) = _
  rw [previousRight] <;> rfl

def stepArray [Mul α] [Div α] (M : Model α S) (half dx dt : α) (old : Array S) : Array S :=
  firstOrderArray M half dt old (fun _ => dx)

theorem firstOrderArray_eq_shared [Mul α] [Div α] (M : Model α S) (half dt : α)
    (old : Array S) (width : Fin old.size → α) :
    firstOrderArray M half dt old width =
      FV.Periodic1D.advanceFirstOrderArray M.sub M.scale
        (fun L R => FV.rusanov (M.toShared L (fun _ => true)) half () L R) dt old width := rfl

theorem stepArray_eq_components [Mul α] [Div α] (M : Model α S)
    (half dx dt : α) (old : Array S) :
    stepArray M half dx dt old = Array.ofFn (fun i : Fin old.size =>
      let left := old[(i.val + old.size - 1) % old.size]'(pred_mod_lt i)
      let right := old[(i.val + 1) % old.size]'(succ_mod_lt i)
      M.sub old[i] (M.scale (dt / dx) (M.sub (face M half old[i] right) (face M half left old[i])))) :=
  firstOrderArray_eq_components M half dt old (fun _ => dx)

@[simp] theorem size_stepArray [Mul α] [Div α] (M : Model α S) (half dx dt : α) (old : Array S) :
    (stepArray M half dx dt old).size = old.size := Array.size_ofFn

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

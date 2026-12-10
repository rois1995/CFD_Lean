import CFDLean.Exec.FixedMesh
import CFDLean.Exec.FV.Kernel

namespace CFDLean.Exec.Mesh2D.Euler

abbrev State (α : Type) := Fin 4 → α

def state {α : Type} (ρ mx my e : α) : State α :=
  Fin.cases ρ (Fin.cases mx (Fin.cases my (fun _ => e)))

variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]

def pressure (γ : α) (u : State α) :=
  (γ-1) * (u 3 - (u 1 * u 1 + u 2 * u 2) / (2 * u 0))

def normalMomentum (u : State α) (a : Area α) := u 1 * a.1 + u 2 * a.2

def physical (γ : α) (a : Area α) (u : State α) : State α :=
  let m := normalMomentum u a
  let v := m / u 0
  let p := pressure γ u
  state m (u 1 * v + p * a.1) (u 2 * v + p * a.2) ((u 3 + p) * v)

def waveSpeed (γ : α) (abs sqrt : α → α) (max : α → α → α) (a : Area α) : State α → State α → α :=
  let length := sqrt (a.1*a.1 + a.2*a.2)
  let speed := fun u => abs (normalMomentum u a / u 0) + sqrt (γ * pressure γ u / u 0) * length
  fun l r => max (speed l) (speed r)

def model (zero : State α) (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (admissible : State α → Prop) (test : State α → Bool) : FV.Model α (Area α) (State α) where
  zero := zero
  add := fun l r k => l k + r k
  sub := fun l r k => l k - r k
  scale := fun a u k => a * u k
  flux := physical γ
  speed := waveSpeed γ abs sqrt max
  admissible := admissible
  testAdmissible := test

def flux (γ : α) (abs sqrt : α → α) (max : α → α → α) (a : Area α) : State α → State α → State α :=
  FV.rusanov (model (fun _ => 1 - 1) γ abs sqrt max (fun _ => True) (fun _ => true)) (1 / 2) a

end CFDLean.Exec.Mesh2D.Euler

import CFDLean.Exec.FV.Instances.Advection

namespace CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion

section Execution
variable {α : Type} [Scalar α] [LE α] [DecidableLE α] [OfNat α 1] {n : Nat}

def diffusion (width κ left right : α) : α := -(κ * ((right - left) / width))

def combined (width a κ : α) : NumericalTransfer α α :=
  fun area left right => upwind (fun f => a * f) area left right + diffusion width κ left right

def residual (width a κ : α) (source : α → Fin n → α) (time : α) (u : Fin n → α) :
    Fin n → α :=
  let w : Fin n → α := fun _ => width
  let model := Instances.advection a
  let trace := lift (m := mesh w 1) model (scalarComponents α) firstOrder
    (fun c => #[c]) (cellIndex w 1) (incidenceIndex w 1)
  let face := fvResidual (m := mesh w 1) model (cellIndex w 1) trace (combined width a κ)
    (fun _ _ tag _ => nomatch tag) time u
  fun i => face i - width * source time i

/-- The periodic source is incorporated in the residual before the canonical FE update. -/
def step (width a κ : α) (source : α → Fin n → α) (time dt : α) (u : Fin n → α) :
    Fin n → α :=
  let model := Instances.advection a
  let op := fvOperator (m := mesh (fun _ : Fin n => width) 1) model 1 (residual width a κ source)
  advanceFV model op time dt u


end Execution

end CFDLean.Exec.FV.Periodic1D.AdvectionDiffusion

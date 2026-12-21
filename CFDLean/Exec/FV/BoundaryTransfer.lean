import CFDLean.Exec.FV.Kernel

namespace CFDLean.Exec.FV

/-- A boundary realization either supplies a state to a numerical flux
or prescribes the oriented transfer itself. -/
inductive BoundaryTransfer (S : Type) where
  | exterior (state : S)
  | prescribed (transfer : S)

/-- Apply a prescribed transfer once. The selected flux consumes only state pairs. -/
def BoundaryTransfer.evaluate {A S : Type} (boundary : BoundaryTransfer S) (flux : NumericalTransfer A S)
    (area : A) (owner : S) : S :=
  match boundary with
  | .exterior state => flux area owner state
  | .prescribed transfer => transfer

end CFDLean.Exec.FV

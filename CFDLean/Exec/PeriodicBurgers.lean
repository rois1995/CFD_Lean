import CFDLean.Exec.PeriodicMUSCL
import CFDLean.Exec.FV.Tableau
import CFDLean.Exec.FV.Instances.Burgers

/-! Indexed Rusanov stepping for Burgers with physical flux in the direction (1, 1). -/
namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open PeriodicMUSCL

variable {α : Type} [Scalar α]

/-- Integrated local speed for the same ordered traces used by the transfer. -/
def dissipation (area : Area α) (left right : α) : α :=
  FV.Instances.burgersDiagonal.speed area left right

def flux (area : Area α) (left right : α) : α :=
  FV.Instances.burgersDiagonalTransfer area left right

variable {N : ℕ}

def transfersFrom (mesh : Grid α N) (pairs : Values (α × α) (2 * (N * N))) :
    Values α (2 * (N * N)) :=
  Vector.ofFn fun f => flux mesh.interior[f].area pairs[f].1 pairs[f].2

/-- Evaluate the accepted raw gradient with a supplied factor at each incident cell. -/
def tracesWith (mesh : Grid α N) (seam : Periodic.SeamData α N) (φ u : Values α (N * N)) :
    Values (α × α) (2 * (N * N)) :=
  let raw := rawGradients seam u
  let limited := Vector.ofFn fun i : Fin (N * N) => scalePair φ[i] raw[i]
  Vector.ofFn fun j =>
    let f := mesh.interior[j]
    let offset := seam.offsets[j]
    (u[f.owner] + dotPair limited[f.owner] offset.1,
     u[f.neighbor] + dotPair limited[f.neighbor] offset.2)

def transfersWith (mesh : Grid α N) (seam : Periodic.SeamData α N) (φ u : Values α (N * N)) :
    Values α (2 * (N * N)) :=
  transfersFrom mesh (tracesWith mesh seam φ u)

variable [LT α] [DecidableLT α]

def transfers (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values α (2 * (N * N)) :=
  transfersFrom mesh (traces mode one mesh seam u)

end CFDLean.Exec.Mesh2D.PeriodicBurgers

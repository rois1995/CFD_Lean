import CFDLean.Exec.PeriodicMUSCL

/-! Indexed Rusanov stepping for Burgers with physical flux in the direction (1, 1). -/
namespace CFDLean.Exec.Mesh2D.PeriodicBurgers

open PeriodicMUSCL

variable {α : Type} [Scalar α]

/-- Integrated local speed for the same ordered traces used by the transfer. -/
def dissipation (area : Area α) (left right : α) : α :=
  Scalar.abs (area.1 + area.2) * Scalar.max (Scalar.abs left) (Scalar.abs right)

def flux (area : Area α) (left right : α) : α :=
  let central := (Scalar.burgersFlux left + Scalar.burgersFlux right) / Scalar.two
  (area.1 + area.2) * central - (dissipation area left right / Scalar.two) * (right - left)

variable {N : ℕ} [LT α] [DecidableLT α]

def transfers (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values α (2 * (N * N)) :=
  let pairs := traces mode one mesh seam u
  Vector.ofFn fun f => flux mesh.interior[f].area pairs[f].1 pairs[f].2

def residual (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values α (N * N) :=
  scatter mesh (transfers mode one mesh seam u) (Vector.ofFn Fin.elim0)

def forwardEuler (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  advance mesh (· * ·) dt u (residual mode one mesh seam u)

def ssprk2 (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  ssprk2With (forwardEuler mode one mesh seam dt) u

def ssprk3 (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  ssprk3With (forwardEuler mode one mesh seam dt) u

end CFDLean.Exec.Mesh2D.PeriodicBurgers

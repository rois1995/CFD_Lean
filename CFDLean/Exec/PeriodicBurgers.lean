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

variable {N : ℕ}

private def transfersFrom (mesh : Grid α N) (pairs : Values (α × α) (2 * (N * N))) :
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

private def scatterInterior (mesh : Grid α N) (fs : Values α (2 * (N * N))) : Values α (N * N) :=
  scatter mesh fs (Vector.ofFn Fin.elim0)

def forwardEulerWith (mesh : Grid α N) (seam : Periodic.SeamData α N) (φ : Values α (N * N))
    (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  advance mesh (· * ·) dt u (scatterInterior mesh (transfersWith mesh seam φ u))

def ssprk2With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  blend Scalar.half u Scalar.half (euler (euler u))

def ssprk3With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  let w := blend Scalar.threeQuarters u Scalar.quarter (euler (euler u))
  blend Scalar.third u Scalar.twoThirds (euler w)

variable [LT α] [DecidableLT α]

theorem advection_ssprk2_eq (mode : Mode) (one : α) (mesh : Grid α N)
    (seam : Periodic.SeamData α N) [LE α] [DecidableLE α] (a : Area α) (dt : α) (u : Values α (N * N)) :
    PeriodicMUSCL.ssprk2 mode one mesh seam a dt u =
      ssprk2With (PeriodicMUSCL.forwardEuler mode one mesh seam a dt) u := rfl

theorem advection_ssprk3_eq (mode : Mode) (one : α) (mesh : Grid α N)
    (seam : Periodic.SeamData α N) [LE α] [DecidableLE α] (a : Area α) (dt : α) (u : Values α (N * N)) :
    PeriodicMUSCL.ssprk3 mode one mesh seam a dt u =
      ssprk3With (PeriodicMUSCL.forwardEuler mode one mesh seam a dt) u := rfl

def transfers (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values α (2 * (N * N)) :=
  transfersFrom mesh (traces mode one mesh seam u)

def residual (mode : Mode) (one : α) (mesh : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values α (N * N) :=
  scatterInterior mesh (transfers mode one mesh seam u)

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

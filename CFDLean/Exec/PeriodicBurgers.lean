import CFDLean.Exec.PeriodicMUSCL
import CFDLean.Exec.FV.Tableau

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

def scatterInterior (mesh : Grid α N) (fs : Values α (2 * (N * N))) : Values α (N * N) :=
  scatter mesh fs (Vector.ofFn Fin.elim0)

def forwardEulerWith (mesh : Grid α N) (seam : Periodic.SeamData α N) (φ : Values α (N * N))
    (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  advance mesh (· * ·) dt u (scatterInterior mesh (transfersWith mesh seam φ u))

def ssprk2With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  FV.runTableau (M := Id) (FV.ssprk2Tableau (0 : α)) (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => euler) (fun _ => blend) () () u

def ssprk3With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  FV.runTableau (M := Id) (FV.ssprk3Tableau (0 : α)) (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => euler) (fun _ => blend) () () u

variable [LT α] [DecidableLT α]

theorem advection_ssprk2_eq (mode : Mode) (one : α) (mesh : Grid α N)
    (seam : Periodic.SeamData α N) [LE α] [DecidableLE α] (a : Area α) (dt : α) (u : Values α (N * N)) :
    PeriodicMUSCL.ssprk2 mode one mesh seam a dt u =
      ssprk2With (PeriodicMUSCL.forwardEuler mode one mesh seam a dt) u := rfl

theorem advection_ssprk3_eq (mode : Mode) (one : α) (mesh : Grid α N)
    (seam : Periodic.SeamData α N) [LE α] [DecidableLE α] (a : Area α) (dt : α) (u : Values α (N * N)) :
    PeriodicMUSCL.ssprk3 mode one mesh seam a dt u =
      ssprk3With (PeriodicMUSCL.forwardEuler mode one mesh seam a dt) u := rfl

def stageDissipations (mode : Mode) (one : α) (mesh : Grid α N)
    (seam : Periodic.SeamData α N) (u : Values α (N * N)) :
    Values (α × α × α) (2 * (N * N)) :=
  let pairs := traces mode one mesh seam u
  Vector.ofFn fun f =>
    let (left, right) := pairs[f]
    (left, right, dissipation mesh.interior[f].area left right)

def localRates (mesh : Grid α N) (coefficients : Values α (2 * (N * N))) :
    Values α (N * N) :=
  let sums := Fin.foldl (2 * (N * N)) (fun (acc : Values α (N * N)) f =>
      let face := mesh.interior[f]
      let a := coefficients[f]
      let owner := acc[face.owner] + a
      let neighbor := acc[face.neighbor] + a
      (acc.set face.owner owner).set face.neighbor neighbor)
    (Vector.replicate (N * N) 0)
  Vector.ofFn fun i => sums[i] / (Scalar.two * mesh.volume[i])

def speed (q : α) (rates : Values α (N * N)) : α × Nat :=
  let (maximum, cell) := Fin.foldl (N * N) (fun (best, cell) i =>
    if best < rates[i] then (rates[i], i.val) else (best, cell)) (0, 0)
  (q * maximum, cell)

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

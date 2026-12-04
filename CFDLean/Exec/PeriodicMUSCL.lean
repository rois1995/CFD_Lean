import CFDLean.Exec.PeriodicMeshSeam

/-! Indexed scalar reconstruction and Shu–Osher composition on a generated periodic mesh. -/
namespace CFDLean.Exec.Mesh2D.PeriodicMUSCL

open CFDLean.PeriodicMesh2D

inductive Mode where
  | first
  | musclNone
  | musclBJ

variable {α : Type} {N : ℕ}

abbrev Grid (α : Type) (N : ℕ) := Mesh α (N * N) (2 * (N * N)) 0

def incidences (seam : Periodic.SeamData α N) (i : Fin (N * N)) :
    Fin 4 → Fin (N * N) × Area α :=
  let k := (cellIndex N).symm i
  let w := (neighbor 0).symm k
  let s := (neighbor 1).symm k
  ![(seam.samples[i].1, seam.offsets[faceIndex N (0, k)].1),
    (cellIndex N w, seam.offsets[faceIndex N (0, w)].2),
    (seam.samples[i].2, seam.offsets[faceIndex N (1, k)].1),
    (cellIndex N s, seam.offsets[faceIndex N (1, s)].2)]

variable [Scalar α]

def dotPair (v o : Area α) : α := v.1 * o.1 + v.2 * o.2

def scalePair (a : α) (v : Area α) : Area α := (a * v.1, a * v.2)

def solve (d e : Area α) (r t : α) : Area α :=
  let det := d.1 * e.2 - d.2 * e.1
  ((e.2 * r - d.2 * t) / det, (d.1 * t - e.1 * r) / det)

def rawGradients (seam : Periodic.SeamData α N) (u : Values α (N * N)) :
    Values (Area α) (N * N) :=
  Vector.ofFn fun i =>
    let labels := seam.samples[i]
    let rows := seam.displacements[i]
    solve rows.1 rows.2 (u[labels.1] - u[i]) (u[labels.2] - u[i])

def minScalar (a b : α) : α := -Scalar.max (-a) (-b)

def minFour (v : Fin 4 → α) : α := minScalar (minScalar (v 0) (v 1)) (minScalar (v 2) (v 3))

def maxFour (v : Fin 4 → α) : α :=
  Scalar.max (Scalar.max (v 0) (v 1)) (Scalar.max (v 2) (v 3))

variable [LT α] [DecidableLT α]

def candidate (one lo u hi δ : α) : α :=
  if 0 < δ then minScalar one ((hi - u) / δ)
  else if δ < 0 then minScalar one ((lo - u) / δ)
  else one

def factors (one : α) (seam : Periodic.SeamData α N) (u : Values α (N * N))
    (grad : Values (Area α) (N * N)) : Values α (N * N) :=
  Vector.ofFn fun i =>
    let inc := incidences seam i
    let vals := fun j => u[(inc j).1]
    let lo := minScalar u[i] (minFour vals)
    let hi := Scalar.max u[i] (maxFour vals)
    minFour fun j => candidate one lo u[i] hi (dotPair grad[i] (inc j).2)

def traces (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (u : Values α (N * N)) : Values (α × α) (2 * (N * N)) :=
  match mode with
  | .first => Vector.ofFn fun j =>
      let f := m.interior[j]
      (u[f.owner], u[f.neighbor])
  | .musclNone | .musclBJ =>
    let grad := rawGradients seam u
    let limited := match mode with
      | .musclBJ =>
        let phi := factors one seam u grad
        Vector.ofFn fun i => scalePair phi[i] grad[i]
      | _ => Vector.ofFn fun i => scalePair one grad[i]
    Vector.ofFn fun j =>
      let f := m.interior[j]
      let offset := seam.offsets[j]
      (u[f.owner] + dotPair limited[f.owner] offset.1,
       u[f.neighbor] + dotPair limited[f.neighbor] offset.2)

variable [LE α] [DecidableLE α]

private def noBoundary : Values α 0 := Vector.ofFn Fin.elim0

def transfers (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (a : Area α) (u : Values α (N * N)) : Values α (2 * (N * N)) :=
  match mode with
  | .first => (Mesh2D.transfers m (upwind a) u noBoundary).1
  | .musclNone | .musclBJ =>
    let t := traces mode one m seam u
    Vector.ofFn fun j => upwind a m.interior[j].area t[j].1 t[j].2

def residual (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (a : Area α) (u : Values α (N * N)) : Values α (N * N) :=
  scatter m (transfers mode one m seam a u) noBoundary

def forwardEuler (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (a : Area α) (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  match mode with
  | .first => Mesh2D.step m (· * ·) (upwind a) dt u noBoundary
  | .musclNone | .musclBJ => advance m (· * ·) dt u (residual mode one m seam a u)

def blend {n : ℕ} (a : α) (u : Values α n) (b : α) (v : Values α n) : Values α n :=
  Vector.ofFn fun i => a * u[i] + b * v[i]

def ssprk2With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  blend Scalar.half u Scalar.half (euler (euler u))

def ssprk3With {n : ℕ} (euler : Values α n → Values α n) (u : Values α n) : Values α n :=
  let w := blend Scalar.threeQuarters u Scalar.quarter (euler (euler u))
  blend Scalar.third u Scalar.twoThirds (euler w)

def ssprk2 (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (a : Area α) (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  ssprk2With (forwardEuler mode one m seam a dt) u

def ssprk3 (mode : Mode) (one : α) (m : Grid α N) (seam : Periodic.SeamData α N)
    (a : Area α) (dt : α) (u : Values α (N * N)) : Values α (N * N) :=
  ssprk3With (forwardEuler mode one m seam a dt) u

end CFDLean.Exec.Mesh2D.PeriodicMUSCL

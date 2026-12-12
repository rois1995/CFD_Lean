import CFDLean.Exec.PeriodicMeshSeam

/-! Indexed scalar reconstruction on a generated periodic mesh. -/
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

def minScalar (a b : α) : α := -Scalar.max (-a) (-b)

def minFour (v : Fin 4 → α) : α := minScalar (minScalar (v 0) (v 1)) (minScalar (v 2) (v 3))

def maxFour (v : Fin 4 → α) : α :=
  Scalar.max (Scalar.max (v 0) (v 1)) (Scalar.max (v 2) (v 3))

variable [LT α] [DecidableLT α]

def candidate (one lo u hi δ : α) : α :=
  if 0 < δ then minScalar one ((hi - u) / δ)
  else if δ < 0 then minScalar one ((lo - u) / δ)
  else one

end CFDLean.Exec.Mesh2D.PeriodicMUSCL

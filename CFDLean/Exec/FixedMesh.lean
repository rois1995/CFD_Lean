import Std

/-! Sequential face-array assembly. Fields and exterior states are supplied separately. -/
namespace CFDLean.Exec.Mesh2D

abbrev Values := _root_.Vector
abbrev Area (α : Type) := α × α

structure Interior (α : Type) (n : Nat) where
  owner : Fin n
  neighbor : Fin n
  distinct : owner ≠ neighbor
  area : Area α

structure Mesh (α : Type) (n ni nb : Nat) where
  volume : Values α n
  interior : Values (Interior α n) ni
  boundary : Values (Fin n × Area α) nb

variable {α S : Type} {n ni nb : Nat}

/-- Check all raw indices and measures before constructing bounds-carrying face records. -/
def decode? (validVolume : α → Bool) (v : Array α)
    (fs : Array (Nat × Nat × Area α)) (bs : Array (Nat × Area α)) :
    Option (Mesh α v.size fs.size bs.size) :=
  if !v.all validVolume then none else
  if hi : ∀ j : Fin fs.size, fs[j].1 < v.size ∧ fs[j].2.1 < v.size ∧ fs[j].1 ≠ fs[j].2.1 then
    if hb : ∀ j : Fin bs.size, bs[j].1 < v.size then
      some { volume := v.toVector
             interior := Vector.ofFn fun j =>
               ⟨⟨_, (hi j).1⟩, ⟨_, (hi j).2.1⟩, fun eq => (hi j).2.2 (congrArg Fin.val eq), fs[j].2.2⟩
             boundary := Vector.ofFn fun j => (⟨_, hb j⟩, bs[j].2) }
    else none
  else none

def field? (a : Array S) (size : Nat) : Option (Values S size) :=
  if h : a.size = size then some ⟨a, h⟩ else none

variable (m : Mesh α n ni nb)

def transfers (flux : Area α → S → S → S) (u : Values S n) (ext : Values S nb) :
    Values S ni × Values S nb :=
  (Vector.ofFn fun j =>
    let f := m.interior[j]
    flux f.area u[f.owner] u[f.neighbor],
   Vector.ofFn fun j =>
    let b := m.boundary[j]
    flux b.2 u[b.1] ext[j])

def scatter [Zero S] [Add S] [Sub S] (fs : Values S ni) (bs : Values S nb) : Values S n :=
  let inside := Fin.foldl ni (fun (r : Values S n) j =>
    let f := m.interior[j]
    (r.set f.owner (r[f.owner] + fs[j])).set f.neighbor (r[f.neighbor] - fs[j]))
    (Vector.replicate n 0)
  Fin.foldl nb (fun r j =>
    let i := m.boundary[j].1
    r.set i (r[i] + bs[j])) inside

/-- Shared local update, also used when diagnostics need the stored transfers. -/
def advance [Sub S] [Div α] (scale : α → S → S) (dt : α) (u r : Values S n) : Values S n :=
  Vector.ofFn fun i => u[i] - scale (dt / m.volume[i]) r[i]

def step [Zero S] [Add S] [Sub S] [Div α] (scale : α → S → S)
    (flux : Area α → S → S → S) (dt : α) (u : Values S n) (ext : Values S nb) : Values S n :=
  let (fs, bs) := transfers m flux u ext
  advance m scale dt u (scatter m fs bs)

def upwind [Zero α] [LE α] [DecidableLE α] [Add α] [Mul α] (v a : Area α) (l r : α) : α :=
  let s := v.1 * a.1 + v.2 * a.2
  s * (if 0 ≤ s then l else r)

end CFDLean.Exec.Mesh2D

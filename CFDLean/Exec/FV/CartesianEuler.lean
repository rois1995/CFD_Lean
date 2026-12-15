import CFDLean.Exec.FV.CartesianWeno
import CFDLean.Exec.FV.Periodic2DCompatibility

/-! Ordinary Cartesian Euler transfers over the native packed conserved components. -/

namespace CFDLean.Exec.FV.CartesianEuler

open Mesh2D (Values Area)

abbrev State (α : Type) := Values α 4

def pack {α : Type} (u : Mesh2D.Euler.State α) : State α := #v[u 0, u 1, u 2, u 3]

theorem unpack_pack {α : Type} (u : Mesh2D.Euler.State α) : (pack u).get = u := by
  funext k
  fin_cases k <;> rfl

theorem pack_unpack {α : Type} (u : State α) : pack u.get = u := by
  apply Vector.ext
  intro k hk
  let i : Fin 4 := ⟨k, hk⟩
  exact congrFun (unpack_pack u.get) i

abbrev components (α : Type) : Components α (State α) := ⟨4, Vector.ofFn, Vector.get⟩

inductive Method where
  | firstOrder
  | vanLeer
  | weno
  deriving DecidableEq, Repr

variable {α : Type} {n ni nb : Nat} [Scalar α] [∀ k, OfNat α k]

def model (gamma : α) (abs sqrt : α → α) (max : α → α → α) (valid : State α → Bool) :
    Model α (Area α) (State α) :=
  let base := Fixed2D.eulerModel gamma abs sqrt max (fun u => valid (pack u) = true) (fun u => valid (pack u))
  { zero := pack base.zero
    add := fun l r => pack (base.add l.get r.get)
    sub := fun l r => pack (base.sub l.get r.get)
    scale := fun a u => pack (base.scale a u.get)
    flux := fun area u => pack (base.flux area u.get)
    speed := fun area l r => base.speed area l.get r.get
    admissible := fun u => valid u = true
    testAdmissible := valid }

variable (grid : Mesh2D.Mesh α n ni nb) (topology : Indexed2D.Topology α n ni nb)

/-- The legacy cell lift chooses the owner's complete reconstruction before the face consumer runs. -/
@[inline] def withTraces {X : Type} (m : Model α (Area α) (State α))
    (reconstruct : Option (ScalarReconstruction (Indexed2D.mesh grid topology)))
    (stencil : Fin n → Array (Fin n)) (u : Values (State α) n)
    (consume : Fixed2D.Trace grid topology (State α) → X) : X :=
  match reconstruct with
  | none => consume (fun i => u[Indexed2D.incidentCell grid i])
  | some r =>
    let stored := liftCells (m := Indexed2D.mesh grid topology) m (components α) r stencil u.get
    stored.use (Indexed2D.cellIndex grid topology) (Indexed2D.incidenceIndex grid topology) consume

variable {N : Nat} [ScalarSign α]

def faceTransfers (grid : Mesh2D.Mesh α (N * N) (2 * (N * N)) 0)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (method : Method) (m : Model α (Area α) (State α))
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values (State α) (N * N)) :
    Values (State α) (2 * (N * N)) :=
  let transfer := rusanov m (1 / 2)
  match method with
  | .firstOrder =>
    withTraces grid topology m none (Reconstruction2D.stencilCells seam) u fun traces =>
      (Fixed2D.faceArrays grid topology transfer traces (Vector.ofFn Fin.elim0)).1
  | .vanLeer =>
    withTraces grid topology m (some (Reconstruction2D.directional grid topology .vanLeer))
      (Reconstruction2D.stencilCells seam) u fun traces =>
      (Fixed2D.faceArrays grid topology transfer traces (Vector.ofFn Fin.elim0)).1
  | .weno =>
    CartesianWeno.integratedTransfers grid m transfer rule
      (CartesianWeno.faceSamples grid (components α) m.testAdmissible epsilon rule u)

/-- Apply the selected ordinary Euler flux to the same conservative scatter in all three paths. -/
def forward (grid : Mesh2D.Mesh α (N * N) (2 * (N * N)) 0)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (method : Method) (m : Model α (Area α) (State α))
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (dt : α) (u : Values (State α) (N * N)) :
    Values (State α) (N * N) :=
  let faces := faceTransfers grid topology seam method m epsilon rule u
  Fixed2D.advanceFromTransfers grid topology m 1 dt u faces (Vector.ofFn Fin.elim0)

theorem forward_weno_eq_shared (grid : Mesh2D.Mesh α (N * N) (2 * (N * N)) 0)
    (topology : Indexed2D.Topology α (N * N) (2 * (N * N)) 0)
    (seam : Mesh2D.Periodic.SeamData α N) (m : Model α (Area α) (State α)) (epsilon : α)
    (rule : CartesianWeno.Quadrature α) (dt : α) (u : Values (State α) (N * N)) :
    forward grid topology seam .weno m epsilon rule dt u =
      CartesianWeno.advanceFromSamples grid topology m (rusanov m (1 / 2)) rule dt u
        (CartesianWeno.faceSamples grid (components α) m.testAdmissible epsilon rule u) := rfl

end CFDLean.Exec.FV.CartesianEuler

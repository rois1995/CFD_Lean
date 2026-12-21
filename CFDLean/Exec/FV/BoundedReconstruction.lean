import CFDLean.Discrete.Periodic.WenoStencil

/-! Reconstruction stencil access for lines with physical ends. -/

namespace CFDLean.GradedWeno

def Stencil.map {A B : Type} (f : A → B) (s : Stencil A) : Stencil B :=
  ⟨f s.farLeft, f s.left, f s.center, f s.right, f s.farRight⟩

def Stencil.mapM {A B : Type} {M : Type → Type} [Monad M]
    (f : A → M B) (s : Stencil A) : M (Stencil B) := do
  return ⟨← f s.farLeft, ← f s.left, ← f s.center, ← f s.right, ← f s.farRight⟩

def Stencil.reverse {A : Type} (s : Stencil A) : Stencil A :=
  ⟨s.farRight, s.right, s.center, s.left, s.farLeft⟩

end CFDLean.GradedWeno

namespace CFDLean.Exec.FV.BoundedReconstruction

/-- A signed stencil index either addresses a true cell or requests
an explicit auxiliary average. This accessor never wraps a line. -/
def sample {S : Type} (inside : Array S) (auxiliary : Int → Option S) (index : Int) :
    Except Int S :=
  if 0 ≤ index && index.toNat < inside.size then
    match inside[index.toNat]? with
    | some value => .ok value
    | none => .error index
  else
    match auxiliary index with
    | some value => .ok value
    | none => .error index

theorem sample_interior {S : Type} (inside : Array S) (auxiliary : Int → Option S)
    (index : Int) (lower : 0 ≤ index) (upper : index.toNat < inside.size) :
    sample inside auxiliary index = .ok (inside[index.toNat]'upper) := by
  simp [sample, lower, upper]

theorem sample_missing {S : Type} (inside : Array S) (auxiliary : Int → Option S)
    (index : Int) (outside : ¬ (0 ≤ index ∧ index.toNat < inside.size))
    (absent : auxiliary index = none) :
    sample inside auxiliary index = .error index := by
  simp [sample, outside, absent]

/-- Collect the five oriented inputs before evaluating either endpoint.
Auxiliary values are stencil data independent of the exterior state at the face. -/
def wenoStencil {S : Type} (read : Int → Except Int S) (cell : Nat) :
    Except Int (GradedWeno.Stencil S) :=
  (GradedWeno.gather (· - 1) (· + 1) id (Int.ofNat cell)).mapM read

/-- Compute the two traces with the existing graded WENO weights and moments.
The caller supplies the bounded width-aware stencil and verifies its widths. -/
def wenoTraces {α : Type} [Add α] [Sub α] [Mul α] [Div α] [∀ k, OfNat α k]
    (epsilon : α) (stencil : GradedWeno.Stencil (α × α)) : α × α :=
  let widths := stencil.map Prod.fst
  let values := stencil.map Prod.snd
  (GradedWeno.edge epsilon widths.reverse values.reverse, GradedWeno.edge epsilon widths values)

end CFDLean.Exec.FV.BoundedReconstruction

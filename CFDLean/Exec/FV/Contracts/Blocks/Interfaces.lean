import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.FV.Tableau
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Prod

/-! Exact-real contracts for the blocks of the shared finite-volume kernel. -/

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

abbrev Contribution {α : Type} (m : Mesh α) := Fin m.orderedFaces.size × Bool

namespace Contribution

variable {α : Type} {m : Mesh α}

def face (k : Contribution m) : m.Face := m.orderedFaces[k.1]

def cell (k : Contribution m) : Option m.Cell :=
  if k.2 then (m.neighbor (face k)).getLeft?.map m.incidentCell
  else some (m.incidentCell (m.owner (face k)))

def orient {X : Type} [Neg X] (k : Contribution m) (value : X) : X :=
  if k.2 then -value else value

end Contribution

noncomputable def contrib {α : Type} (m : Mesh α) (c : m.Cell) : Finset (Contribution m) :=
  open Classical in Finset.univ.filter fun k => k.cell = some c

variable {A S : Type} [AddCommGroup S] [Module ℝ S]

/-- Compatibility of an executable model with the real state operations. -/
structure StateOps (model : Model ℝ A S) : Prop where
  zero : model.zero = 0
  add : model.add = (· + ·)
  sub : model.sub = (· - ·)
  scale : model.scale = (· • ·)

structure ModelContract (model : Model ℝ A S) [AddCommGroup A] (K : Set S) : Prop where
  ops : StateOps model
  convex : Convex ℝ K
  fluxAdd : ∀ a b u, model.flux (a + b) u = model.flux a u + model.flux b u

structure FluxContract (model : Model ℝ A S) (K : Set S) (flux : NumericalTransfer A S)
    (rate : A → S → S → ℝ) (central : ℝ) : Prop where
  rate_nonneg : ∀ a {L R}, L ∈ K → R ∈ K → 0 ≤ rate a L R
  owner : ∀ a {L R}, L ∈ K → R ∈ K →
    ∃ μ ∈ Set.Icc 0 (rate a L R), ∃ w ∈ K, flux a L R = central • model.flux a L + μ • (L - w)
  neighbor : ∀ a {L R}, L ∈ K → R ∈ K →
    ∃ μ ∈ Set.Icc 0 (rate a L R), ∃ w ∈ K, flux a L R = central • model.flux a R - μ • (R - w)

structure MeshContract (m : Mesh ℝ) [AddCommGroup m.Area] : Prop where
  positive : ∀ c, 0 < m.measure c
  closed : ∀ c, ∑ k ∈ contrib m c, k.orient (m.area k.face) = 0

structure BoundaryContract {T : Type} {m : Mesh ℝ} (exterior : ExteriorTrace T m S)
    (K : Set S) : Prop where
  inK : ∀ time face tag {u}, u ∈ K → exterior time face tag u ∈ K

structure TimeContract (tab : ShuOsherTableau ℝ) : Prop where
  convexBlends : ∀ label, match tab.instruction label with
    | .fe _ _ => True
    | .blend a _ b _ => 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1

end CFDLean.Exec.FV.Contracts.Blocks

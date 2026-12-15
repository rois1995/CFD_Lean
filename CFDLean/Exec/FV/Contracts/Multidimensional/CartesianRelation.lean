import CFDLean.Exec.E1.DyadicRelation
import CFDLean.Exec.FV.Fixed2DCompatibility
import CFDLean.Exec.PeriodicMesh2D

/-! Geometry and state relations for the shared indexed Cartesian advance. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)

abbrev RelatedValues {X Y : Type} {n : Nat} (rel : X → Y → Prop) (xs : Values X n) (ys : Values Y n) : Prop :=
  ∀ i : Fin n, rel xs[i] ys[i]

private theorem relatedSet {X Y : Type} {n : Nat} {rel : X → Y → Prop} {xs : Values X n} {ys : Values Y n}
    {x : X} {y : Y} (i : Fin n) (old : RelatedValues rel xs ys) (value : rel x y) :
    RelatedValues rel (xs.set i.val x) (ys.set i.val y) := by
  intro j
  by_cases h : j.val = i.val
  · simpa [Vector.getElem_set, h] using value
  · simpa [Vector.getElem_set, h, Ne.symm h] using old j

/-- A common face order and common cell indices suffice to relate both closed-mesh scatters. -/
structure GeometryRelation {α β : Type} {n nf : Nat} (scalar : α → β → Prop)
    (left : Mesh2D.Mesh α n nf 0) (right : Mesh2D.Mesh β n nf 0) : Prop where
  volume : RelatedValues scalar left.volume right.volume
  area : ∀ f : Fin nf, scalar left.interior[f].area.1 right.interior[f].area.1 ∧
    scalar left.interior[f].area.2 right.interior[f].area.2
  owner : ∀ f : Fin nf, left.interior[f].owner = right.interior[f].owner
  neighbor : ∀ f : Fin nf, left.interior[f].neighbor = right.interior[f].neighbor

/-- Relate two folds of the same indexed objects without changing the order of either fold. -/
theorem finFoldl_related {X Y : Type} {rel : X → Y → Prop} {n : Nat}
    (left : X → Fin n → X) (right : Y → Fin n → Y) (x : X) (y : Y)
    (initial : rel x y) (step : ∀ i a b, rel a b → rel (left a i) (right b i)) :
    rel (Fin.foldl n left x) (Fin.foldl n right y) := by
  induction n generalizing x y with
  | zero => exact initial
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih _ _ _ _ (step 0 x y initial) (fun i a b h => step i.succ a b h)

variable {α β X Y : Type} {n nf : Nat} {scalar : α → β → Prop} {rel : X → Y → Prop}
variable {left : Mesh2D.Mesh α n nf 0} {right : Mesh2D.Mesh β n nf 0}

private theorem scatter_related [Zero X] [Zero Y] [Add X] [Add Y] [Sub X] [Sub Y]
    (geometry : GeometryRelation scalar left right) {fs : Values X nf} {gs : Values Y nf}
    (faces : RelatedValues rel fs gs) (zero : rel 0 0)
    (add : ∀ {a b c d}, rel a b → rel c d → rel (a + c) (b + d))
    (sub : ∀ {a b c d}, rel a b → rel c d → rel (a - c) (b - d)) :
    RelatedValues rel (Mesh2D.scatter left fs (Vector.ofFn Fin.elim0))
      (Mesh2D.scatter right gs (Vector.ofFn Fin.elim0)) := by
  unfold Mesh2D.scatter
  change RelatedValues rel (Fin.foldl nf _ _) (Fin.foldl nf _ _)
  apply finFoldl_related
  · intro j
    simpa only [Fin.getElem_fin, Vector.getElem_replicate] using zero
  · intro f xs ys prior
    let putLeft (owner neighbor : Fin n) :=
      (xs.set owner.val (xs[owner] + fs[f])).set neighbor.val (xs[neighbor] - fs[f])
    let putRight (owner neighbor : Fin n) :=
      (ys.set owner.val (ys[owner] + gs[f])).set neighbor.val (ys[neighbor] - gs[f])
    change RelatedValues rel (putLeft left.interior[f].owner left.interior[f].neighbor)
      (putRight right.interior[f].owner right.interior[f].neighbor)
    rw [← geometry.owner f, ← geometry.neighbor f]
    exact relatedSet _ (relatedSet _ prior (add (prior _) (faces f))) (sub (prior _) (faces f))

/-- Trace enclosures and the shared scatter give enclosures for the finite-volume update. -/
theorem advance_related [Scalar α] [Scalar β] [Zero X] [Zero Y] [Add X] [Add Y] [Sub X] [Sub Y]
    (lt : Indexed2D.Topology α n nf 0) (rt : Indexed2D.Topology β n nf 0)
    (lm : Model α (Area α) X) (rm : Model β (Area β) Y)
    (lz : lm.zero = 0) (rz : rm.zero = 0) (la : lm.add = (· + ·)) (ra : rm.add = (· + ·))
    (ls : lm.sub = (· - ·)) (rs : rm.sub = (· - ·))
    (geometry : GeometryRelation scalar left right) (one : α) (referenceOne : β)
    {dt : α} {step : β} (time : scalar dt step)
    {u : Values X n} {v : Values Y n} (state : RelatedValues rel u v)
    {fs : Values X nf} {gs : Values Y nf} (faces : RelatedValues rel fs gs)
    (zero : rel 0 0) (add : ∀ {a b c d}, rel a b → rel c d → rel (a + c) (b + d))
    (sub : ∀ {a b c d}, rel a b → rel c d → rel (a - c) (b - d))
    (div : ∀ {a b c d}, scalar a b → scalar c d → scalar (a / c) (b / d))
    (scale : ∀ {a b x y}, scalar a b → rel x y → rel (lm.scale a x) (rm.scale b y)) :
    RelatedValues rel (Fixed2D.advanceFromTransfers left lt lm one dt u fs (Vector.ofFn Fin.elim0))
      (Fixed2D.advanceFromTransfers right rt rm referenceOne step v gs (Vector.ofFn Fin.elim0)) := by
  rw [Fixed2D.advance_eqGeneric left lt lm lz la ls, Fixed2D.advance_eqGeneric right rt rm rz ra rs]
  intro i
  simp only [Mesh2D.advance, Fin.getElem_fin, Vector.getElem_ofFn]
  exact sub (state i) (scale (div time (geometry.volume i)) (scatter_related geometry faces zero add sub i))

/-- Geometry is generated by the same zero-shear Cartesian mesh constructor. -/
theorem generatedGeometry_related {p : Nat} {N : Nat} (h : 2 ≤ N)
    (embed : Nat → Eval p) (related : ∀ k, (embed k).Fits (k : ℝ))
    (zero : (0 : Eval p).Fits (0 : ℝ)) :
    GeometryRelation Eval.Fits (Mesh2D.Periodic.generate h embed 0).mesh
      (Mesh2D.Periodic.generate h (fun k => (k : ℝ)) 0).mesh := by
  have spacing := Eval.fitsDiv (related 1) (related N)
  constructor
  · intro i
    simp only [Mesh2D.Periodic.generate, Fin.getElem_fin, Vector.getElem_replicate]
    exact Eval.fitsMul spacing spacing
  · intro f
    simp only [Mesh2D.Periodic.generate, Fin.getElem_fin, Vector.getElem_ofFn]
    split
    · exact ⟨spacing, Eval.fitsNeg (Eval.fitsMul zero spacing)⟩
    · exact ⟨zero, spacing⟩
  · intro f
    simp only [Mesh2D.Periodic.generate, Fin.getElem_fin, Vector.getElem_ofFn]
  · intro f
    simp only [Mesh2D.Periodic.generate, Fin.getElem_fin, Vector.getElem_ofFn]

end CFDLean.Exec.FV.Contracts.Multidimensional

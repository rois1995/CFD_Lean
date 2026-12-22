import CFDLean.Exec.FV.Contracts.Multidimensional.CartesianRelation

/-! Enclosures for ordered additions and subtractions in the actual mesh scatter. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean E1.Interval
open Mesh2D (Values)
open Multidimensional (finFoldl_related)

def rationalString (x : ℚ) : String := s!"{x.num}/{x.den}"

def blendIntervalJson (precision : Option Nat) (box : Option E1.Interval.Dyadic)
    (identity : Option String := none) : Json :=
  match box with
  | none => .null
  | some box =>
    Json.mkObj [("lower", toJson (rationalString box.lo)), ("upper", toJson (rationalString box.hi)),
      ("precision_bits", toJson (if identity.isSome then none else precision)),
      ("identity_id", toJson identity),
      ("witness", toJson (if identity.isSome then "exact-identity" else "outward-interval"))]

theorem budgetZeroFits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
  simpa only [Rat.cast_zero] using Eval.fitsConstant p 0

private theorem updateRelated {S T : Type} {n : Nat} {xs : Values S n} {ys : Values T n}
    (rel : S → T → Prop) {x : S} {y : T} (i : Fin n)
    (prior : ∀ j : Fin n, rel xs[j] ys[j])
    (value : rel x y) : ∀ j : Fin n, rel (xs.set i x)[j] (ys.set i y)[j] := by
  intro j
  by_cases same : j.val = i.val
  · simpa [Vector.getElem_set, same] using value
  · simpa [Vector.getElem_set, same, Ne.symm same] using prior j

theorem scatterRelated {α S T : Type} [Zero S] [Add S] [Sub S] [Zero T] [Add T] [Sub T]
    {n ni nb : Nat} (mesh : Mesh2D.Mesh α n ni nb) (rel : S → T → Prop)
    (zero : rel 0 0) (add : ∀ {a b x y}, rel a x → rel b y → rel (a+b) (x+y))
    (sub : ∀ {a b x y}, rel a x → rel b y → rel (a-b) (x-y))
    (inside : Values S ni) (outside : Values S nb) (iReal : Values T ni) (oReal : Values T nb)
    (iFits : ∀ j : Fin ni, rel inside[j] iReal[j]) (oFits : ∀ j : Fin nb, rel outside[j] oReal[j]) :
    ∀ cell : Fin n, rel (Mesh2D.scatter mesh inside outside)[cell] (Mesh2D.scatter mesh iReal oReal)[cell] := by
  let fields (xs : Values S n) (ys : Values T n) := ∀ j : Fin n, rel xs[j] ys[j]
  unfold Mesh2D.scatter
  refine finFoldl_related (rel := fields) _ _ _ _ ?_ ?_
  · refine finFoldl_related (rel := fields) _ _ _ _ ?_ ?_
    · intro j
      simpa only [Fin.getElem_fin, Vector.getElem_replicate] using zero
    · intro j xs ys old
      let f := mesh.interior[j]
      exact updateRelated rel f.neighbor
        (updateRelated rel f.owner old (add (old f.owner) (iFits j)))
        (sub (old f.neighbor) (iFits j))
  · intro j xs ys old
    let cell := mesh.boundary[j].1
    exact updateRelated rel cell old (add (old cell) (oFits j))

theorem scatterFits {p n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb)
    (inside : Values (Eval p) ni) (outside : Values (Eval p) nb)
    (iReal : Values ℝ ni) (oReal : Values ℝ nb)
    (iFits : ∀ j : Fin ni, inside[j].Fits iReal[j])
    (oFits : ∀ j : Fin nb, outside[j].Fits oReal[j]) :
    ∀ cell : Fin n, (Mesh2D.scatter mesh inside outside)[cell].Fits
      (Mesh2D.scatter mesh iReal oReal)[cell] :=
  scatterRelated mesh Eval.Fits (budgetZeroFits p) Eval.fitsAdd Eval.fitsSub inside outside iReal oReal iFits oFits

theorem foldSumFits {α : Type} {p : Nat} (items : Array α)
    (enclose : α → Eval p) (real : α → ℝ)
    (fits : ∀ j : α, (enclose j).Fits (real j)) :
    (items.foldl (fun seen item => seen + enclose item) 0).Fits
      (items.foldl (fun seen item => seen + real item) 0) := by
  have lift (todo : List α) (a : Eval p) (b : ℝ) (start : a.Fits b) :
      (todo.foldl (fun seen item => seen + enclose item) a).Fits
        (todo.foldl (fun seen item => seen + real item) b) := by
    induction todo generalizing a b with
    | nil => exact start
    | cons hd tl ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _ _ (Eval.fitsAdd start (fits hd))
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact lift items.toList _ _ (budgetZeroFits p)

end CFDLean.Exec.FV.Contracts.EulerHO

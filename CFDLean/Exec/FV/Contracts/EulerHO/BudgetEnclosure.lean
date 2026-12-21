import CFDLean.Exec.FV.Contracts.Multidimensional.CartesianRelation

/-! Enclosures for ordered additions and subtractions in the actual mesh scatter. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open E1.Interval
open Mesh2D (Values)
open Multidimensional (finFoldl_related)

theorem budgetZeroFits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
  simpa only [Rat.cast_zero] using Eval.fitsConstant p 0

private theorem updateFits {p n : Nat} {xs : Values (Eval p) n} {ys : Values ℝ n}
    {x : Eval p} {y : ℝ} (i : Fin n) (prior : ∀ j : Fin n, xs[j].Fits ys[j])
    (value : x.Fits y) : ∀ j : Fin n, (xs.set i x)[j].Fits (ys.set i y)[j] := by
  intro j
  by_cases same : j.val = i.val
  · simpa [Vector.getElem_set, same] using value
  · simpa [Vector.getElem_set, same, Ne.symm same] using prior j

theorem scatterFits {p n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb)
    (inside : Values (Eval p) ni) (outside : Values (Eval p) nb)
    (iReal : Values ℝ ni) (oReal : Values ℝ nb)
    (iFits : ∀ j : Fin ni, inside[j].Fits iReal[j])
    (oFits : ∀ j : Fin nb, outside[j].Fits oReal[j]) :
    ∀ cell : Fin n, (Mesh2D.scatter mesh inside outside)[cell].Fits
      (Mesh2D.scatter mesh iReal oReal)[cell] := by
  let rel (xs : Values (Eval p) n) (ys : Values ℝ n) :=
    ∀ j : Fin n, xs[j].Fits ys[j]
  unfold Mesh2D.scatter
  refine finFoldl_related (rel := rel) _ _ _ _ ?_ ?_
  · refine finFoldl_related (rel := rel) _ _ _ _ ?_ ?_
    · intro j
      simpa only [Fin.getElem_fin, Vector.getElem_replicate] using budgetZeroFits p
    · intro j xs ys old
      let f := mesh.interior[j]
      exact updateFits f.neighbor
        (updateFits f.owner old (Eval.fitsAdd (old f.owner) (iFits j)))
        (Eval.fitsSub (old f.neighbor) (iFits j))
  · intro j xs ys old
    let cell := mesh.boundary[j].1
    exact updateFits cell old (Eval.fitsAdd (old cell) (oFits j))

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

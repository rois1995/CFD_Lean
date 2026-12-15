import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineRelated
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineFaces

/-! Ordered component and trace relations for the Euler line enclosure. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open scoped CFDLean.Exec.E1.Interval

variable {p : Nat}

theorem lineWidthAt_uniform {α : Type} [Zero α] (dx : α) {n : Nat} (i : Fin n) :
    widthAt ((MeshOption.uniform dx).toWidths n) i.val = dx := by
  have inside : i.val < ((MeshOption.uniform dx).toWidths n).size := by simp [MeshOption.toWidths]
  rw [widthAt_of_lt _ inside]
  simp [MeshOption.toWidths]

private theorem cast_prev {n m : Nat} (h : n = m) (i : Fin n) :
    Fin.cast h (prevIdx i) = prevIdx (Fin.cast h i) := by subst m; rfl

theorem eulerLine_cast_next {n m : Nat} (h : n = m) (i : Fin n) :
    Fin.cast h (nextIdx i) = nextIdx (Fin.cast h i) := by subst m; rfl

private theorem stateFits {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (held : ArrayRel EulerFits u v) (i : Fin u.size) : EulerFits u[i] v[Fin.cast held.size_eq i] :=
  held.cell i.val i.isLt (Fin.cast held.size_eq i).isLt

def eulerLineLimiterAudit (dx : Eval p) (u : Array (EulerState (Eval p))) (i : Fin u.size) (k : Fin 3) :
    Except Failure Unit :=
  auditSign (eulerLineSlopeProduct dx u i k)

private theorem half_fits : (Scalar.half : Eval p).Fits (Scalar.half : ℝ) := by
  change (constant p (1/2)).Fits (1/2 : ℝ)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1/2)

private theorem musclPair_fits {dx : Eval p} {width : ℝ}
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits width) (held : ArrayRel EulerFits u v) (i : Fin u.size)
    (audited : ∀ k, eulerLineLimiterAudit dx u i k = .ok ()) :
    let l := eulerMusclCell .vanLeer (fun _ => true) ((MeshOption.uniform dx).toWidths u.size) u i
    let r := eulerMusclCell .vanLeer (fun _ => true) ((MeshOption.uniform width).toWidths v.size) v (Fin.cast held.size_eq i)
    EulerFits l.1 r.1 ∧ EulerFits l.2 r.2 := by
  have center := stateFits held i
  have before : EulerFits u[prevIdx i] v[prevIdx (Fin.cast held.size_eq i)] := by
    simpa only [cast_prev] using stateFits held (prevIdx i)
  have after : EulerFits u[nextIdx i] v[nextIdx (Fin.cast held.size_eq i)] := by
    simpa only [eulerLine_cast_next] using stateFits held (nextIdx i)
  let column (k : Fin 3) := u.map (fun x => x k)
  let exactColumn (k : Fin 3) := v.map (fun x => x k)
  let c (k : Fin 3) : Fin (column k).size := Fin.cast Array.size_map.symm i
  let j (k : Fin 3) : Fin (exactColumn k).size := Fin.cast Array.size_map.symm (Fin.cast held.size_eq i)
  let w := (MeshOption.uniform dx).toWidths u.size
  let ew := (MeshOption.uniform width).toWidths v.size
  have wLeft (k : Fin 3) (index : Fin (column k).size) :
      @widthAt (Eval p) Scalar.toZero w index.val = dx :=
    @lineWidthAt_uniform (Eval p) Scalar.toZero dx u.size ⟨index.val, by simpa [column] using index.isLt⟩
  have wRight (k : Fin 3) (index : Fin (exactColumn k).size) :
      @widthAt ℝ Scalar.toZero ew index.val = width :=
    @lineWidthAt_uniform ℝ Scalar.toZero width v.size ⟨index.val, by simpa [exactColumn] using index.isLt⟩
  have twice : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := evalNat_fits 2
  have back (k : Fin 3) : (nuBackDiff w (column k) (c k)).Fits (nuBackDiff ew (exactColumn k) (j k)) := by
    have fit := Eval.fitsMul (Eval.fitsDiv (Eval.fitsMul twice hdx) (Eval.fitsAdd hdx hdx))
      (Eval.fitsSub (center k) (before k))
    simp only [nuBackDiff, wLeft, wRight]
    simp only [column, exactColumn, c, j, prevIdx, Fin.getElem_fin, Fin.val_cast, Array.size_map, Array.getElem_map] at fit ⊢
    exact fit
  have fwd (k : Fin 3) : (nuFwdDiff w (column k) (c k)).Fits (nuFwdDiff ew (exactColumn k) (j k)) := by
    have fit := Eval.fitsMul (Eval.fitsDiv (Eval.fitsMul twice hdx) (Eval.fitsAdd hdx hdx))
      (Eval.fitsSub (after k) (center k))
    simp only [nuFwdDiff, wLeft, wRight]
    simp only [column, exactColumn, c, j, nextIdx, Fin.getElem_fin, Fin.val_cast, Array.size_map, Array.getElem_map] at fit ⊢
    exact fit
  have slope (k : Fin 3) :=
    Eval.fitsDiv (limiterSlope_fits (L := .vanLeer) (back k) (fwd k)
      (fun _ => auditSign_agrees (Eval.fitsMul (back k) (fwd k)) (audited k))) twice
  have selected (k : Fin 3) : Eval.Fits (column k)[c k] (exactColumn k)[j k] := by
    simpa only [column, exactColumn, c, j, Fin.getElem_fin, Fin.val_cast, Array.getElem_map] using center k
  dsimp only
  rw [eulerMusclCell_eq, eulerMusclCell_eq]
  simp only [selectEulerPair, Bool.and_self, ite_true]
  constructor <;> intro k <;> fin_cases k
  · exact Eval.fitsSub (selected 0) (slope 0)
  · exact Eval.fitsSub (selected 1) (slope 1)
  · exact Eval.fitsSub (selected 2) (slope 2)
  · exact Eval.fitsAdd (selected 0) (slope 0)
  · exact Eval.fitsAdd (selected 1) (slope 1)
  · exact Eval.fitsAdd (selected 2) (slope 2)

private theorem wenoPair_fits {dx epsilon : Eval p} {width regularization : ℝ}
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits width) (he : epsilon.Fits regularization)
    (held : ArrayRel EulerFits u v) (i : Fin u.size) :
    let l := eulerCell .weno epsilon (fun _ => true) ((MeshOption.uniform dx).toWidths u.size) u i
    let r := eulerCell .weno regularization (fun _ => true) ((MeshOption.uniform width).toWidths v.size) v (Fin.cast held.size_eq i)
    EulerFits l.1 r.1 ∧ EulerFits l.2 r.2 := by
  have edge (k : Fin 3) := HighOrderBinary64.periodicWenoCell_fits held.size_eq he
    (w := fun j => widthAt ((MeshOption.uniform dx).toWidths u.size) j.val)
    (a := fun j => widthAt ((MeshOption.uniform width).toWidths v.size) j.val)
    (u := fun j => u[j] k) (v := fun j => v[j] k)
    (fun j => by simpa only [lineWidthAt_uniform] using hdx)
    (fun j => stateFits held j k) i
  dsimp only
  simp only [eulerCell, eulerComponent, selectEulerPair, Bool.and_self, ite_true]
  constructor <;> intro k <;> fin_cases k
  · exact (edge 0).1
  · exact (edge 1).1
  · exact (edge 2).1
  · exact (edge 0).2
  · exact (edge 1).2
  · exact (edge 2).2

/-- Both raw states are enclosed componentwise, before applying either fallback predicate. -/
theorem eulerLineRawPairs_fits (method : EulerLineMethod) {dx epsilon : Eval p} {width regularization : ℝ}
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits width) (he : epsilon.Fits regularization) (held : ArrayRel EulerFits u v)
    (audited : method = .vanLeer → ∀ i k, eulerLineLimiterAudit dx u i k = .ok ()) (i : Fin u.size) :
    let l := (eulerLineRawPairs method dx epsilon u).get i
    let r := (eulerLineRawPairs method width regularization v).get (Fin.cast held.size_eq i)
    EulerFits l.1 r.1 ∧ EulerFits l.2 r.2 := by
  dsimp only
  rw [eulerLineRawPairs_get, eulerLineRawPairs_get]
  cases method
  · exact ⟨stateFits held i, stateFits held i⟩
  · exact musclPair_fits hdx held i (audited rfl i)
  · exact wenoPair_fits hdx he held i

/-- Relate the shared indexed advance on already certified face endpoints. -/
theorem eulerLineFromPairs_fits (method : EulerLineMethod) {dx gamma dt : Eval p} {width g step : ℝ}
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    {pairs : Mesh2D.Values (EulerState (Eval p) × EulerState (Eval p)) u.size}
    {reference : Mesh2D.Values (EulerState ℝ × EulerState ℝ) v.size}
    (hdx : dx.Fits width) (hg : gamma.Fits g) (ht : dt.Fits step) (held : ArrayRel EulerFits u v)
    (traces : ∀ i : Fin u.size, let l := pairs.get i; let r := reference.get (Fin.cast held.size_eq i)
      EulerFits l.1 r.1 ∧ EulerFits l.2 r.2) :
    ArrayRel EulerFits (eulerLineFromPairs method dx gamma evalSqrt dt u pairs)
      (eulerLineFromPairs method width g Real.sqrt step v reference) := by
  refine ⟨by simpa only [eulerLineFromPairs_size] using held.size_eq, ?_⟩
  have transfer {l r : EulerState (Eval p)} {x y : EulerState ℝ}
      (hl : EulerFits l x) (hr : EulerFits r y) :
      EulerFits (eulerLineTransfer gamma evalSqrt l r) (eulerLineTransfer g Real.sqrt x y) :=
    legacyEulerTransfer_fits hg hl hr
  intro j hj hk k
  let i : Fin u.size := ⟨j, by simpa only [eulerLineFromPairs_size] using hj⟩
  change (((eulerLineFromPairs method dx gamma evalSqrt dt u pairs)[i.val]'hj) k).Fits
    (((eulerLineFromPairs method width g Real.sqrt step v reference)[(Fin.cast held.size_eq i).val]'hk) k)
  rw [eulerLineFromPairs_cell, eulerLineFromPairs_cell]
  have outgoingRight := (traces (nextIdx i)).1
  have incomingLeft := (traces (prevIdx i)).2
  rw [eulerLine_cast_next] at outgoingRight
  rw [cast_prev] at incomingLeft
  exact Eval.fitsSub (stateFits held i k) (Eval.fitsMul (Eval.fitsDiv ht hdx)
    (Eval.fitsSub (transfer (traces i).2 outgoingRight k) (transfer incomingLeft (traces i).1 k)))

end CFDLean.Exec.FV.Contracts.Multidimensional

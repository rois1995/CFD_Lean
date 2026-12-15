import CFDLean.Exec.FV.CartesianWeno
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.WenoInterval
import CFDLean.Exec.FV.Contracts.Multidimensional.CartesianRelation

/-! Outward enclosures of the shared normal and transverse WENO reconstruction. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values)

variable {p : Nat}

scoped instance evalNat (k : Nat) : OfNat (Eval p) k where
  ofNat := ⟨round p (k : ℚ) (k : ℚ)⟩

@[simp] theorem evalNat_fits (k : Nat) : (@OfNat.ofNat (Eval p) k (evalNat k)).Fits (k : ℝ) := by
  change (Eval.mk (p := p) (round p (k : ℚ) (k : ℚ))).Fits (k : ℝ)
  simpa only [Rat.cast_natCast] using Eval.fitsConstant p (k : ℚ)

private theorem fitsMin {a b : Eval p} {x y : ℝ} (ha : a.Fits x) (hb : b.Fits y) :
    (Scalar.min a b).Fits (Scalar.min x y) := scalar_min_encloses ha hb

private theorem square_fits {a : Eval p} {x : ℝ} (ha : a.Fits x) :
    (CartesianWeno.square a).Fits (CartesianWeno.square x) := Eval.fitsMul ha ha

abbrev PolynomialRelated (left : CartesianWeno.Polynomial (Eval p)) (right : CartesianWeno.Polynomial ℝ) : Prop :=
  RelatedValues Eval.Fits left right

private theorem smoothness_fits {left : CartesianWeno.Polynomial (Eval p)} {right : CartesianWeno.Polynomial ℝ}
    (h : PolynomialRelated left right) : (CartesianWeno.smoothness left).Fits (CartesianWeno.smoothness right) := by
  have b := h 0
  have c := h 1
  have d := h 2
  have e := h 3
  have term1 := square_fits (Eval.fitsAdd b (Eval.fitsDiv d (evalNat_fits 4)))
  have term2 := Eval.fitsDiv (square_fits (Eval.fitsAdd c
    (Eval.fitsDiv (Eval.fitsMul (evalNat_fits 3) e) (evalNat_fits 10)))) (evalNat_fits 3)
  have term3 := Eval.fitsDiv (square_fits (Eval.fitsDiv d (evalNat_fits 2))) (evalNat_fits 5)
  have term4 := Eval.fitsDiv (square_fits (Eval.fitsDiv e (evalNat_fits 5))) (evalNat_fits 7)
  have term5 := square_fits (Eval.fitsAdd (Eval.fitsMul (evalNat_fits 2) c) e)
  have term6 := Eval.fitsDiv (square_fits (Eval.fitsMul (evalNat_fits 3) d)) (evalNat_fits 3)
  have term7 := Eval.fitsDiv (square_fits (Eval.fitsMul (evalNat_fits 2) e)) (evalNat_fits 5)
  have term8 := square_fits (Eval.fitsMul (evalNat_fits 6) d)
  have term9 := Eval.fitsDiv (square_fits (Eval.fitsMul (evalNat_fits 12) e)) (evalNat_fits 3)
  have term10 := square_fits (Eval.fitsMul (evalNat_fits 24) e)
  exact Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd
    (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd term1 term2) term3) term4) term5) term6) term7) term8) term9) term10

theorem evaluate_fits {m x : Eval p} {u y : ℝ} {left : CartesianWeno.Polynomial (Eval p)}
    {right : CartesianWeno.Polynomial ℝ} (hm : m.Fits u) (hx : x.Fits y)
    (h : PolynomialRelated left right) : (CartesianWeno.evaluate m left x).Fits (CartesianWeno.evaluate u right y) := by
  have xx := square_fits hx
  have one := evalNat_fits (p := p) 1
  have b := Eval.fitsMul (h 0) hx
  have c := Eval.fitsMul (h 1) (Eval.fitsSub xx (Eval.fitsDiv one (evalNat_fits 12)))
  have d := Eval.fitsMul (Eval.fitsMul (h 2) xx) hx
  have e := Eval.fitsMul (h 3) (Eval.fitsSub (square_fits xx) (Eval.fitsDiv one (evalNat_fits 80)))
  exact Eval.fitsAdd hm (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd b c) d) e)

structure StencilRelated (sample : GradedWeno.Stencil (Eval p)) (reference : GradedWeno.Stencil ℝ) : Prop where
  farLeft : sample.farLeft.Fits reference.farLeft
  left : sample.left.Fits reference.left
  center : sample.center.Fits reference.center
  right : sample.right.Fits reference.right
  farRight : sample.farRight.Fits reference.farRight

theorem gather_related {F : Type} {left : F → Eval p} {right : F → ℝ}
    (prev next : F → F) (input : ∀ i, (left i).Fits (right i)) (f : F) :
    StencilRelated (GradedWeno.gather prev next left f) (GradedWeno.gather prev next right f) :=
  ⟨input _, input _, input _, input _, input _⟩

/-- The shared normal reconstruction on the unit-width stencil preserves the scalar relation. -/
theorem normalEdge_fits {k : Nat} {epsilon : Eval p} {regularization : ℝ}
    {u : Fin k → Eval p} {v : Fin k → ℝ} (he : epsilon.Fits regularization)
    (hu : ∀ i, (u i).Fits (v i)) (prev next : Fin k → Fin k) (i : Fin k) :
    (GradedWeno.edge epsilon ⟨1, 1, 1, 1, 1⟩ (GradedWeno.gather prev next u i)).Fits
      (GradedWeno.edge regularization ⟨1, 1, 1, 1, 1⟩ (GradedWeno.gather prev next v i)) :=
  HighOrderBinary64.uniformWenoEdge_fits he hu prev next i

/-- Names for the intermediate expressions of `CartesianWeno.transverse` used only in its proof. -/
private structure Polynomials (α : Type) where
  central : CartesianWeno.Polynomial α
  left : CartesianWeno.Polynomial α
  middle : CartesianWeno.Polynomial α
  right : CartesianWeno.Polynomial α

private noncomputable def polynomials {α : Type} [Scalar α] [∀ k, OfNat α k] (u : GradedWeno.Stencil α) : Polynomials α :=
  let l₂ := u.farLeft - u.center
  let l := u.left - u.center
  let r := u.right - u.center
  let r₂ := u.farRight - u.center
  let opt : CartesianWeno.Polynomial α := #v[
    5 * (l₂ - r₂) / 48 + 17 * (r - l) / 24,
    3 * (l + r) / 4 - (l₂ + r₂) / 16,
    (r₂ - l₂) / 12 + (l - r) / 6,
    (l₂ + r₂) / 24 - (l + r) / 6]
  let left : CartesianWeno.Polynomial α := #v[l₂ / 2 - 2 * l, l₂ / 2 - l, 0, 0]
  let middle : CartesianWeno.Polynomial α := #v[(r - l) / 2, (l + r) / 2, 0, 0]
  let right : CartesianWeno.Polynomial α := #v[2 * r - r₂ / 2, r₂ / 2 - r, 0, 0]
  ⟨_root_.Vector.ofFn (fun k => 2 * opt[k] - (left[k] + middle[k] + right[k]) / 3), left, middle, right⟩

private noncomputable def weightedPolynomials {α : Type} [Scalar α] [∀ k, OfNat α k] (epsilon : α) (ps : Polynomials α) :
    CartesianWeno.Polynomial α :=
  let a := epsilon + CartesianWeno.smoothness ps.central
  let b := epsilon + CartesianWeno.smoothness ps.left
  let c := epsilon + CartesianWeno.smoothness ps.middle
  let d := epsilon + CartesianWeno.smoothness ps.right
  let smallest := Scalar.min a (Scalar.min b (Scalar.min c d))
  let wa := 3 * CartesianWeno.square (smallest / a)
  let wb := CartesianWeno.square (smallest / b)
  let wc := CartesianWeno.square (smallest / c)
  let wd := CartesianWeno.square (smallest / d)
  let total := wa + wb + wc + wd
  _root_.Vector.ofFn fun k => (wa * ps.central[k] + wb * ps.left[k] + wc * ps.middle[k] + wd * ps.right[k]) / total

private theorem decomposition {α : Type} [Scalar α] [∀ k, OfNat α k]
    (epsilon : α) (u : GradedWeno.Stencil α) :
    CartesianWeno.transverse epsilon u = weightedPolynomials epsilon (polynomials u) := rfl

/-- Reconstruct no transverse variation when all five exact means coincide. -/
theorem transverse_constant (epsilon value : ℝ) :
    CartesianWeno.transverse epsilon ⟨value, value, value, value, value⟩ = Vector.replicate 4 0 := by
  let stencil : GradedWeno.Stencil ℝ := ⟨value, value, value, value, value⟩
  let ps := polynomials stencil
  have left (i : Fin 4) : ps.left[i] = 0 := by
    fin_cases i <;> simp [ps, polynomials, stencil]
  have middle (i : Fin 4) : ps.middle[i] = 0 := by
    fin_cases i <;> simp [ps, polynomials, stencil]
  have right (i : Fin 4) : ps.right[i] = 0 := by
    fin_cases i <;> simp [ps, polynomials, stencil]
  have central (i : Fin 4) : ps.central[i] = 0 := by
    fin_cases i <;> simp [ps, polynomials, stencil]
  rw [decomposition]
  apply Vector.ext
  intro i hi
  let k : Fin 4 := ⟨i, hi⟩
  change (weightedPolynomials epsilon ps)[k] = (Vector.replicate 4 (0 : ℝ))[k]
  simp only [weightedPolynomials, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_replicate]
  rw [show ps.central[i] = 0 from central k, show ps.left[i] = 0 from left k,
    show ps.middle[i] = 0 from middle k, show ps.right[i] = 0 from right k]
  simp

private theorem polynomials_fits {left : GradedWeno.Stencil (Eval p)} {right : GradedWeno.Stencil ℝ}
    (h : StencilRelated left right) :
    PolynomialRelated (polynomials left).central (polynomials right).central ∧
    PolynomialRelated (polynomials left).left (polynomials right).left ∧
    PolynomialRelated (polynomials left).middle (polynomials right).middle ∧
    PolynomialRelated (polynomials left).right (polynomials right).right := by
  have l₂ := Eval.fitsSub h.farLeft h.center
  have l := Eval.fitsSub h.left h.center
  have r := Eval.fitsSub h.right h.center
  have r₂ := Eval.fitsSub h.farRight h.center
  have leftFit : PolynomialRelated (polynomials left).left (polynomials right).left := by
    intro j
    fin_cases j
    · exact Eval.fitsSub (Eval.fitsDiv l₂ (evalNat_fits 2)) (Eval.fitsMul (evalNat_fits 2) l)
    · exact Eval.fitsSub (Eval.fitsDiv l₂ (evalNat_fits 2)) l
    · exact evalNat_fits 0
    · exact evalNat_fits 0
  have midFit : PolynomialRelated (polynomials left).middle (polynomials right).middle := by
    intro j
    fin_cases j
    · exact Eval.fitsDiv (Eval.fitsSub r l) (evalNat_fits 2)
    · exact Eval.fitsDiv (Eval.fitsAdd l r) (evalNat_fits 2)
    · exact evalNat_fits 0
    · exact evalNat_fits 0
  have rightFit : PolynomialRelated (polynomials left).right (polynomials right).right := by
    intro j
    fin_cases j
    · exact Eval.fitsSub (Eval.fitsMul (evalNat_fits 2) r) (Eval.fitsDiv r₂ (evalNat_fits 2))
    · exact Eval.fitsSub (Eval.fitsDiv r₂ (evalNat_fits 2)) r
    · exact evalNat_fits 0
    · exact evalNat_fits 0
  have bg (j : Fin 4) := Eval.fitsDiv (Eval.fitsAdd (Eval.fitsAdd (leftFit j) (midFit j)) (rightFit j))
    (evalNat_fits 3)
  refine ⟨?_, leftFit, midFit, rightFit⟩
  intro j
  fin_cases j
  · exact Eval.fitsSub (Eval.fitsMul (evalNat_fits 2) (Eval.fitsAdd
      (Eval.fitsDiv (Eval.fitsMul (evalNat_fits 5) (Eval.fitsSub l₂ r₂)) (evalNat_fits 48))
      (Eval.fitsDiv (Eval.fitsMul (evalNat_fits 17) (Eval.fitsSub r l)) (evalNat_fits 24)))) (bg 0)
  · exact Eval.fitsSub (Eval.fitsMul (evalNat_fits 2) (Eval.fitsSub
      (Eval.fitsDiv (Eval.fitsMul (evalNat_fits 3) (Eval.fitsAdd l r)) (evalNat_fits 4))
      (Eval.fitsDiv (Eval.fitsAdd l₂ r₂) (evalNat_fits 16)))) (bg 1)
  · exact Eval.fitsSub (Eval.fitsMul (evalNat_fits 2) (Eval.fitsAdd
      (Eval.fitsDiv (Eval.fitsSub r₂ l₂) (evalNat_fits 12))
      (Eval.fitsDiv (Eval.fitsSub l r) (evalNat_fits 6)))) (bg 2)
  · exact Eval.fitsSub (Eval.fitsMul (evalNat_fits 2) (Eval.fitsSub
      (Eval.fitsDiv (Eval.fitsAdd l₂ r₂) (evalNat_fits 24))
      (Eval.fitsDiv (Eval.fitsAdd l r) (evalNat_fits 6)))) (bg 3)

/-- Relate the exact and outward-rounded transverse coefficients without changing the stencil. -/
theorem transverse_fits {epsilon : Eval p} {regularization : ℝ} {left : GradedWeno.Stencil (Eval p)}
    {right : GradedWeno.Stencil ℝ} (he : epsilon.Fits regularization) (h : StencilRelated left right) :
    PolynomialRelated (CartesianWeno.transverse epsilon left) (CartesianWeno.transverse regularization right) := by
  rw [decomposition, decomposition]
  obtain ⟨hc, hl, hm, hr⟩ := polynomials_fits h
  have a := Eval.fitsAdd he (smoothness_fits hc)
  have b := Eval.fitsAdd he (smoothness_fits hl)
  have c := Eval.fitsAdd he (smoothness_fits hm)
  have d := Eval.fitsAdd he (smoothness_fits hr)
  have smallest := fitsMin a (fitsMin b (fitsMin c d))
  have wa := Eval.fitsMul (evalNat_fits 3) (square_fits (Eval.fitsDiv smallest a))
  have wb := square_fits (Eval.fitsDiv smallest b)
  have wc := square_fits (Eval.fitsDiv smallest c)
  have wd := square_fits (Eval.fitsDiv smallest d)
  have total := Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd wa wb) wc) wd
  intro k
  simp only [weightedPolynomials, Fin.getElem_fin, Vector.getElem_ofFn]
  exact Eval.fitsDiv (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd
    (Eval.fitsMul wa (hc k)) (Eval.fitsMul wb (hl k))) (Eval.fitsMul wc (hm k))) (Eval.fitsMul wd (hr k))) total

end CFDLean.Exec.FV.Contracts.Multidimensional

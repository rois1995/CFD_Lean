import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineFaces

/-! Component relations for the MD64 line checker using the existing Euler operators. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open scoped CFDLean.Exec.E1.Interval

variable {p : Nat}

theorem conservedEulerPressure_fits {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)}
    {v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x v) :
    (pressure 1 Scalar.two gamma x).Fits (pressure 1 Scalar.two g v) := by
  have one : (1 : Eval p).Fits (1 : ℝ) := by
    change (constant p 1).Fits (1 : ℝ)
    simpa only [Rat.cast_one] using constant_fits p 1
  have two : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
    change (constant p 2).Fits (2 : ℝ)
    simpa only [Rat.cast_ofNat] using constant_fits p 2
  exact Eval.fitsMul (Eval.fitsSub hg one)
    (Eval.fitsSub (hx 2) (Eval.fitsDiv (Eval.fitsMul (hx 1) (hx 1)) (Eval.fitsMul two (hx 0))))

private theorem conservedEulerFlux_fits {gamma : Eval p} {g : ℝ} {x : EulerState (Eval p)}
    {u : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) :
    EulerFits ((euler 1 Scalar.two gamma Scalar.abs evalSqrt Scalar.max).flux x)
      ((euler 1 Scalar.two g Scalar.abs Real.sqrt Scalar.max).flux u) := by
  have pressure := conservedEulerPressure_fits hg hx
  have velocity := Eval.fitsDiv (hx 1) (hx 0)
  intro c
  fin_cases c
  · exact hx 1
  · exact Eval.fitsAdd (Eval.fitsMul (hx 1) velocity) pressure
  · exact Eval.fitsMul (Eval.fitsAdd (hx 2) pressure) velocity

theorem legacyEulerTransfer_fits {gamma : Eval p} {g : ℝ} {x y : EulerState (Eval p)}
    {u v : EulerState ℝ} (hg : gamma.Fits g) (hx : EulerFits x u) (hy : EulerFits y v) :
    EulerFits (eulerLineTransfer gamma evalSqrt x y) (eulerLineTransfer g Real.sqrt u v) := by
  have half : (Scalar.half : Eval p).Fits (Scalar.half : ℝ) := by
    change (constant p (1 / 2)).Fits (1 / 2 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1 / 2)
  intro c
  exact Eval.fitsSub (Eval.fitsMul half (Eval.fitsAdd (conservedEulerFlux_fits hg hx c)
    (conservedEulerFlux_fits hg hy c))) (Eval.fitsMul (Eval.fitsMul (eulerSpeed_fits hg hx hy) half)
      (Eval.fitsSub (hy c) (hx c)))

theorem conservedEulerBlend_fits {a b : Eval p} {s t : ℝ} {xs ys : Array (EulerState (Eval p))}
    {us vs : Array (EulerState ℝ)} (ha : a.Fits s) (hb : b.Fits t)
    (hx : ArrayRel EulerFits xs us) (hy : ArrayRel EulerFits ys vs) :
    ArrayRel EulerFits (eulerBlend a xs b ys) (eulerBlend s us t vs) := by
  refine ⟨by simp [eulerBlend, hx.size_eq, hy.size_eq], ?_⟩
  intro i hi hj c
  unfold eulerBlend at hi hj ⊢
  have left : i < xs.size ∧ i < ys.size := by simpa only [Array.size_zipWith, Nat.lt_min] using hi
  have right : i < us.size ∧ i < vs.size := by simpa only [Array.size_zipWith, Nat.lt_min] using hj
  simp only [Array.getElem_zipWith]
  exact Eval.fitsAdd (Eval.fitsMul ha (hx.cell i left.1 right.1 c)) (Eval.fitsMul hb (hy.cell i left.2 right.2 c))

theorem packEuler_fits {xs : Array (EulerState (Eval p))} {ys : Array (EulerState ℝ)}
    (h : ArrayRel EulerFits xs ys) : EvalArray (packEuler xs) (packEuler ys) := by
  refine ⟨by simp [h.size_eq], ?_⟩
  intro i hi hj
  have left : i < xs.size * 3 := by simpa using hi
  have right : i < ys.size * 3 := by simpa using hj
  simp only [packEuler, Array.getElem_ofFn]
  exact h.cell (i / 3) (by omega) (by omega) ⟨i % 3, by omega⟩

end CFDLean.Exec.FV.Contracts.Multidimensional

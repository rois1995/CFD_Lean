import CFDLean.Exec.E1.IntervalKernel

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec

variable {p : Nat} {x y : Eval p} {a b : ℝ}

private theorem mapEval_fits (f : Dyadic → Result) (g : ℝ → ℝ)
    (sound : ∀ i w, i.Contains w → Encloses (f i) (g w)) (hx : x.Fits a) :
    (Eval.mk (p := p) (x.result.bind f)).Fits (g a) := by
  rcases x with ⟨error | enclosure⟩
  · trivial
  · exact sound enclosure a hx

private theorem zipEval_fits (f : Dyadic → Dyadic → Result) (g : ℝ → ℝ → ℝ)
    (sound : ∀ i j w z, i.Contains w → j.Contains z → Encloses (f i j) (g w z))
    (hx : x.Fits a) (hy : y.Fits b) :
    (Eval.mk (p := p) (x.result.bind fun i => y.result.bind (f i))).Fits (g a b) := by
  rcases x with ⟨error | left⟩
  · trivial
  · rcases y with ⟨error | right⟩
    · trivial
    · exact sound left right a b hx hy

theorem Eval.fitsAdd (hx : x.Fits a) (hy : y.Fits b) : (x + y).Fits (a + b) :=
  zipEval_fits (add p) (· + ·) (fun _ _ _ _ => add_encloses p) hx hy

theorem Eval.fitsSub (hx : x.Fits a) (hy : y.Fits b) : (x - y).Fits (a - b) :=
  zipEval_fits (sub p) (· - ·) (fun _ _ _ _ => sub_encloses p) hx hy

theorem Eval.fitsMul (hx : x.Fits a) (hy : y.Fits b) : (x * y).Fits (a * b) :=
  zipEval_fits (mul p) (· * ·) (fun _ _ _ _ => mul_encloses p) hx hy

theorem Eval.fitsDiv (hx : x.Fits a) (hy : y.Fits b) : (x / y).Fits (a / b) :=
  zipEval_fits (div p) (· / ·) (fun _ _ _ _ => div_encloses p) hx hy

theorem Eval.fitsNeg (hx : x.Fits a) : (-x).Fits (-a) :=
  mapEval_fits (neg p) Neg.neg (fun _ _ => neg_encloses p) hx

theorem Eval.fitsAbs (hx : x.Fits a) : (Scalar.abs x).Fits (Scalar.abs a) :=
  mapEval_fits (absolute p) abs (fun _ _ => absolute_encloses p) hx

theorem Eval.fitsMax (hx : x.Fits a) (hy : y.Fits b) : (Scalar.max x y).Fits (Scalar.max a b) :=
  zipEval_fits (maximum p) max (fun _ _ _ _ => maximum_encloses p) hx hy

theorem Eval.fitsConstant (p : Nat) (q : ℚ) :
    (Eval.mk (p := p) (round p q q)).Fits (q : ℝ) :=
  round_encloses p le_rfl le_rfl

end CFDLean.Exec.E1.Interval

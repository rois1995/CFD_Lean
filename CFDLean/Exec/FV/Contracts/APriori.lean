import Mathlib.Data.Rat.Cast.Order

namespace CFDLean.Exec.FV.Contracts.APriori

/-- Maximum ideal magnitude, absolute error, and largest pre-rounding magnitude
used so far. The last field is checked against the FP-1 finite range. -/
structure Bound where
  magnitude : ℚ
  error : ℚ
  peak : ℚ
  deriving Repr

def unitRoundoff : ℚ := 1 / 2^53
def underflowError : ℚ := 1 / 2^1075
def maxFinite : ℚ := (2^53 - 1) * 2^971

def Bound.input (m : ℚ) : Bound := ⟨m, 0, m⟩

def Bound.round (m perturbation allowance inherited : ℚ) : Bound :=
  let pre := m + perturbation
  ⟨m, perturbation + unitRoundoff * pre + allowance, max inherited pre⟩

/-- Addition and subtraction have the same majorant. -/
def Bound.sum (a b : Bound) : Bound :=
  .round (a.magnitude + b.magnitude) (a.error + b.error) 0 (max a.peak b.peak)

def Bound.product (a b : Bound) : Bound :=
  .round (a.magnitude * b.magnitude) (a.magnitude * b.error + b.magnitude * a.error + a.error * b.error)
    underflowError (max a.peak b.peak)

/-- The divisor is a decoded positive constant in this kernel. -/
def Bound.quotient (a : Bound) (d : ℚ) : Bound :=
  .round (a.magnitude / d) (a.error / d) underflowError a.peak

/-- Bound the first-order periodic Burgers Forward Euler cell update in its executed order. -/
def forwardEuler (amplitude width timeCap : ℚ) : Bound :=
  let cell := Bound.input amplitude
  let flux := (cell.product cell).quotient 2
  let speed := cell.quotient 2
  let face := ((flux.sum flux).quotient 2).sum (speed.product (cell.sum cell))
  cell.sum ((Bound.input timeCap).product ((face.sum face).quotient width))

end CFDLean.Exec.FV.Contracts.APriori

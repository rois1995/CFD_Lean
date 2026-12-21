import CFDLean.Exec.FV.CartesianWeno

/-! Conservative samples used by the opt-in reconstructed invariant-domain update. -/

namespace CFDLean.Exec.FV.HighOrderSamples

variable {α : Type} [Scalar α] [∀ k, OfNat α k]

/-- The central Lobatto value of the quadratic with the given mean and endpoints. -/
def lobattoMiddle (mean left right : α) : α :=
  (6 * mean - left - right) / 4

/-- The conservative quadratic represented by the two actual traces and the mean.
The transverse evaluator already uses a zero-mean polynomial basis. -/
def lobattoPolynomial (mean left right : α) : CartesianWeno.Polynomial α :=
  #v[right - left, 3 * (left + right - 2 * mean), 0, 0]

variable [LT α] [DecidableLT α]

/-- One factor for all samples of a cell, including the interior quadrature nodes. -/
def scaleFactor (lo hi mean low high : α) : α :=
  let up := if hi < high then (hi - mean) / (high - mean) else 1
  let down := if low < lo then (mean - lo) / (mean - low) else 1
  Scalar.max 0 (Scalar.min 1 (Scalar.min up down))

def scaleSample (mean factor value : α) : α :=
  mean + factor * (value - mean)

end CFDLean.Exec.FV.HighOrderSamples

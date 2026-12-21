import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO

namespace CFDLean.Exec.FV.HighOrderSamples

variable {α : Type} [Scalar α] [∀ k, OfNat α k]

/-- The conservative quadratic represented by the two actual traces and the mean.
The transverse evaluator already uses a zero-mean polynomial basis. -/
def lobattoPolynomial (mean left right : α) : CartesianWeno.Polynomial α :=
  #v[right - left, 3 * (left + right - 2 * mean), 0, 0]

/-- The diagnostic polynomial reproduces the selected pair and its derived interior value. -/
theorem lobattoPolynomial_samples (mean left right : ℝ) :
    let polynomial := lobattoPolynomial mean left right
    CartesianWeno.evaluate mean polynomial (-1 / 2) = left ∧
      CartesianWeno.evaluate mean polynomial 0 = lobattoMiddle mean left right ∧
      CartesianWeno.evaluate mean polynomial (1 / 2) = right := by
  dsimp only
  constructor
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial]
    ring
  constructor
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial, lobattoMiddle]
    ring
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial]
    ring

/-- A mean-reproducing MUSCL pair gives the affine specialization of the same polynomial. -/
theorem lobattoPolynomial_of_midpoint (mean left right : ℝ)
    (h : (left + right) / 2 = mean) (x : ℝ) :
    CartesianWeno.evaluate mean (lobattoPolynomial mean left right) x =
      mean + (right - left) * x := by
  have curvature : left + right - 2 * mean = 0 := by linarith
  simp [CartesianWeno.evaluate, lobattoPolynomial, curvature]

/-- With the mean fixed, the endpoint evidence determines both quadratic coefficients. -/
theorem lobattoPolynomial_coefficients (mean left right : ℝ)
    (p : CartesianWeno.Polynomial ℝ) (cubic : p[2] = 0) (quartic : p[3] = 0)
    (hl : CartesianWeno.evaluate mean p (-1 / 2) = left)
    (hr : CartesianWeno.evaluate mean p (1 / 2) = right) :
    p[0] = right - left ∧ p[1] = 3 * (left + right - 2 * mean) := by
  simp [CartesianWeno.evaluate, CartesianWeno.square, cubic, quartic] at hl hr
  constructor <;> linarith

end CFDLean.Exec.FV.HighOrderSamples

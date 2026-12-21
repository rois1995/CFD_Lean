import CFDLean.Exec.FV.CartesianWeno
import CFDLean.Exec.RealScalar

namespace CFDLean.Exec.FV.CartesianWeno

variable {α : Type} [Scalar α] [∀ k, OfNat α k]

def archivedTransverse (epsilon : α) (u : GradedWeno.Stencil α) : Polynomial α :=
  let l₂ := u.farLeft - u.center
  let l := u.left - u.center
  let r := u.right - u.center
  let r₂ := u.farRight - u.center
  let opt : Polynomial α := #v[
    5 * (l₂ - r₂) / 48 + 17 * (r - l) / 24,
    3 * (l + r) / 4 - (l₂ + r₂) / 16,
    (r₂ - l₂) / 12 + (l - r) / 6,
    (l₂ + r₂) / 24 - (l + r) / 6]
  let left : Polynomial α := #v[l₂ / 2 - 2 * l, l₂ / 2 - l, 0, 0]
  let middle : Polynomial α := #v[(r - l) / 2, (l + r) / 2, 0, 0]
  let right : Polynomial α := #v[2 * r - r₂ / 2, r₂ / 2 - r, 0, 0]
  let central : Polynomial α := _root_.Vector.ofFn fun k => 2 * opt[k] - (left[k] + middle[k] + right[k]) / 3
  let a := epsilon + smoothness central
  let b := epsilon + smoothness left
  let c := epsilon + smoothness middle
  let d := epsilon + smoothness right
  let smallest := Scalar.min a (Scalar.min b (Scalar.min c d))
  -- Divide by the smallest denominator first to avoid squaring tiny denominators.
  let wa := 3 * square (smallest / a)
  let wb := square (smallest / b)
  let wc := square (smallest / c)
  let wd := square (smallest / d)
  let total := wa + wb + wc + wd
  _root_.Vector.ofFn fun k => (wa * central[k] + wb * left[k] + wc * middle[k] + wd * right[k]) / total

theorem transverse_eq_archived (epsilon : α) (u : GradedWeno.Stencil α) :
    transverse epsilon u = archivedTransverse epsilon u := rfl

example (epsilon : ℝ) (u : GradedWeno.Stencil ℝ) :
    transverse epsilon u = archivedTransverse epsilon u := transverse_eq_archived epsilon u

example (epsilon : Float) (u : GradedWeno.Stencil Float) :
    transverse epsilon u = archivedTransverse epsilon u := transverse_eq_archived epsilon u

end CFDLean.Exec.FV.CartesianWeno

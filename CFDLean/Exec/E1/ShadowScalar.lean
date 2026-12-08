import CFDLean.Exec.E1.IntervalLimiter

namespace CFDLean.Exec.E1.Shadow

open CFDLean.Exec
open CFDLean.Exec.E1.Interval

def grid (p : Nat) : ℚ := 2 ^ p

def decodePoint (p : Nat) (k : ℤ) : ℚ := (k : ℚ) / grid p

def floorPoint (p : Nat) (x : ℚ) : ℤ := ⌊x * grid p⌋

theorem floorPoint_bounds (p : Nat) (x : ℚ) :
    decodePoint p (floorPoint p x) ≤ x ∧ x < decodePoint p (floorPoint p x + 1) := by
  have positive : 0 < grid p := by unfold grid; positivity
  constructor
  · exact (div_le_iff₀ positive).mpr (Int.floor_le _)
  · apply (lt_div_iff₀ positive).mpr
    simpa only [floorPoint, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (x * grid p)

theorem floorPoint_decode (p : Nat) (k : ℤ) : floorPoint p (decodePoint p k) = k := by
  have positive : 0 < grid p := by unfold grid; positivity
  simp [floorPoint, decodePoint, div_mul_cancel₀ _ positive.ne']

structure Point (p : Nat) where
  index : ℤ
  box : Interval.Dyadic
  contains : box.lo ≤ decodePoint p index ∧ decodePoint p index ≤ box.hi

abbrev Operand (p : Nat) := Except Interval.Failure (Point p)

private def attach {p : Nat} (index : ℤ) (box : Interval.Dyadic) : Operand p :=
  if h : box.lo ≤ decodePoint p index ∧ decodePoint p index ≤ box.hi then
    .ok ⟨index, box, h⟩
  else .error .invalidParameters

def fromPoint (p : Nat) (index : ℤ) : Operand p := do
  let value := decodePoint p index
  attach index (← Interval.round p value value)

def constant (p : Nat) (value : ℚ) : Operand p := do
  attach (floorPoint p value) (← Interval.round p value value)

private def unary {p : Nat} (exact : ℚ → ℚ) (enclose : Interval.Dyadic → Interval.Result)
    (x : Operand p) : Operand p := do
  let point ← x
  let box ← enclose point.box
  attach (floorPoint p (exact (decodePoint p point.index))) box

private def binary {p : Nat} (exact : ℚ → ℚ → ℚ)
    (enclose : Interval.Dyadic → Interval.Dyadic → Interval.Result)
    (x y : Operand p) : Operand p := do
  let left ← x
  let right ← y
  let box ← enclose left.box right.box
  attach (floorPoint p (exact (decodePoint p left.index) (decodePoint p right.index))) box

instance {p : Nat} : Scalar (Operand p) where
  toAdd := ⟨binary (· + ·) (Interval.add p)⟩
  toSub := ⟨binary (· - ·) (Interval.sub p)⟩
  toMul := ⟨binary (· * ·) (Interval.mul p)⟩
  toDiv := ⟨binary (· / ·) (Interval.div p)⟩
  toNeg := ⟨unary Neg.neg (Interval.neg p)⟩
  zero := constant p 0
  abs := unary abs (Interval.absolute p)
  max := binary max (Interval.maximum p)
  two := constant p 2
  half := constant p (1/2)
  third := constant p (1/3)
  twoThirds := constant p (2/3)
  quarter := constant p (1/4)
  threeQuarters := constant p (3/4)

private def enclosure {p : Nat} (x : Operand p) : Interval.Eval p :=
  ⟨x.map Point.box⟩

instance {p : Nat} : ScalarSign (Operand p) where
  isPos x := ScalarSign.isPos (enclosure x)

def checkedSign {p : Nat} (x : Operand p) : Except Interval.Failure Bool := do
  Interval.auditSign (enclosure x)
  return ScalarSign.isPos x

theorem checkedSign_agrees {p : Nat} {point : Point p} {v : ℝ} {decision : Bool}
    (contains : point.box.Contains v) (accepted : checkedSign (.ok point) = .ok decision) :
    decision = ScalarSign.isPos v := by
  unfold checkedSign at accepted
  cases h : Interval.auditSign (enclosure (.ok point)) with
  | error e => simp [h, bind, Except.bind] at accepted
  | ok u =>
    have same := Interval.auditSign_agrees
      (x := enclosure (.ok point)) (a := v) contains (by cases u; exact h)
    simp only [h, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at accepted
    exact accepted.symm.trans same

end CFDLean.Exec.E1.Shadow

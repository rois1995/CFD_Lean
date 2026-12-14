/-! Generic scalar arithmetic, periodic indices and array operations used by finite-volume kernels. -/
namespace CFDLean.Exec

/-- The arithmetic that the kernel uses. The SSP coefficients are fields so that the `ℝ` instance gives them as the
literals `1 / 2`, `1 / 3`, ... of the mathematical scheme. -/
class Scalar (α : Type) extends Add α, Sub α, Mul α, Div α, Neg α, Zero α where
  abs : α → α
  max : α → α → α
  two : α
  half : α
  third : α
  twoThirds : α
  quarter : α
  threeQuarters : α

-- The parent projections are instances of low priority. A type with its own arithmetic (`Float`, `ℝ`) keeps it:
-- `x / y` on `ℝ` is the Mathlib division also in a module that imports a `Scalar ℝ` instance.
attribute [instance 10] Scalar.toAdd Scalar.toSub Scalar.toMul Scalar.toDiv Scalar.toNeg Scalar.toZero

namespace Scalar

variable {α : Type} [Scalar α]

/-- Burgers flux `u² / 2`. -/
def burgersFlux (u : α) : α := u * u / two

/-- Rusanov (local Lax-Friedrichs) numerical flux. -/
def rusanov (uL uR : α) : α :=
  (burgersFlux uL + burgersFlux uR) / two - Scalar.max (abs uL) (abs uR) / two * (uR - uL)

end Scalar

open Scalar

variable {α : Type} [Scalar α]

theorem succ_mod_lt {n : Nat} (i : Fin n) : (i.val + 1) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)

theorem pred_mod_lt {n : Nat} (i : Fin n) : (i.val + n - 1) % n < n :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)

/-- Entrywise `a * x[i] + b * y[i]`. The result has size `min x.size y.size` (extra entries are dropped). -/
def axpby (a : α) (x : Array α) (b : α) (y : Array α) : Array α :=
  Array.zipWith (fun p q => a * p + b * q) x y

/-- `n` steps of `step` (tail recursive; same recursion as `Nat.iterate`). -/
def run {β : Type} (step : β → β) : Nat → β → β
  | 0, u => u
  | n + 1, u => run step n (step u)

/-- Sum of the entries. -/
def sumArray (u : Array α) : α := u.sum

/-- Largest entry (`0` for the empty array). -/
def maxArray (u : Array α) : α :=
  if h : 0 < u.size then u.foldl Scalar.max u[0] else 0

/-- Smallest entry (`0` for the empty array), via `min a b = -max (-a) (-b)`. -/
def minArray (u : Array α) : α :=
  if h : 0 < u.size then u.foldl (fun a b => -Scalar.max (-a) (-b)) u[0] else 0

/-- Periodic total variation `Σ |u[(i+1) % n] - u[i]|`. -/
def totalVariationArray (u : Array α) : α :=
  (Array.ofFn fun i : Fin u.size => abs ((u[(i.val + 1) % u.size]'(succ_mod_lt i)) - u[i])).sum

instance : Scalar Float where
  zero := 0
  abs := Float.abs
  max a b := if a ≤ b then b else a
  two := 2
  half := 0.5
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 0.25
  threeQuarters := 0.75

end CFDLean.Exec

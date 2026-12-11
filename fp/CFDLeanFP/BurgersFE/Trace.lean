import CFDLean.Exec.E1.Binary64
import CFDLean.Exec.FV.Instances.BurgersPeriodic

namespace CFDLeanFP.BurgersFE
open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility

/-- Proof-only instrumentation of the same scalar operations used by the FE kernel. -/
structure Seen where
  word : Float
  finite : Bool

def Seen.input (w : Float) : Seen := ⟨w, w.isFinite⟩

def Seen.unary (f : Float → Float) (a : Seen) : Seen :=
  let v := f a.word
  ⟨v, a.finite && v.isFinite⟩

def Seen.binary (f : Float → Float → Float) (a b : Seen) : Seen :=
  let v := f a.word b.word
  ⟨v, a.finite && b.finite && v.isFinite⟩

instance : Scalar Seen where
  add := Seen.binary (·+·)
  sub := Seen.binary (·-·)
  mul := Seen.binary (·*·)
  div := Seen.binary (·/·)
  neg := Seen.unary (-·)
  abs := Seen.unary Float.abs
  max := Seen.binary Scalar.max
  zero := Seen.input 0
  two := Seen.input Scalar.two
  half := Seen.input Scalar.half
  third := Seen.input Scalar.third
  twoThirds := Seen.input Scalar.twoThirds
  quarter := Seen.input Scalar.quarter
  threeQuarters := Seen.input Scalar.threeQuarters

def Seen.value (a : Seen) : Option Rat := if a.finite then E1.value a.word else none

theorem Seen.value_iff {a : Seen} {q : Rat} : a.value = some q ↔ a.finite = true ∧ E1.value a.word = some q := by
  cases h : a.finite <;> simp [Seen.value, h]

theorem Seen.value_input (w : Float) : (Seen.input w).value = E1.value w := by
  cases h : E1.value w with
  | none => simp [Seen.input, Seen.value, h]
  | some q =>
    have finite : w.isFinite = true := by rw [← E1.value_isSome, h]; rfl
    simp [Seen.input, Seen.value, finite, h]

theorem binary_value (f : Float → Float → Float) {x y : Seen} (hx : x.finite = true) (hy : y.finite = true) :
    (Seen.binary f x y).value = E1.value (f x.word y.word) := by
  simpa only [Seen.binary, hx, hy, Bool.true_and, Seen.input] using Seen.value_input (f x.word y.word)

theorem unary_value (f : Float → Float) {x : Seen} (hx : x.finite = true) :
    (Seen.unary f x).value = E1.value (f x.word) := by
  simpa only [Seen.unary, hx, Bool.true_and, Seen.input] using Seen.value_input (f x.word)

theorem seen_shared_step {n : Nat} (width dt : Float) (u : Fin n → Float) :
    (uniformBurgersFirstOrder (.input width) (.input dt) (Array.ofFn fun i => Seen.input (u i))).map Seen.word =
      uniformBurgersFirstOrder width dt (Array.ofFn u) := by
  let tracked := Array.ofFn fun i => Seen.input (u i)
  let original := Array.ofFn u
  change (uniformBurgersFirstOrder (.input width) (.input dt) tracked).map Seen.word =
    uniformBurgersFirstOrder width dt original
  apply Array.ext (by simp [uniformBurgersFirstOrder, tracked, original])
  intro i hi hj
  have ht : i < tracked.size := by
    simpa [uniformBurgersFirstOrder] using hi
  have ho : i < original.size := by
    simpa [uniformBurgersFirstOrder] using hj
  have trackedCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply (.input width) (.input dt)
    tracked ⟨i, ht⟩
  have originalCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply width dt original ⟨i, ho⟩
  change (uniformBurgersFirstOrder (.input width) (.input dt) tracked)[i]'(by simpa using hi) = _ at trackedCell
  change (uniformBurgersFirstOrder width dt original)[i]'hj = _ at originalCell
  rw [Array.getElem_map, trackedCell, originalCell]
  simp only [tracked, original, Fin.getElem_fin, nextIdx, prevIdx, Array.getElem_ofFn, Array.size_ofFn]
  rfl

end CFDLeanFP.BurgersFE

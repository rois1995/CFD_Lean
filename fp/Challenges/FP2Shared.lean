import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.FV.Contracts.DyadicEvidence

/-! Independent statements of the FP2 successors over the shared periodic kernel.
Close the definitions of the instrumented arithmetic in the comparator. -/
set_option warningAsError false

namespace CFDLeanFP.BurgersFE
open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility CFDLean.Exec.FV.Contracts.APriori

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

theorem shared_fe_reference {n : Nat} [NeZero n] (dx dt : ℝ) (u : Fin n → ℝ) :
    uniformBurgersFirstOrder dx dt (Array.ofFn u) =
      Array.ofFn (CFDLean.Burgers.Rusanov.eulerStep (CFDLean.Exec.finGrid n) dx dt u) := sorry

theorem shared_local_words {n : Nat} (width dt : Float) (initial : Fin n → Float) :
    let old := Array.ofFn initial
    let tracked := Array.ofFn fun i => Seen.input (initial i)
    let indexed {α : Type} [Scalar α] (dx t : α) (a : Array α) :=
      FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin a.size => dx) 0 legacyBurgers
        (FV.scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 t (fun i => a[i]'i.isLt)
    (uniformBurgersFirstOrder (Seen.input width) (Seen.input dt) tracked).map Seen.word = uniformBurgersFirstOrder width dt old ∧
      (indexed (Seen.input width) (Seen.input dt) tracked).map Seen.word = indexed width dt old := sorry

theorem shared_local_finite {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn fun i => Seen.input (initial i)
    let fe := uniformBurgersFirstOrder (Seen.input width) (Seen.input dt) old
    let indexed := FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin old.size => Seen.input width)
      0 legacyBurgers (FV.scalarComponents Seen) FV.firstOrder (fun i => #[i]) Scalar.half 0 (Seen.input dt)
      (fun i => old[i]'i.isLt)
    ∀ i : Fin n, (fe[i.val]?.map Seen.finite) = some true ∧ (indexed[i.val]?.map Seen.finite) = some true := sorry

theorem shared_local_defect {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn initial
    let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
    let observed : Array Float := FV1DDriver.observedStep (M := Id) FV1D.TimeIntegrator.forwardEuler (fun _ _ => ())
      (physics.fe dt) physics.blend old
    let exactState := uniformBurgersFirstOrder (d : ℝ) (t : ℝ) (Array.ofFn fun i => (q i : ℝ))
    ∀ i : Fin n, ∃ word : ℚ, ∃ ideal : ℝ, observed[i.val]?.bind E1.value = some word ∧
      exactState[i.val]? = some ideal ∧ |(word : ℝ) - ideal| ≤ ((forwardEuler B d T).error : ℝ) := sorry

end CFDLeanFP.BurgersFE

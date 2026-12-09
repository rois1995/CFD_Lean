import CFDLean.Exec.FV.TimeCompatibility

namespace FV1DDriver

open CFDLean.Exec CFDLean.Exec.FV1D

/-- The legacy driver labels only FE inputs, in their visit order.
SSPRK3 visits tableau registers 0, 1 and 3, which carry legacy labels 1, 2 and 3. -/
def observedStep {M : Type → Type} [Monad M] {α X : Type} [Scalar α]
    (method : TimeIntegrator) (observe : Nat → X → M Unit) (fe : X → X)
    (blend : α → X → α → X → X) (u : X) : M X :=
  let tableau := match method with
    | .forwardEuler => FV.feTableau (α := α)
    | .ssprk2 => FV.ssprk2Tableau (@Zero.zero α Scalar.toZero)
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero α Scalar.toZero)
  FV.runTableau tableau (T := Unit) (fun _ _ _ => ())
    (fun label _ _ v => do
      let ordinal := match method with
        | .ssprk3 => if label.val = 3 then 3 else label.val + 1
        | _ => label.val + 1
      observe ordinal v
      pure (fe v))
    (fun _ a l b r => pure (blend a l b r)) () () u

open Scalar

theorem observedStep_eq_legacy {M : Type → Type} [Monad M] [LawfulMonad M] {α X : Type} [Scalar α]
    (method : TimeIntegrator) (observe : Nat → X → M Unit) (fe : X → X)
    (blend : α → X → α → X → X) (u : X) :
    observedStep method observe fe blend u = (do
      observe 1 u
      match method with
      | .forwardEuler => pure (fe u)
      | .ssprk2 =>
        let first := fe u
        observe 2 first
        pure (blend half u half (fe first))
      | .ssprk3 =>
        let first := fe u
        observe 2 first
        let second := blend threeQuarters u quarter (fe first)
        observe 3 second
        pure (blend third u twoThirds (fe second))) := by
  cases method <;>
    simp [observedStep, FV.runTableau, FV.runTableau.evaluate, FV.feTableau, FV.ssprk2Tableau,
      FV.ssprk3Tableau, Fin.cases, Fin.induction, Fin.induction.go] <;> rfl

theorem observedStep_pure {α X : Type} [Scalar α] (method : TimeIntegrator) (fe : X → X)
    (blend : α → X → α → X → X) (u : X) :
    observedStep (M := Id) method (fun _ _ => ()) fe blend u =
      FV1D.Compatibility.runLegacySchedule method fe blend u := by
  cases method <;> rfl

/-- Prepare the periodic widths used by WENO before the tableau evaluates any stage. -/
def stageMesh {α : Type} (r : ReconstructionOption α) (mesh : MeshOption α) (n : Nat) : MeshOption α :=
  match r with
  | .wenoJS5 _ => .explicit (mesh.toWidths n)
  | _ => mesh

theorem eulerStages_eq (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (γ : Float) (sqrt : Float → Float) (valid : EulerState Float → Bool)
    (dt : Float) (u : Array (EulerState Float)) :
    observedStep (M := Id) s (fun _ _ => ()) (eulerForwardEuler r mesh γ sqrt valid dt)
      eulerBlend u = eulerStep r s mesh γ sqrt valid dt u := by
  cases s <;> rfl

theorem burgersStages_eq (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (dt : Float) (u : Array Float) :
    observedStep (M := Id) s (fun _ _ => ()) (burgersStep r .forwardEuler (stageMesh r mesh u.size) dt)
      axpby u = burgersStep r s mesh dt u := by
  cases r <;> cases s <;> cases mesh <;> rfl

end FV1DDriver

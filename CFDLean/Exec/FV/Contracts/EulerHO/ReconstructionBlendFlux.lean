import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget

/-! A paired entropy transfer uses the same oriented face and factor as the conserved transfer. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open E1.Interval
open Mesh2D (Area Values)

private abbrev ExactState := CartesianEuler.State ℚ

private def enclose (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

def reconstructionDirectCharge (p terms : Nat) (gamma : ℚ) (area : Area ℚ)
    (owner transfer : ExactState) : Eval p :=
  if zeroDirect gamma area owner transfer then 0
  else evaluateEntropyPair p terms gamma owner transfer -
    enclose p ((gamma - 1) * Mesh2D.Euler.normalMomentum owner.get area)

theorem reconstructionDirectCharge_sound (p terms : Nat) (gamma : ℚ) (area : Area ℚ)
    (owner transfer : ExactState) (valid : admissibleQ gamma owner.get = true) :
    (reconstructionDirectCharge p terms gamma area owner transfer).Fits
      (boundaryEntropy gamma (EulerFace.castArea area) (EulerFace.castState owner.get)
        (EulerFace.castState transfer.get)) := by
  unfold reconstructionDirectCharge
  split
  · rw [zeroDirect_sound gamma area owner transfer ‹_›]
    change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
    simpa only [Rat.cast_zero] using Eval.fitsConstant p 0
  · have admitted := admissibleQ_real valid
    unfold boundaryEntropy
    rw [entropyPotential_eq _ _ _ admitted.1.ne' admitted.2.ne']
    have pair := evaluateEntropyPair_sound p terms gamma owner transfer
    have potential := Eval.fitsConstant p ((gamma - 1) * Mesh2D.Euler.normalMomentum owner.get area)
    have cast : (((gamma - 1) * Mesh2D.Euler.normalMomentum owner.get area : ℚ) : ℝ) =
        ((gamma : ℝ) - 1) * Mesh2D.Euler.normalMomentum (EulerFace.castState owner.get)
          (EulerFace.castArea area) := by
      simp [Mesh2D.Euler.normalMomentum, EulerFace.castState, EulerFace.castArea]
    rw [cast] at potential
    exact Eval.fitsSub pair potential

inductive ReconstructionEntropyNode where
  | paired (data : NodalEntropyData)
  | direct (area : Area ℚ) (weight : ℚ) (transfer : ExactState)

def ReconstructionEntropyNode.isDirect : ReconstructionEntropyNode → Bool
  | .direct .. => true
  | .paired .. => false

def ReconstructionEntropyNode.zeroEntropy (gamma : ℚ) (mean : ExactState) :
    ReconstructionEntropyNode → Bool
  | .paired data => normalizedZeroEntropy gamma data.left && normalizedZeroEntropy gamma data.right
  | .direct area _ transfer => zeroDirect gamma area mean transfer

private def ReconstructionEntropyNode.evaluate (p terms : Nat) (gamma : ℚ) (mean : ExactState) :
    ReconstructionEntropyNode → Eval p
  | .paired data => data.flux p terms gamma
  | .direct area weight transfer =>
    enclose p weight * reconstructionDirectCharge p terms gamma area mean transfer

def reconstructionInteriorData {n q : Nat} {E : Type}
    (face : IntegratedFace n q (InteriorNode E)) : Except FaceFailure (Values ReconstructionEntropyNode q) :=
  (interiorData face).map (·.map .paired)

def reconstructionExteriorData {n q : Nat} {E : Type} (gamma : Float)
    (face : IntegratedFace n q (BoundaryNode E)) : Except FaceFailure (Values ReconstructionEntropyNode q) := do
  let area ← exactArea face.geometry.area
  Vector.ofFnM fun j : Fin q => do
    let node := face.nodes[j]
    let weight := face.geometry.weights[j]
    let realized := node.realized
    match boundaryTransfer gamma face.geometry.area node.owner realized.coefficient realized.resolved with
    | .exterior exterior => return .paired (← decodeNode area weight realized.coefficient node.owner exterior)
    | .prescribed transfer =>
      return .direct area (← exactWord weight) (CartesianEuler.pack (← exactState transfer))

def reconstructionPairedFlux {q : Nat} (p terms : Nat) (gamma : ℚ) (area : Area ℚ)
    (anchor transfer : ExactState) (nodes : Values ReconstructionEntropyNode q) : Eval p :=
  if nodes.toArray.all ReconstructionEntropyNode.isDirect then
    reconstructionDirectCharge p terms gamma area anchor transfer
  else
    nodes.toArray.foldl (fun total data => total + data.evaluate p terms gamma anchor) 0

def interpolateEntropyFlux {p : Nat} (factor : ℚ) (low high : Eval p) : Eval p :=
  if factor == 0 then low
  else if factor == 1 then high
  else enclose p (1 - factor) * low + enclose p factor * high

theorem interpolateEntropyFlux_sound {p : Nat} (factor : ℚ) {low high : Eval p} {l h : ℝ}
    (hl : low.Fits l) (hh : high.Fits h) :
    (interpolateEntropyFlux factor low high).Fits ((1 - (factor : ℝ)) * l + (factor : ℝ) * h) := by
  unfold interpolateEntropyFlux
  split
  · rename_i hzero
    have hz : factor = 0 := beq_iff_eq.mp hzero
    simpa [hz] using hl
  · split
    · rename_i hone
      have ho : factor = 1 := beq_iff_eq.mp hone
      simpa [ho] using hh
    · have hleft := Eval.fitsConstant p (1 - factor)
      rw [Rat.cast_sub, Rat.cast_one] at hleft
      exact Eval.fitsAdd (Eval.fitsMul hleft hl) (Eval.fitsMul (Eval.fitsConstant p factor) hh)

end CFDLean.Exec.FV.Contracts.EulerHO

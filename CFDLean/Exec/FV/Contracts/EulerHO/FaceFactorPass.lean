import CFDLean.Exec.FV.Contracts.EulerHO.CorrectionSearch
import CFDLean.Exec.FV.Indexed2D

/-! Attempt the full high-order update, then follow the common oriented scatter order. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Mesh2D (Values)

structure FaceFactors (ni nb : Nat) where
  interior : Values ℚ ni
  boundary : Values ℚ nb

def FaceFactors.get {ni nb : Nat} (factors : FaceFactors ni nb) : Indexed2D.Face ni nb → ℚ
  | .inl f => factors.interior[f]
  | .inr f => factors.boundary[f]

private def FaceFactors.set {ni nb : Nat} (factors : FaceFactors ni nb) (factor : ℚ) :
    Indexed2D.Face ni nb → FaceFactors ni nb
  | .inl f => { factors with interior := factors.interior.set f factor }
  | .inr f => { factors with boundary := factors.boundary.set f factor }

private def FaceFactors.uniform (ni nb : Nat) (value : ℚ) : FaceFactors ni nb :=
  ⟨Vector.replicate ni value, Vector.replicate nb value⟩

structure FaceFactorProbe (ni nb : Nat) (Failure : Type) where
  face : Indexed2D.Face ni nb
  trials : Array (FactorTrial Failure)

structure FaceFactorSelection (ni nb : Nat) (Failure Receipt : Type) where
  factors : FaceFactors ni nb
  highFailure : Option Failure
  probes : Array (FaceFactorProbe ni nb Failure)
  full : Receipt

/-- Per-face probes see the complete tentative update on the incident cells.
After the pass the same scatter implementation checks all cells again. -/
def faceFactorPass {ni nb : Nat} {Failure Receipt : Type}
    (check : FaceFactors ni nb → Except Failure Receipt)
    (checkCellPair : FaceFactors ni nb → Indexed2D.Face ni nb → Except Failure Unit)
    (checkLow : Except Failure Unit) : Except Failure (FaceFactorSelection ni nb Failure Receipt) := do
  let _ ← checkLow
  let high := FaceFactors.uniform ni nb 1
  let failure ← match check high with
    | .ok bound => return ⟨high, none, #[], bound⟩
    | .error problem => pure problem
  let mut factors := FaceFactors.uniform ni nb 0
  let _ ← check factors
  let mut probes := #[]
  let faces := ((List.finRange ni).map Sum.inl) ++ ((List.finRange nb).map Sum.inr)
  for face in faces do
    let attempt (factor : ℚ) :=
      checkCellPair (factors.set factor face) face
    let (selected, trials) := selectFactor attempt ()
    factors := factors.set selected.value face
    probes := probes.push ⟨face, trials⟩
  let bound ← check factors
  return ⟨factors, some failure, probes, bound⟩

end CFDLean.Exec.FV.Contracts.EulerHO

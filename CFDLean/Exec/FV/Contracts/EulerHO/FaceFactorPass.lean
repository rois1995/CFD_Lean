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

def FaceFactors.uniform (ni nb : Nat) (value : ℚ) : FaceFactors ni nb :=
  ⟨Vector.replicate ni value, Vector.replicate nb value⟩

structure FaceFactorProbe (ni nb : Nat) (Failure : Type) where
  face : Indexed2D.Face ni nb
  trials : Array (FactorTrial Failure)

structure FaceFactorSelection (ni nb : Nat) (Failure Receipt : Type) where
  factors : FaceFactors ni nb
  highFailure : Option Failure
  probes : Array (FaceFactorProbe ni nb Failure)
  full : Receipt

structure ObservedFaceFactors (ni nb : Nat) (Failure Receipt Observation : Type) where
  choice : FaceFactorSelection ni nb Failure Receipt
  whole : Observation
  localObservations : Array (Array Observation)

/-- Per-face probes see the complete tentative update on the incident cells.
After the pass the same scatter implementation checks all cells again. -/
def faceFactorPassObserving {ni nb : Nat} {Fatal Failure Receipt Observation : Type}
    (check : FaceFactors ni nb → Except Fatal (Except Failure Receipt × Observation))
    (checkCellPair : FaceFactors ni nb → Indexed2D.Face ni nb →
      Except Fatal (Except Failure Unit × Observation))
    (checkLow : Except Fatal Unit) (failedBound : Failure → Fatal) :
    Except Fatal (ObservedFaceFactors ni nb Failure Receipt Observation) := do
  checkLow
  let high := FaceFactors.uniform ni nb 1
  let (whole, wholeObservation) ← check high
  let failure ← match whole with
    | .ok bound => return ⟨⟨high, none, #[], bound⟩, wholeObservation, #[]⟩
    | .error problem => pure problem
  let mut factors := FaceFactors.uniform ni nb 0
  let (baseline, _) ← check factors
  let _ ← baseline.mapError failedBound
  let mut probes := #[]
  let mut localObservations := #[]
  let faces := ((List.finRange ni).map Sum.inl) ++ ((List.finRange nb).map Sum.inr)
  for face in faces do
    let attempt factor := checkCellPair (factors.set factor face) face
    let (selected, trials) ← selectFactorObserving attempt (Receipt := fun _ => Unit) ()
    factors := factors.set selected.value face
    probes := probes.push ⟨face, trials.map Prod.fst⟩
    localObservations := localObservations.push (trials.map Prod.snd)
  let (bound, _) ← check factors
  return ⟨⟨factors, some failure, probes, ← bound.mapError failedBound⟩, wholeObservation,
    localObservations⟩

def faceFactorPass {ni nb : Nat} {Failure Receipt : Type}
    (check : FaceFactors ni nb → Except Failure Receipt)
    (checkCellPair : FaceFactors ni nb → Indexed2D.Face ni nb → Except Failure Unit)
    (checkLow : Except Failure Unit) : Except Failure (FaceFactorSelection ni nb Failure Receipt) :=
  ObservedFaceFactors.choice <$> faceFactorPassObserving
    (fun factors => pure (check factors, ()))
    (fun factors face => pure (checkCellPair factors face, ())) checkLow id

end CFDLean.Exec.FV.Contracts.EulerHO

import CFDLean.Exec.FV.Contracts.EulerHO.FaceFactorPass
import CFDLean.Exec.FV.Contracts.EulerHO.BlendCellCheck

/-! A common dyadic face factor selects the applied ordered transfer. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary

private def mixedTransfer (factor : ℚ) (low high : NativeState) : NativeState :=
  if factor == 1 then high
  else if factor == 0 then low
  else
    let theta := physicalFloat factor
    Vector.zipWith (fun l h => HighOrderSamples.scaleSample l theta h) low high

def blendTransfers {c : PhysicalConfig} (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (low high : BlendTransfers c Float) : BlendTransfers c Float :=
  ⟨Vector.ofFn fun f => mixedTransfer (factors.get (.inl f)) low.inside[f] high.inside[f],
    Vector.ofFn fun f => mixedTransfer (factors.get (.inr f)) low.outside[f] high.outside[f]⟩

theorem blendTransfers_owner_neighbor_shared {c : PhysicalConfig}
    (factors : FaceFactors c.mesh.inside c.mesh.outside) (low high : BlendTransfers c Float)
    (face : Fin c.mesh.inside) :
    (blendTransfers factors low high).inside[face] =
      mixedTransfer (factors.get (.inl face)) low.inside[face] high.inside[face] := by
  simp [blendTransfers]

def chooseBlendTransfers (c : PhysicalConfig) (dt : Float) (u : Cells Float c.mesh.cells)
    (low high : BlendTransfers c Float) (checkLow : Except FaceFailure Unit) :
    Except FaceFailure (FaceFactorSelection c.mesh.inside c.mesh.outside FaceFailure (BlendTrial c)) := do
  let base ← prepareLocalBase c u low dt
  let locallyMixed (factors : FaceFactors c.mesh.inside c.mesh.outside) : BlendFace c → NativeState
    | .inl f => mixedTransfer (factors.get (.inl f)) low.inside[f] high.inside[f]
    | .inr f => mixedTransfer (factors.get (.inr f)) low.outside[f] high.outside[f]
  faceFactorPass (fun factors => checkBlendTrial c dt u low (blendTransfers factors low high))
    (fun factors => checkChangedCells base (locallyMixed factors)) checkLow

end CFDLean.Exec.FV.Contracts.EulerHO

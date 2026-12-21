import CFDLean.Exec.FV.Contracts.EulerHO.NativeFaceBlend
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendCheck
import CaseFile.Sha256

/-! Inspect the signed entropy of the complete tentative incident update. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary E1.Interval
open Mesh2D (Area Values)

private abbrev ExactState := CartesianEuler.State ℚ

structure ReconstructionEntropyFace (q : Nat) where
  low : Values ReconstructionEntropyNode q
  high : Values ReconstructionEntropyNode q
  lowTransfer : ExactState
  highTransfer : ExactState
  anchor : ExactState
  area : Area ℚ
  firstRegimeMismatch : Option Nat

private def allDirect {q : Nat} (nodes : Values ReconstructionEntropyNode q) : Bool :=
  nodes.toArray.all ReconstructionEntropyNode.isDirect

def ReconstructionEntropyFace.entropy {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma : ℚ) (p : Nat) (factor : ℚ) (applied : ExactState) : Eval p :=
  let terms := epoLogTerms p
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    reconstructionDirectCharge p terms gamma face.area face.anchor applied
  else
    interpolateEntropyFlux factor
      (reconstructionPairedFlux p terms gamma face.area face.anchor face.lowTransfer face.low)
      (reconstructionPairedFlux p terms gamma face.area face.anchor face.highTransfer face.high)

def ReconstructionEntropyFace.zeroAt {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState) : Bool :=
  let zero := fun nodes : Values ReconstructionEntropyNode q =>
    nodes.toArray.all (ReconstructionEntropyNode.zeroEntropy gamma face.anchor)
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    zeroDirect gamma face.area face.anchor applied
  else if factor == 0 then zero face.low
  else if factor == 1 then zero face.high
  else (allDirect face.low == allDirect face.high) && zero face.low && zero face.high

noncomputable def ReconstructionEntropyFace.value {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState) : ℝ :=
  if (factor == 0 && allDirect face.low) || (factor == 1 && allDirect face.high) ||
      (allDirect face.low && allDirect face.high) then
    boundaryEntropy gamma (EulerFace.castArea face.area) (EulerFace.castState face.anchor.get)
      (EulerFace.castState applied.get)
  else
    (1-(factor : ℝ)) * reconstructionPairedValue gamma face.area face.anchor face.lowTransfer face.low +
      (factor : ℝ) * reconstructionPairedValue gamma face.area face.anchor face.highTransfer face.high

theorem ReconstructionEntropyFace.entropy_sound {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma : ℚ) (p : Nat) (factor : ℚ) (applied : ExactState)
    (valid : admissibleQ gamma face.anchor.get = true) :
    (face.entropy gamma p factor applied).Fits (face.value gamma factor applied) := by
  unfold ReconstructionEntropyFace.entropy ReconstructionEntropyFace.value
  dsimp only
  split
  · exact reconstructionDirectCharge_sound p (epoLogTerms p) gamma face.area face.anchor applied valid
  · exact interpolateEntropyFlux_sound factor
      (reconstructionPairedFlux_sound p (epoLogTerms p) gamma face.area face.anchor face.lowTransfer face.low valid)
      (reconstructionPairedFlux_sound p (epoLogTerms p) gamma face.area face.anchor face.highTransfer face.high valid)

theorem ReconstructionEntropyFace.zeroAt_sound {q : Nat} (face : ReconstructionEntropyFace q)
    (gamma factor : ℚ) (applied : ExactState)
    (zero : face.zeroAt gamma factor applied = true) :
    face.value gamma factor applied = 0 := by
  by_cases f0 : factor = 0
  · subst factor
    by_cases direct : allDirect face.low = true
    · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
      exact zeroDirect_sound gamma face.area face.anchor applied zero
    · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
      exact reconstructionPairedValue_zero gamma face.area face.anchor face.lowTransfer face.low
        (by simpa using zero) (fun yes => False.elim (direct yes))
  · by_cases f1 : factor = 1
    · subst factor
      by_cases direct : allDirect face.high = true
      · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
        exact zeroDirect_sound gamma face.area face.anchor applied zero
      · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value, direct] at zero ⊢
        exact reconstructionPairedValue_zero gamma face.area face.anchor face.highTransfer face.high
          (by simpa using zero) (fun yes => False.elim (direct yes))
    · by_cases direct : allDirect face.low = true
      · by_cases right : allDirect face.high = true
        · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value,
            direct, right] at zero ⊢
          exact zeroDirect_sound gamma face.area face.anchor applied zero
        · simp [ReconstructionEntropyFace.zeroAt, f0, f1, direct, right] at zero
      · by_cases right : allDirect face.high = true
        · simp [ReconstructionEntropyFace.zeroAt, f0, f1, direct, right] at zero
        · simp [ReconstructionEntropyFace.zeroAt, ReconstructionEntropyFace.value,
            f0, f1, direct, right] at zero ⊢
          rw [reconstructionPairedValue_zero gamma face.area face.anchor face.lowTransfer face.low
                (by simpa using zero.1) (fun yes => False.elim (direct yes)),
              reconstructionPairedValue_zero gamma face.area face.anchor face.highTransfer face.high
                (by simpa using zero.2) (fun yes => False.elim (right yes))]
          ring

structure ReconstructionTrialData (c : PhysicalConfig) (q n : Nat) where
  base : LocalBlendBase c
  high : BlendTransfers c Float
  interior : Values (ReconstructionEntropyFace q) c.mesh.inside
  exterior : Values (ReconstructionEntropyFace q) c.mesh.outside
  input : Values (ReconstructionBudgetInput n) c.mesh.cells

def ReconstructionTrialData.face {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) : BlendFace c → ReconstructionEntropyFace q
  | .inl id => data.interior[id]
  | .inr id => data.exterior[id]

def ReconstructionTrialData.transfer {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (face : BlendFace c) : NativeState :=
  match face with
  | .inl f => mixedTransfer (factors.get face) data.base.low.inside[f] data.high.inside[f]
  | .inr f => mixedTransfer (factors.get face) data.base.low.outside[f] data.high.outside[f]

def ReconstructionTrialData.checkCell {c : PhysicalConfig} {q n : Nat}
    (data : ReconstructionTrialData c q n) (factors : FaceFactors c.mesh.inside c.mesh.outside)
    (input : ReconstructionBudgetInput n) (cell : Fin c.mesh.cells) :
    Except FaceFailure ReconstructionCellCheck :=
  checkReconstructionBlendCell data.base input (data.transfer factors)
    (fun p f applied => (data.face f).entropy c.gammaExact p (factors.get f) applied)
    (fun f applied => (data.face f).zeroAt c.gammaExact (factors.get f) applied) cell

def rationalString (x : ℚ) : String := s!"{x.num}/{x.den}"

private def factorDigest {ni nb : Nat} (factors : FaceFactors ni nb) : String :=
  let values := factors.interior.toArray ++ factors.boundary.toArray
  CaseFile.Sha256.hash (toJson (values.map rationalString)).compress.toUTF8

def blendIntervalJson (precision : Option Nat) (box : Option E1.Interval.Dyadic)
    (identity : Option String := none) : Json :=
  match box with
  | none => .null
  | some box =>
    Json.mkObj [("lower", toJson (rationalString box.lo)), ("upper", toJson (rationalString box.hi)),
      ("precision_bits", toJson (if identity.isSome then none else precision)),
      ("identity_id", toJson identity),
      ("witness", toJson (if identity.isSome then "exact-identity" else "outward-interval"))]

private def cellRow (label cell : Nat) (row : ReconstructionCellCheck) : Json :=
  let witness := if row.reason == some "inadmissible-blended-update" then "admissibility-refusal"
    else if row.reason == some "interval-inconclusive-entropy-budget" then "interval-inconclusive"
    else if row.identity.isSome then "exact-identity" else "outward-interval"
  Json.mkObj [("cell", toJson cell), ("stage_label", toJson label),
    ("density", toJson (rationalString row.density)), ("pressure", toJson (rationalString row.pressure)),
    ("allowance", blendIntervalJson row.precision row.budget (row.identity.map fun _ => "constant-reconstruction")),
    ("unbudgeted_residual", blendIntervalJson row.precision row.unbudgeted row.identity),
    ("budget_residual", blendIntervalJson row.precision row.residual row.identity),
    ("witness", Json.mkObj [("kind", toJson witness), ("precision_bits", toJson row.precision),
      ("identity_id", toJson row.identity)]), ("reason", toJson row.reason)]

private def comparatorReceipt {ni nb : Nat} (label : Nat) (factors : FaceFactors ni nb)
    (kind : String) (rows representative location : Json) : Json :=
  let digest := if rows == .null then .null else toJson (CaseFile.Sha256.hash rows.compress.toUTF8)
  Json.mkObj [("kind", toJson kind), ("label", toJson label), ("factors_sha256", toJson (factorDigest factors)),
    ("cells_sha256", digest), ("representative", representative), ("location", location)]

private def inspectedCells {c : PhysicalConfig} (face : Option (BlendFace c)) : List (Fin c.mesh.cells) :=
  match face with
  | none => List.finRange c.mesh.cells
  | some (.inr f) => [c.mesh.native.boundary[f].1]
  | some (.inl f) =>
    let record := c.mesh.native.interior[f]
    if record.owner.val < record.neighbor.val then [record.owner, record.neighbor]
    else [record.neighbor, record.owner]

private def checkRegime {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (factors : FaceFactors c.mesh.inside c.mesh.outside) (face : Option (BlendFace c)) :
    Option (Fin c.mesh.outside × Nat) :=
  let candidates := match face with
    | none => List.finRange c.mesh.outside
    | some (.inl _) => []
    | some (.inr f) => [f]
  candidates.findSome? fun f =>
    let factor := factors.get (.inr f)
    if 0 < factor && factor < 1 then data.exterior[f].firstRegimeMismatch.map (f, ·)
    else none

def checkReconstructionTrial {c : PhysicalConfig} {q n : Nat} (data : ReconstructionTrialData c q n)
    (factors : FaceFactors c.mesh.inside c.mesh.outside) (label : Nat)
    (face : Option (BlendFace c)) :
    Except FaceFailure (Except FaceFailure (Array (Fin c.mesh.cells × ReconstructionCellCheck)) × Json) := do
  if let some (f, j) := checkRegime data factors face then
    let location := Json.mkObj [("face", toJson f.val), ("node", toJson j), ("patch", toJson (c.patch f).name)]
    return (.error { reason := "illegal-fractional-regime" },
      comparatorReceipt label factors "regime-refused" .null .null location)
  let mut checked := #[]
  let mut representative : Option (Fin c.mesh.cells × ReconstructionCellCheck) := none
  let mut firstFailure := none
  for i in inspectedCells (c := c) face do
    let row ← data.checkCell factors data.input[i] i
    checked := checked.push (i, row)
    let upper := fun (row : ReconstructionCellCheck) => row.residual.map (·.hi)
    if let some reason := row.reason then
      representative := some (i, row)
      firstFailure := some { reason, cell := some i.val }
      break
    if representative.all (fun (_, best) =>
        match upper best, upper row with
        | some a, some b => a < b
        | none, some _ => true
        | _, none => false) then
      representative := some (i, row)
  let some (id, best) := representative | throw { reason := "empty-reconstruction-trial" }
  let rows := .arr (checked.map fun (i, row) => cellRow label i.val row)
  let location := Json.mkObj [("cell", toJson id.val)]
  return ((firstFailure.elim (.ok checked) .error),
    comparatorReceipt label factors "cells-checked" rows (cellRow label id.val best) location)

end CFDLean.Exec.FV.Contracts.EulerHO

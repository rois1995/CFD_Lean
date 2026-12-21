import CFDLean.Exec.FV.Contracts.EulerHO.NativeReconstructionAllowance
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendFlux
import CFDLean.Exec.FV.Contracts.EulerHO.BlendCellCheck

/-! The native comparator reads all incident applied transfers at the checked cell. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary E1.Interval
open Mesh2D (Values)

structure ReconstructionCellCheck where
  output : NativeState
  density : ℚ
  pressure : ℚ
  precision : Option Nat
  budget : Option E1.Interval.Dyadic
  unbudgeted : Option E1.Interval.Dyadic
  residual : Option E1.Interval.Dyadic
  reason : Option String
  identity : Option String := none

private def interval (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

def reconstructionUnbudgeted (p : Nat) (gamma scale : ℚ)
    (before after : CartesianEuler.State ℚ) (outgoing : Eval p) : Eval p :=
  let terms := epoLogTerms p
  let increment := if before == after then 0 else
    stateEntropy p terms gamma after - stateEntropy p terms gamma before
  increment + interval p scale * outgoing

theorem reconstructionUnbudgeted_sound (p : Nat) (gamma scale : ℚ)
    (before after : CartesianEuler.State ℚ) (outgoing : Eval p) {flux : ℝ} (fit : outgoing.Fits flux) :
    (reconstructionUnbudgeted p gamma scale before after outgoing).Fits
      (Multidimensional.physicalEulerEntropy gamma (EulerFace.castState after.get) -
       Multidimensional.physicalEulerEntropy gamma (EulerFace.castState before.get) + (scale : ℝ)*flux) := by
  unfold reconstructionUnbudgeted
  apply Eval.fitsAdd _ (Eval.fitsMul (Eval.fitsConstant p scale) fit)
  split
  · have same : before = after := beq_iff_eq.mp ‹_›
    subst before
    rw [sub_self]
    change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
    simpa only [Rat.cast_zero] using Eval.fitsConstant p 0
  · exact Eval.fitsSub (stateEntropy_sound p (epoLogTerms p) gamma after)
      (stateEntropy_sound p (epoLogTerms p) gamma before)

private def resolveCellBounds (p : Nat) (budget unbudgeted : Eval p) :
    Option (E1.Interval.Dyadic × E1.Interval.Dyadic × E1.Interval.Dyadic) := do
  let a ← budget.result.toOption
  let r ← unbudgeted.result.toOption
  let b ← (unbudgeted - budget).result.toOption
  return (a, r, b)

/-- A certified low endpoint spends no reconstruction allowance. Any
nonzero incident proposal checks the actual FE words and the signed ledger. -/
def checkReconstructionBlendCell {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroEntropy : BlendFace c → CartesianEuler.State ℚ → Bool)
    (cell : Fin c.mesh.cells) (lowSeed : Option (Nat × E1.Interval.Dyadic)) :
    Except FaceFailure ReconstructionCellCheck := do
  let next := localBlendState base transfer cell
  let exact ← CartesianEuler.pack <$> exactState next
  let rho := exact[0]
  let pressure := Mesh2D.Euler.pressure c.gammaExact exact.get
  let row : ReconstructionCellCheck := ⟨next, rho, pressure, none, none, none, none, none, none⟩
  unless admissibleQ c.gammaExact exact.get && admissibleFloat c.gamma next do
    return { row with reason := some "inadmissible-blended-update" }
  let incident ← base.rows[cell].mapM fun (face, incoming) => do
    let transfer ← CartesianEuler.pack <$> exactState (transfer face)
    return (face, incoming, transfer)
  if exact == data.mean && data.samples == Vector.replicate n data.mean &&
      incident.all (fun (face, _, applied) => zeroEntropy face applied) then
    let .ok zero := round 160 0 0 | throw { reason := "interval-inconclusive-entropy-budget" }
    return { row with budget := some zero, unbudgeted := some zero, residual := some zero,
                      identity := some "same-entropy-record" }
  if let some (p, bound) := lowSeed then
    let .ok allowance := (data.evaluate c.gammaExact p).budget.result
      | throw { reason := "interval-inconclusive-entropy-budget" }
    let .ok budget := round p (max 0 allowance.lo) allowance.hi
      | throw { reason := "interval-inconclusive-entropy-budget" }
    let comparison := ((⟨.ok bound⟩ : Eval p) - ⟨.ok budget⟩).result.toOption
    return { row with
      precision := some p, budget := some budget, unbudgeted := some bound, residual := comparison }
  let inconclusive := { row with reason := some "interval-inconclusive-entropy-budget" }
  let mut last := inconclusive
  for p in [160, 320, 640, 1024] do
    let outgoing := incident.foldl (fun (total : Eval p) (face, incoming, transfer) =>
      let charge := entropy p face transfer
      if incoming then total - charge else total + charge) 0
    let unbudgeted := reconstructionUnbudgeted p c.gammaExact (base.step / c.mesh.exact.volume[cell])
      data.mean exact outgoing
    let budget := (data.evaluate c.gammaExact p).budget
    let some (a, r, b) := resolveCellBounds p budget unbudgeted
      | do
        last := { inconclusive with precision := some p }
        continue
    let current := { row with precision := some p, budget := some a, unbudgeted := some r, residual := some b }
    if b.hi ≤ 0 then return current
    if 0 < b.lo then return { current with reason := some "entropy-budget-exceeded" }
    last := { current with reason := inconclusive.reason }
  return last

end CFDLean.Exec.FV.Contracts.EulerHO

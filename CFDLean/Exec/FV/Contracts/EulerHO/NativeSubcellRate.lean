import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage

/-! Exact decoded CFL for the actual external and auxiliary subcell occurrences. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary
open Mesh2D (Values)

structure RateOccurrence (samples : Nat) where
  node : Fin samples
  multiplier : ℚ
  rate : ℚ

private def assignedRate {n : Nat} (visits : Array (RateOccurrence n)) (node : Fin n) : ℚ :=
  visits.foldl (fun sum occurrence =>
    if occurrence.node == node then sum + occurrence.multiplier * occurrence.rate else sum) 0

structure CheckedSubcellRate {n : Nat} (weights : Values ℚ n) (visits : Array (RateOccurrence n))
    (dt volume : ℚ) (node : Fin n) where
  margin : ℚ
  identity : margin = volume * weights[node] - dt * assignedRate visits node
  nonnegative : 0 ≤ margin

def checkSubcellRates {n : Nat} (weights : Values ℚ n) (visits : Array (RateOccurrence n))
    (dt volume : ℚ) : Except FaceFailure (∀ node : Fin n, CheckedSubcellRate weights visits dt volume node) := do
  unless 0 ≤ dt && 0 < volume && weights.toArray.all (fun value => 0 < value) do
    throw { reason := "invalid-epo-subcell-scale" }
  unless visits.all (fun v => 0 ≤ v.multiplier && 0 < v.rate) do
    throw { reason := "invalid-epo-subcell-occurrence" }
  if h : ∀ node : Fin n, 0 ≤ volume * weights[node] - dt * assignedRate visits node then
    return fun node => ⟨_, rfl, h node⟩
  else throw { reason := "epo-subcell-cfl-exceeded" }

theorem CheckedSubcellRate.sound {n : Nat} {weights : Values ℚ n}
    {visits : Array (RateOccurrence n)} {dt volume : ℚ} {node : Fin n}
    (checked : CheckedSubcellRate weights visits dt volume node) :
    (dt : ℝ) * (assignedRate visits node : ℝ) ≤ (volume : ℝ) * (weights[node] : ℝ) := by
  have bound := checked.nonnegative
  rw [checked.identity, sub_nonneg] at bound
  exact_mod_cast bound

end CFDLean.Exec.FV.Contracts.EulerHO

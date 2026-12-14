import CFDLean.Exec.FV.Contracts.Blocks.HO.Step
import CFDLean.Exec.FV.Contracts.Blocks.Tableau

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

variable {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ} (rule : FaceQuadrature m)

structure ReconstructionStage where
  samples : ReconstructionSamples rule S
  traces : rule.Traces (S := S)
  partition : SubcellPartition samples

variable {rule}
variable (model : Model ℝ m.Area S) (cells : CellIndex m)
variable (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace (ℝ × Nat) m S)
variable (reconstruct : ℝ → CellField m S → ReconstructionStage rule (S := S))

def reconstructedForwardEuler (time dt : ℝ) (u : CellField m S) : CellField m S :=
  let stage := reconstruct time u
  reconstructedStep model cells rule stage.traces exterior flux time dt u

def reconstructedRun (tab : ShuOsherTableau ℝ) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) : CellField m S :=
  runTableau (M := Id) tab stageTime
    (fun _ => reconstructedForwardEuler model cells flux exterior reconstruct)
    (fun _ => blend model) time dt initial

/-- Each guard reads the provider evaluated at the actual stage time and stage input. -/
def ReconstructedStageSafety [AddCommGroup m.Area] (K : Set S) (rate : m.Area → S → S → ℝ)
    (tab : ShuOsherTableau ℝ) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) : Prop :=
  StageSafety tab stageTime (fun _ => reconstructedForwardEuler model cells flux exterior reconstruct)
    (fun _ => blend model) (fun _ when step u =>
      let stage := reconstruct when u
      0 ≤ step ∧ ReconstructionContract stage.samples stage.traces exterior K when u ∧
        SubcellPartitionContract stage.partition ∧
        ReconstructedCFL stage.partition stage.traces exterior rate when step) time dt initial

theorem reconstructedRun_mem [AddCommGroup m.Area] {K : Set S} {rate : m.Area → S → S → ℝ}
    {central : ℝ} (state : ModelContract model K) (transfer : FluxContract model K flux rate central)
    (geometry : MeshContract m) (boundary : BoundaryContract exterior K)
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) (old : ∀ cell, initial cell ∈ K)
    (guards : ReconstructedStageSafety model cells flux exterior reconstruct K rate tab stageTime time dt initial) :
    ∀ cell, reconstructedRun model cells flux exterior reconstruct tab stageTime time dt initial cell ∈ K := by
  unfold reconstructedRun
  refine runTableau_preserves tab contract stageTime _ _ (fun u => ∀ cell, u cell ∈ K) _
    time dt initial old ?_ ?_ guards
  · intro _ when step u _ safe
    obtain ⟨nonnegDt, samples, partition, cfl⟩ := safe
    exact reconstructed_fe_mem cells state transfer geometry boundary
      (reconstruct when u).partition partition samples step nonnegDt cfl
  · intro _ a l b r ha hb total hl hr c
    simpa only [blend, state.ops.add, state.ops.scale] using state.convex (hl c) (hr c) ha hb total

end CFDLean.Exec.FV.Contracts.Blocks

end

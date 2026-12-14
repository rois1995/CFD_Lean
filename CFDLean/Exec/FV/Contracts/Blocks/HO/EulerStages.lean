import CFDLean.Exec.FV.Contracts.Blocks.HO.PeriodicSamples
import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianSamples

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open scoped BigOperators

/-- The conservative line mean identity holds in every Euler conserved component. -/
theorem eulerLine_lobatto_mean {n : ℕ} (u : Fin n → Vector 3) (raw : Fin n × Bool → Vector 3)
    (cell : Fin n) :
    (∑ j : Fin ChainNodes.lobatto.count, ChainNodes.lobatto.localWeight j •
      lineLobattoPoint (conservedComponents ℝ 3) u raw cell j) = u cell := by
  funext k
  rw [Fin.sum_univ_three]
  change ((1/6 : ℝ) * (raw (cell, false)) k +
    (2/3 : ℝ) * HighOrderSamples.lobattoMiddle (u cell k) (raw (cell, false) k) (raw (cell, true) k) +
    (1/6 : ℝ) * (raw (cell, true)) k) = u cell k
  simpa only [div_eq_mul_inv, one_mul, mul_comm (6⁻¹ : ℝ)] using
    lobatto_mean (u cell k) (raw (cell, false) k) (raw (cell, true) k)

/-- A periodic Euler run with strict membership of its actual stage samples preserves the Euler set. -/
theorem eulerLine_reconstructedRun_mem {n : ℕ} (γ dx : ℝ) (hg : 1 < γ) (positive : 0 < dx)
    (reconstruct : ℝ → (Fin n → Vector 3) → ReconstructionStage
      (pointQuadrature (Periodic1D.mesh (fun _ : Fin n => dx) 1)) (S := Vector 3))
    (tab : ShuOsherTableau ℝ) (tableau : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (u : Fin n → Vector 3) (initial : ∀ c, u c ∈ eulerLineDomain γ)
    (stages : ReconstructedStageSafety (eulerModel γ) (Periodic1D.cellIndex (fun _ => dx) 1)
      (rusanov (eulerModel γ) (1/2)) (periodicChainExterior (fun _ => dx)) reconstruct
      (eulerLineDomain γ) (fun a l r => (eulerModel γ).speed a l r / 2) tab stageTime time dt u) :
    ∀ c, reconstructedRun (eulerModel γ) (Periodic1D.cellIndex (fun _ => dx) 1)
      (rusanov (eulerModel γ) (1/2)) (periodicChainExterior (fun _ => dx)) reconstruct tab stageTime time dt u c ∈
        eulerLineDomain γ :=
  reconstructedRun_mem _ _ _ _ _ (eulerLine_modelContract γ hg) (eulerLine_fluxContract γ hg)
    (periodic1D_meshContract _ 1 (fun _ => positive)) ⟨fun _ _ tag _ => nomatch tag⟩
    tab tableau stageTime time dt u initial stages

/-- The generated zero-shear Cartesian mesh uses the accepted two-dimensional Euler split. -/
theorem eulerCartesian_reconstructedRun_mem {n q : ℕ} (h : 2 ≤ n) (γ : ℝ) (hg : 1 < γ)
    (test : Mesh2D.Euler.State ℝ → Bool) (weight : Fin q → ℝ)
    (reconstruct : ℝ → (Fin (n * n) → Mesh2D.Euler.State ℝ) →
      ReconstructionStage (cartesianRule h weight) (S := Mesh2D.Euler.State ℝ))
    (tab : ShuOsherTableau ℝ) (tableau : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (u : Fin (n * n) → Mesh2D.Euler.State ℝ) (initial : ∀ c, u c ∈ euler2DDomain γ)
    (stages : ReconstructedStageSafety (euler2DModel γ test)
      (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0))
      (euler2DTransfer γ test) (cartesianChainExterior h) reconstruct (euler2DDomain γ)
      (euler2DSplitRate γ test) tab stageTime time dt u) :
    ∀ c, reconstructedRun (euler2DModel γ test)
      (Indexed2D.cellIndex (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0))
      (euler2DTransfer γ test) (cartesianChainExterior h) reconstruct tab stageTime time dt u c ∈ euler2DDomain γ :=
  reconstructedRun_mem _ _ _ _ _ (euler2D_modelContract γ hg test) (euler2D_fluxContract γ hg test)
    (generatedPeriodic2D_meshContract h 0) ⟨fun _ _ tag _ => Fin.elim0 tag⟩ tab tableau stageTime time dt u initial stages

end CFDLean.Exec.FV.Contracts.Blocks

end

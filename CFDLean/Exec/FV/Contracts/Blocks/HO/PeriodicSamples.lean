import CFDLean.Exec.FV.Contracts.Blocks.HO.PeriodicChains
import CFDLean.Exec.FV.Contracts.Blocks.HO.MUSCL
import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO
import CFDLean.Exec.FV.Contracts.Blocks.HO.Euler
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open HighOrderSamples
open scoped BigOperators

variable {n : ℕ}

private abbrev lineMesh (dx : ℝ) : Mesh ℝ := Periodic1D.mesh (fun _ : Fin n => dx) 1

/-- Apply the executed scalar reconstruction to every conserved component without fallback. -/
def rawLineTraces {S : Type} (dx : ℝ) (coordinates : Components ℝ S)
    (reconstruct : ScalarReconstruction (lineMesh (n := n) dx)) (u : Fin n → S) :
    Fin n × Bool → S :=
  fun side => coordinates.pack fun k => reconstruct (fun c => coordinates.unpack (u c) k) side.1 side

theorem rawLineTraces_eq_lift {S : Type} (dx : ℝ) (coordinates : Components ℝ S)
    (model : Model ℝ ℝ S) (reconstruct : ScalarReconstruction (lineMesh (n := n) dx))
    (u : Fin n → S) (side : Fin n × Bool) :
    rawLineTraces dx coordinates reconstruct u side =
      lift (m := lineMesh dx) { model with testAdmissible := fun _ => true, variableMap := none }
        coordinates reconstruct (fun i => #[i]) (Periodic1D.cellIndex (fun _ => dx) 1)
        (Periodic1D.incidenceIndex (fun _ => dx) 1) u side := by
  rw [lift_apply]
  have all (xs : Array S) : (xs.all fun _ => true) = true := Array.all_eq_true.mpr (fun _ _ => rfl)
  obtain ⟨cell, side⟩ := side
  cases side <;> (simp only [rawLineTraces, Internal.cellTraces, Internal.cellTracesWithComponents, all, ite_true]; rfl)

private def musclPoint {S : Type} (trace : Fin n × Bool → S)
    (cell : Fin n) (point : Fin ChainNodes.endpoints.count) : S := trace (cell, point.val == 1)

def lineLobattoPoint {S : Type} (coordinates : Components ℝ S) (u : Fin n → S)
    (trace : Fin n × Bool → S) (cell : Fin n) (point : Fin ChainNodes.lobatto.count) : S :=
  if point.val = 0 then trace (cell, false)
  else if point.val = 2 then trace (cell, true)
  else coordinates.pack fun k => lobattoMiddle (coordinates.unpack (u cell) k)
    (coordinates.unpack (trace (cell, false)) k) (coordinates.unpack (trace (cell, true)) k)

theorem scalar_muscl_periodic_contract (dx : ℝ) (positive : 0 < dx)
    (limiter : Limiter) (limited : limiter ≠ .none) (u : Fin n → ℝ)
    {lo hi : ℝ} (means : ∀ c, u c ∈ Set.Icc lo hi) (time : ℝ) :
    let raw := rawLineTraces dx (scalarComponents ℝ) (Periodic1D.muscl (limiterSlope limiter)) u
    let stage := periodicChainStage (fun _ => dx) .endpoints raw (musclPoint raw)
    ReconstructionContract stage.samples stage.traces (periodicChainExterior _) (Set.Icc lo hi) time u ∧
      SubcellPartitionContract stage.partition := by
  dsimp only
  constructor
  · apply periodicChain_reconstruction
    · intro cell
      rw [Fin.sum_univ_two]
      have avg := uniform_muscl_mean dx positive limiter u cell
      dsimp only at avg
      let trace := Periodic1D.muscl (width := fun _ : Fin n => dx) (unitArea := 1) (limiterSlope limiter) u cell
      change (1/2 : ℝ) * trace (cell, false) + (1/2 : ℝ) * trace (cell, true) = u cell
      change (trace (cell, false) + trace (cell, true)) / 2 = u cell at avg
      linarith only [avg]
    · intro cell point
      exact uniform_muscl_trace_mem dx positive limiter limited u means cell (point.val == 1)
    · intro cell side
      cases side <;> rfl
  · exact periodicChain_partition _ _ _ _

private def lineScaleFactor (lo hi m : ℝ) (raw : Fin 3 → ℝ) : ℝ :=
  scaleFactor lo hi m (min m (min (raw 0) (min (raw 1) (raw 2))))
    (max m (max (raw 0) (max (raw 1) (raw 2))))

set_option maxHeartbeats 800000 in
theorem scalar_weno_periodic_contract (dx epsilon : ℝ) (u : Fin n → ℝ)
    {lo hi : ℝ} (means : ∀ c, u c ∈ Set.Icc lo hi) (time : ℝ) :
    let raw := rawLineTraces dx (scalarComponents ℝ) (Periodic1D.wenoJS5 epsilon) u
    let points := lineLobattoPoint (scalarComponents ℝ) u raw
    let factor := fun c => lineScaleFactor lo hi (u c) (points c)
    let selected := fun (side : Fin n × Bool) => scaleSample (u side.1) (factor side.1) (raw side)
    let stage := periodicChainStage (fun _ => dx) .lobatto selected
      (fun c j => scaleSample (u c) (factor c) (points c j))
    ReconstructionContract stage.samples stage.traces (periodicChainExterior _) (Set.Icc lo hi) time u ∧
      SubcellPartitionContract stage.partition := by
  dsimp only
  constructor
  · apply periodicChain_reconstruction
    · intro cell
      apply scaled_samples_mean
      · change (∑ j : Fin 3, if j.val = 1 then (2/3 : ℝ) else 1/6) = 1
        rw [Fin.sum_univ_three]
        norm_num
      · rw [Fin.sum_univ_three]
        let trace := rawLineTraces dx (scalarComponents ℝ) (Periodic1D.wenoJS5 epsilon) u
        let l := trace (cell, false)
        let r := trace (cell, true)
        change (1/6 : ℝ) * l + (2/3 : ℝ) * lobattoMiddle (u cell) l r + (1/6 : ℝ) * r = _
        simpa only [div_eq_mul_inv, one_mul, mul_comm (6⁻¹ : ℝ)] using lobatto_mean (u cell) l r
    · intro cell point
      let trace := rawLineTraces dx (scalarComponents ℝ) (Periodic1D.wenoJS5 epsilon) u
      let raw := lineLobattoPoint (scalarComponents ℝ) u trace cell
      apply scaled_sample_mem _ _ _ _ _ _ (means cell).1 (means cell).2
      · change min (u cell) (min (raw 0) (min (raw 1) (raw 2))) ≤ raw point
        apply (min_le_right _ _).trans
        fin_cases point
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      · change raw point ≤ max (u cell) (max (raw 0) (max (raw 1) (raw 2)))
        apply le_trans _ (le_max_right _ _)
        fin_cases point
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
    · intro cell side
      cases side <;> rfl
  · exact periodicChain_partition _ _ _ _

end CFDLean.Exec.FV.Contracts.Blocks

end

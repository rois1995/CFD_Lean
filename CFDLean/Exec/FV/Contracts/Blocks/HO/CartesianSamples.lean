import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianChains
import CFDLean.Exec.FV.Contracts.Blocks.HO.MUSCL
import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open Mesh2D (Values)
open HighOrderSamples
open scoped BigOperators

variable {n : ℕ} (h : 2 ≤ n) {S : Type}

def cartesianWenoRaw (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Values S (n * n)) :=
  CartesianWeno.faceSamples (Mesh2D.PeriodicMUSCL.realMesh h 0) coordinates (fun _ => true)
    epsilon gaussLegendre3 u

private def cartesianRawEnd (raw : Values (_root_.Vector S 3 × _root_.Vector S 3) (2 * (n * n)))
    (c : Fin (n * n)) (d : Fin 2) (j : Fin 3) (incoming : Bool) : S :=
  let cell := (cellIndex n).symm c
  let f := if incoming then (d, (neighbor d).symm cell) else (d, cell)
  if incoming then raw[faceIndex n f].2[j] else raw[faceIndex n f].1[j]

/-- Every line uses the raw shared endpoint samples at the same transverse index. -/
def cartesianWenoPoint (coordinates : Components ℝ S) (epsilon : ℝ) (u : Values S (n * n))
    (cell : Fin (n * n)) (line : Fin (2 * 3)) (node : Fin ChainNodes.lobatto.count) : S :=
  let raw := cartesianWenoRaw h coordinates epsilon u
  let (d, j) : Fin 2 × Fin 3 := finProdFinEquiv.symm line
  let left := cartesianRawEnd raw cell d j true
  let right := cartesianRawEnd raw cell d j false
  if node.val = 0 then left else if node.val = 2 then right else
    let m := CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u (d == 0) cell
    coordinates.pack (fun k => lobattoMiddle (coordinates.unpack m[j] k)
      (coordinates.unpack left k) (coordinates.unpack right k))

/-- The measured physical face weights also give the directional subcell mass shares. -/
def cartesianWenoWeight (j : Fin 3) : ℝ := (gaussLegendre3.get j).2

theorem cartesianWenoWeight_pos (j : Fin 3) : 0 < cartesianWenoWeight j := by
  fin_cases j <;> (first | change 0 < (5/18 : ℝ) | change 0 < (4/9 : ℝ)) <;> norm_num

theorem cartesianWenoWeight_sum : (∑ j, cartesianWenoWeight j) = 1 := by
  rw [Fin.sum_univ_three]
  change (5/18 : ℝ) + 4/9 + 5/18 = 1
  norm_num

private theorem cartesianWenoPoint_lobatto (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Values S (n * n)) (cell : Fin (n * n)) (d : Fin 2) (q : Fin 3)
    (k : Fin coordinates.count) (roundTrip : ∀ values, coordinates.unpack (coordinates.pack values) k = values k) :
    (∑ j : Fin ChainNodes.lobatto.count,
      ChainNodes.lobatto.localWeight j *
        coordinates.unpack (cartesianWenoPoint h coordinates epsilon u cell (finProdFinEquiv (d,q)) j) k) =
        coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u (d == 0) cell)[q] k := by
  let raw := cartesianWenoRaw h coordinates epsilon u
  let l := cartesianRawEnd raw cell d q true
  let r := cartesianRawEnd raw cell d q false
  let ln := (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u (d == 0) cell)[q]
  let p := cartesianWenoPoint h coordinates epsilon u cell (finProdFinEquiv (d,q))
  have p0 : p 0 = l := by
    unfold p cartesianWenoPoint
    rw [Equiv.symm_apply_apply]
    rfl
  have p2 : p 2 = r := by
    unfold p cartesianWenoPoint
    rw [Equiv.symm_apply_apply]
    rfl
  have p1 : p 1 = coordinates.pack (fun i => lobattoMiddle (coordinates.unpack ln i)
      (coordinates.unpack l i) (coordinates.unpack r i)) := by
    unfold p cartesianWenoPoint
    rw [Equiv.symm_apply_apply]
    rfl
  change (∑ j : Fin 3, ChainNodes.lobatto.localWeight j * coordinates.unpack (p j) k) =
    coordinates.unpack ln k
  rw [Fin.sum_univ_three, p0, p1, p2, roundTrip]
  change (1/6 : ℝ) * coordinates.unpack l k +
    (2/3 : ℝ) * lobattoMiddle (coordinates.unpack ln k) (coordinates.unpack l k) (coordinates.unpack r k) +
    (1/6 : ℝ) * coordinates.unpack r k = coordinates.unpack ln k
  simpa only [div_eq_mul_inv, one_mul, mul_comm (6⁻¹ : ℝ)] using
    lobatto_mean (coordinates.unpack ln k) (coordinates.unpack l k) (coordinates.unpack r k)

/-- The actual raw endpoints plus the Lobatto midpoint recover each conserved component. -/
theorem cartesianWenoPoint_component_mean (coordinates : Components ℝ S) (epsilon : ℝ)
    (u : Values S (n * n)) (cell : Fin (n * n)) (k : Fin coordinates.count)
    (roundTrip : ∀ values, coordinates.unpack (coordinates.pack values) k = values k) :
    (∑ l : Fin (2 * 3), (cartesianWenoWeight (finProdFinEquiv.symm l).2 / 2) *
      ∑ j : Fin ChainNodes.lobatto.count,
        ChainNodes.lobatto.localWeight j * coordinates.unpack (cartesianWenoPoint h coordinates epsilon u cell l j) k) =
      coordinates.unpack u[cell] k := by
  let idx : Fin 2 × Fin 3 ≃ Fin (2 * 3) := finProdFinEquiv
  rw [← Equiv.sum_comp idx, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [idx, Equiv.symm_apply_apply, cartesianWenoPoint_lobatto h coordinates epsilon u cell _ _ k roundTrip]
  let m := coordinates.unpack u[cell] k
  have directional (d : Bool) :
      ∑ j : Fin 3, (cartesianWenoWeight j / 2) *
        coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u d cell)[j] k = m / 2 := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact congrArg (· / 2) (transverse_lineMeans_mean coordinates epsilon u d cell k roundTrip)
  change (∑ j : Fin 3, (cartesianWenoWeight j / 2) *
      coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u true cell)[j] k) +
    (∑ j : Fin 3, (cartesianWenoWeight j / 2) *
      coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u false cell)[j] k) = m
  rw [directional true, directional false]
  ring


private def rawExtrema (mean : ℝ) (x : Fin (2 * 3) → Fin 3 → ℝ) : ℝ × ℝ :=
  let points : Finset (Fin (2 * 3) × Fin 3) := Finset.univ
  let read (p : Fin (2 * 3) × Fin 3) := x p.1 p.2
  (min mean (points.inf' Finset.univ_nonempty read), max mean (points.sup' Finset.univ_nonempty read))

set_option maxHeartbeats 850000 in
theorem scalar_weno_cartesian_contract (epsilon : ℝ) (u : Values ℝ (n * n))
    {lo hi : ℝ} (means : ∀ c : Fin (n * n), u[c] ∈ Set.Icc lo hi) (time : ℝ) :
    let point := cartesianWenoPoint h (scalarComponents ℝ) epsilon u
    let factor := fun (c : Fin (n * n)) =>
      let extremes := rawExtrema u[c] (point c)
      scaleFactor lo hi u[c] extremes.1 extremes.2
    let actual := fun c l j => scaleSample u[c] (factor c) (point c l j)
    let stage := cartesianChainStage h cartesianWenoWeight (fun j => (cartesianWenoWeight_pos j).le) .lobatto actual
    ReconstructionContract stage.samples stage.traces (cartesianChainExterior h) (Set.Icc lo hi) time u.get ∧
      SubcellPartitionContract stage.partition := by
  dsimp only
  constructor
  · apply cartesianChain_reconstruction
    · norm_num
    · exact cartesianWenoWeight_pos
    · exact cartesianWenoWeight_sum
    · intro cell
      let raw := cartesianWenoPoint h (scalarComponents ℝ) epsilon u cell
      let extremes := rawExtrema u[cell] raw
      let θ := scaleFactor lo hi u[cell] extremes.1 extremes.2
      let w (idx : Fin (2*3) × Fin 3) :=
        cartesianWenoWeight (finProdFinEquiv.symm idx.1).2 / 2 * ChainNodes.lobatto.localWeight idx.2
      have total : (∑ i, w i) = 1 := by
        rw [Fintype.sum_prod_type]
        have inner : (∑ j : Fin 3, ChainNodes.lobatto.localWeight j) = 1 := by
          rw [Fin.sum_univ_three]
          norm_num [ChainNodes.localWeight]
        simp only [w, ← Finset.mul_sum, inner, mul_one]
        rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2 * 3)), Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, ← Finset.sum_div, cartesianWenoWeight_sum, Fin.sum_univ_two]
        norm_num
      have preserves := scaled_samples_mean w (fun p => raw p.1 p.2) u[cell] θ total (by
        rw [Fintype.sum_prod_type]
        simp only [w, mul_assoc, ← Finset.mul_sum]
        exact cartesianWenoPoint_component_mean h (scalarComponents ℝ) epsilon u cell ⟨0, Nat.zero_lt_succ _⟩ (fun _ => rfl))
      rw [Fintype.sum_prod_type] at preserves
      simp only [w, mul_assoc, ← Finset.mul_sum] at preserves
      exact preserves
    · intro cell line node
      let raw := cartesianWenoPoint h (scalarComponents ℝ) epsilon u cell
      let extrema := rawExtrema u[cell] raw
      change scaleSample u[cell] (scaleFactor lo hi u[cell] extrema.1 extrema.2) (raw line node) ∈ _
      apply scaled_sample_mem _ _ _ _ _ _ (means cell).1 (means cell).2
      · unfold extrema rawExtrema
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (line, node)))
      · unfold extrema rawExtrema
        exact (Finset.le_sup' (fun p : Fin (2 * 3) × Fin 3 => raw p.1 p.2)
          (Finset.mem_univ (line, node))).trans (le_max_right _ _)
  · exact cartesianChain_partition h _ _ _ _ cartesianWenoWeight_pos

end CFDLean.Exec.FV.Contracts.Blocks

end

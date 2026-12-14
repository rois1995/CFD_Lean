import CFDLean.Exec.FV.Contracts.Blocks.HO.Chains
import CFDLean.Exec.FV.Contracts.Blocks.HO.ExecutedTransfers
import CFDLean.Exec.FV.Contracts.Blocks.Instances.Geometry
import CFDLean.Exec.PeriodicMUSCLRefinement

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)

variable {n : ℕ} (h : 2 ≤ n)

abbrev cartesianHoMesh : Mesh ℝ :=
  Indexed2D.mesh (Mesh2D.PeriodicMUSCL.realMesh h 0)
    (Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0)

def cartesianRule {q : ℕ} (multiplier : Fin q → ℝ) : FaceQuadrature (cartesianHoMesh h) :=
  ⟨fun _ => q, fun _ => multiplier⟩

private theorem cartesian_size : (cartesianHoMesh h).orderedFaces.size = 2 * (n * n) := by
  change (((Array.ofFn (id : Fin (2 * (n*n)) → Fin (2 * (n*n)))).map
    (Sum.inl : Fin (2 * (n*n)) → Fin (2 * (n*n)) ⊕ Fin 0)) ++
      ((Array.ofFn (id : Fin 0 → Fin 0)).map Sum.inr)).size = _
  simp

private abbrev ordinal : Fin (cartesianHoMesh h).orderedFaces.size ≃ Fin (2 * (n * n)) :=
  finCongr (cartesian_size h)

private theorem ordered_face (f : Fin (cartesianHoMesh h).orderedFaces.size) :
    (cartesianHoMesh h).orderedFaces[f] = .inl (ordinal h f) := by
  change (((Array.ofFn (id : Fin (2 * (n*n)) → Fin (2 * (n*n)))).map
    (Sum.inl : Fin (2 * (n*n)) → Fin (2 * (n*n)) ⊕ Fin 0)) ++
      ((Array.ofFn (id : Fin 0 → Fin 0)).map Sum.inr))[f.val] = _
  have bound : f.val < 2 * (n * n) := by
    have eq := cartesian_size h
    exact eq ▸ f.isLt
  have idx : (ordinal h f).val = f.val := by simp [ordinal]
  rw [Array.getElem_append_left]
  · have read : ((Array.ofFn (id : Fin (2 * (n*n)) → Fin (2 * (n*n)))).map
        (Sum.inl : Fin (2 * (n*n)) → Fin (2 * (n*n)) ⊕ Fin 0))[f.val]'(by simpa using bound) =
          Sum.inl (⟨f.val, bound⟩ : Fin (2 * (n*n))) := by simp
    rw [read]
    exact congrArg Sum.inl (Fin.ext idx.symm)
  · simpa only [Array.size_map, Array.size_ofFn] using bound

private def faceAt (cell : Cell n) (d : Fin 2) (side : Bool) : Face n :=
  (d, if side then (neighbor d).symm cell else cell)

private theorem indexed_endpoint (f : Face n) (side : Bool) :
    (cartesianHoMesh h).incidentCell (.inl (faceIndex n f, side)) =
      cellIndex n (if side then neighbor f.1 f.2 else f.2) := by
  cases side <;> simp [Indexed2D.incidentCell, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]

private theorem oriented_cell (f : Fin (cartesianHoMesh h).orderedFaces.size) (side : Bool) :
    Contribution.cell (m := cartesianHoMesh h) (f, side) =
      let label := (faceIndex n).symm (ordinal h f)
      some (cellIndex n (if side then neighbor label.1 label.2 else label.2)) := by
  let label := (faceIndex n).symm (ordinal h f)
  have read : (cartesianHoMesh h).orderedFaces[f] = .inl (faceIndex n label) := by
    rw [ordered_face, Equiv.apply_symm_apply]
  cases side
  · change some ((cartesianHoMesh h).incidentCell ((cartesianHoMesh h).owner
      (cartesianHoMesh h).orderedFaces[f])) = _
    rw [read]
    exact congrArg some (indexed_endpoint h label false)
  · change (((cartesianHoMesh h).neighbor (cartesianHoMesh h).orderedFaces[f]).getLeft?).map
       (cartesianHoMesh h).incidentCell = _
    rw [read]
    exact congrArg some (indexed_endpoint h label true)

private def cartesianSide (cell : Fin (n * n)) (direction : Fin 2) (side : Bool) :
    Contribution (cartesianHoMesh h) :=
  ((ordinal h).symm (faceIndex n (faceAt ((cellIndex n).symm cell) direction side)), side)

private theorem cartesianSide_mem (cell : Fin (n * n)) (d : Fin 2) (side : Bool) :
    cartesianSide h cell d side ∈ contrib (cartesianHoMesh h) cell := by
  simp only [contrib, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [cartesianSide, oriented_cell]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  cases side <;> simp [faceAt]

private theorem cartesianSide_unique (cell : Fin (n * n)) (e : contrib (cartesianHoMesh h) cell) :
    cartesianSide h cell ((faceIndex n).symm (ordinal h e.val.1)).1 e.val.2 = e.val := by
  rcases e with ⟨⟨index, side⟩, mem⟩
  let f := (faceIndex n).symm (ordinal h index)
  have selected : Contribution.cell (m := cartesianHoMesh h) (index, side) = some cell := by
    simpa only [contrib, Finset.mem_filter, Finset.mem_univ, true_and] using mem
  rw [oriented_cell] at selected
  have cellEq : (if side then neighbor f.1 f.2 else f.2) = (cellIndex n).symm cell :=
    (cellIndex n).eq_symm_apply.mpr (Option.some.inj selected)
  have label : faceAt ((cellIndex n).symm cell) f.1 side = f := by
    refine Prod.ext ?_ ?_
    · rfl
    · change (if side then (neighbor f.1).symm ((cellIndex n).symm cell) else (cellIndex n).symm cell) = f.2
      rw [← cellEq]
      cases side <;> simp
  change ((ordinal h).symm (faceIndex n (faceAt ((cellIndex n).symm cell) f.1 side)), side) = (index, side)
  rw [label, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private def cartesianLabels {q : ℕ} (weight : Fin q → ℝ) (cell : Fin (n * n)) :
    ExternalOccurrence (cartesianRule h weight) cell ≃ Fin (2 * q) × Bool where
  toFun e := (finProdFinEquiv (((faceIndex n).symm (ordinal h e.1.val.1)).1, e.2), e.1.val.2)
  invFun x :=
    let (d, j) := finProdFinEquiv.symm x.1
    ⟨⟨cartesianSide h cell d x.2, cartesianSide_mem h cell d x.2⟩, j⟩
  left_inv e := by
    dsimp only
    simp only [Equiv.symm_apply_apply]
    apply Sigma.ext
    · apply Subtype.ext
      rw [Equiv.symm_apply_apply]
      exact cartesianSide_unique h cell e.1
    · exact heq_of_eq rfl
  right_inv x := by
    obtain ⟨index, side⟩ := x
    generalize hd : (finProdFinEquiv.symm index : Fin 2 × Fin q) = pair
    obtain ⟨d, j⟩ := pair
    change (finProdFinEquiv (((faceIndex n).symm (ordinal h
      (cartesianSide h cell (finProdFinEquiv.symm index).1 side).1)).1, (finProdFinEquiv.symm index).2), side) =
      (index, side)
    rw [hd]
    simp only [cartesianSide, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have indexEq := congrArg (fun x : Fin 2 × Fin q => finProdFinEquiv x) hd
    rw [Equiv.apply_symm_apply] at indexEq
    exact Prod.ext indexEq.symm rfl

private def directionArea (d : Fin 2) : Mesh2D.Area ℝ :=
  let width := CFDLean.PeriodicMesh2D.spacing n
  if d = 0 then (width, 0) else (0, width)

private theorem indexed_area (f : Face n) :
    (cartesianHoMesh h).area (.inl (faceIndex n f)) = directionArea (n := n) f.1 := by
  simp [Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate, directionArea, CFDLean.PeriodicMesh2D.spacing]

/-- Every Cartesian direction/quadrature node retains its two actual oriented face occurrences. -/
def cartesianBoundaryLines {q : ℕ} (weight : Fin q → ℝ) (nonneg : ∀ j, 0 ≤ weight j) :
    BoundaryLines (cartesianRule h weight) where
  count := 2 * q
  identify := cartesianLabels h weight
  area := fun _ j => directionArea (n := n) (finProdFinEquiv.symm j).1
  multiplier := fun _ j => weight (finProdFinEquiv.symm j).2
  side_eq := fun _ _ => rfl
  area_eq cell e := by
    let label := (faceIndex n).symm (ordinal h e.1.val.1)
    have face : e.1.val.face = .inl (faceIndex n label) := by
      change (cartesianHoMesh h).orderedFaces[e.1.val.1] = _
      rw [ordered_face, Equiv.apply_symm_apply]
    change directionArea (n := n) (finProdFinEquiv.symm (finProdFinEquiv (label.1, e.2))).1 = _
    rw [Equiv.symm_apply_apply, face]
    exact (indexed_area h label).symm
  multiplier_eq _ e := by
    change weight (finProdFinEquiv.symm (finProdFinEquiv (_, e.2))).2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  multiplier_nonneg := fun _ j => nonneg (finProdFinEquiv.symm j).2

open scoped BigOperators

variable {S : Type} [AddCommGroup S] [Module ℝ S]

abbrev cartesianChainExterior : ExteriorTrace (ℝ × Nat) (cartesianHoMesh h) S :=
  fun _ _ tag _ => Fin.elim0 tag

variable {q : ℕ} (weight : Fin q → ℝ) (nonneg : ∀ j, 0 ≤ weight j)

def cartesianChainStage (nodes : ChainNodes)
    (point : Fin (n * n) → Fin (2 * q) → Fin nodes.count → S) :
    ReconstructionStage (cartesianRule h weight) (S := S) where
  samples := chainSamples (cartesianBoundaryLines h weight nonneg) nodes point
    (fun _ j => weight (finProdFinEquiv.symm j).2 / 2)
  traces := fun _ j side =>
    match side with
    | .inl (f, incoming) =>
        let cell := (cartesianHoMesh h).incidentCell side
        let d := ((faceIndex n).symm f).1
        point cell (finProdFinEquiv (d, j)) (nodes.boundary incoming)
    | .inr tag => Fin.elim0 tag
  partition := chainPartition (cartesianBoundaryLines h weight nonneg) nodes point
    (fun _ j => weight (finProdFinEquiv.symm j).2 / 2)

omit [AddCommGroup S] [Module ℝ S] in
theorem cartesianChain_partition (nodes : ChainNodes)
    (point : Fin (n * n) → Fin (2 * q) → Fin nodes.count → S) (positive : ∀ j, 0 < weight j) :
    SubcellPartitionContract (cartesianChainStage h weight nonneg nodes point).partition :=
  chain_partitionContract (cartesianBoundaryLines h weight nonneg) nodes point _
    (fun _ j => div_pos (positive (finProdFinEquiv.symm j).2) (by norm_num))

/-- The selected samples of the Cartesian stage discharge the exact reconstruction contract. -/
theorem cartesianChain_reconstruction (nodes : ChainNodes)
    (point : Fin (n * n) → Fin (2 * q) → Fin nodes.count → S)
    (K : Set S) (time : ℝ) (u : Fin (n * n) → S)
    (qlive : 0 < q) (positive : ∀ j, 0 < weight j) (total : ∑ j, weight j = 1)
    (mean : ∀ c, (∑ l, (weight (finProdFinEquiv.symm l).2 / 2) •
      ∑ j, nodes.localWeight j • point c l j) = u c)
    (members : ∀ c l j, point c l j ∈ K) :
    ReconstructionContract (cartesianChainStage h weight nonneg nodes point).samples
      (cartesianChainStage h weight nonneg nodes point).traces (cartesianChainExterior h) K time u := by
  refine chain_reconstructionContract (cartesianBoundaryLines h weight nonneg) nodes _ _ _ _ K time u
    (fun _ j => div_pos (positive (finProdFinEquiv.symm j).2) (by norm_num))
    (fun _ => qlive) (fun _ => nonneg) ?_ mean members ?_
  · intro c
    change (∑ l : Fin (2 * q), weight (finProdFinEquiv.symm l).2 / 2) = 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ← Finset.sum_div, total, Fin.sum_univ_two]
    norm_num
  · intro c e
    obtain ⟨⟨⟨f, side⟩, hit⟩, j⟩ := e
    have selected : Contribution.cell (m := cartesianHoMesh h) (f, side) = some c := by
      simpa only [contrib, Finset.mem_filter, Finset.mem_univ, true_and] using hit
    let label := (faceIndex n).symm (ordinal h f)
    have face : (cartesianHoMesh h).orderedFaces[f] = .inl (faceIndex n label) := by
      rw [ordered_face, Equiv.apply_symm_apply]
    have areaCell (s : Bool) :
        (cartesianHoMesh h).incidentCell (.inl (faceIndex n label, s)) =
          cellIndex n (if s then neighbor label.1 label.2 else label.2) := indexed_endpoint h label s
    rw [oriented_cell] at selected
    have index : (cartesianHoMesh h).incidentCell (.inl (faceIndex n label, side)) = c :=
      (areaCell side).trans (Option.some.inj selected)
    change point c (finProdFinEquiv (label.1, j)) (nodes.boundary side) =
      let pair := (cartesianRule h weight).pair (cartesianChainStage h weight nonneg nodes point).traces
        (cartesianChainExterior h) time (cartesianHoMesh h).orderedFaces[f] j
      if side then pair.2 else pair.1
    rw [face]
    cases side <;> change _ = point _ _ _ <;> rw [index] <;> rw [Equiv.symm_apply_apply]

end CFDLean.Exec.FV.Contracts.Blocks

end

import CFDLean.Schemes.PeriodicScalarMUSCLAffine

/-! Exact replays of the independent rational limiter oracle. -/
noncomputable section
namespace ReviewCases.PeriodicScalarMUSCL

open CFDLean CFDLean.PeriodicMesh2D CFDLean.FixedMesh.Reconstruction
open CFDLean.PeriodicScalarMUSCL CFDLean.ScalarMUSCL
open scoped BigOperators

private theorem sizeTwo : 2 ≤ 2 := le_rfl
private theorem sizeFour : 2 ≤ 4 := by decide
private def s : ℝ := 1/2
private def a : Vector 2 := ![1, -1]
private def u (k : Cell 2) : ℝ := (![1, 3, 2, 7] : Fin 4 → ℝ) (cellIndex 2 k)
private def G := geometry sizeTwo s

private theorem rotate_zero : finRotate 2 0 = 1 := rfl
private theorem rotate_one : finRotate 2 1 = 0 := rfl
private theorem inverse_zero : (finRotate 2).symm 0 = 1 := rfl
private theorem inverse_one : (finRotate 2).symm 1 = 0 := rfl

private def gradients (k : Cell 2) : Vector 2 :=
  (![![4, 0], ![-4, 10], ![10, -7], ![-10, -3]] : Fin 4 → Vector 2) (cellIndex 2 k)

private theorem gradients_exact : rawGradient sizeTwo s u = gradients := by
  funext k
  obtain ⟨j, i⟩ := k
  fin_cases j <;> fin_cases i <;> funext coord <;> fin_cases coord <;>
    norm_num [rawGradient, gradientAt, gradientOf, det, displacements, spacing, sampleLabels, neighbor,
      rotate_zero, rotate_one, u, gradients, cellIndex, finProdFinEquiv, s]

private def expectedFactor (k : Cell 2) : ℝ :=
  (![0, 1, 2/5, 0] : Fin 4 → ℝ) (cellIndex 2 k)

theorem factors_exact : factor sizeTwo s u = expectedFactor := by
  unfold factor
  rw [gradients_exact]
  funext k
  obtain ⟨j, i⟩ := k
  fin_cases j <;> fin_cases i <;>
    norm_num [factorAt, candidate, stencilMin, stencilMax, minFour, maxFour, min_def, max_def,
      incidences, faceOffsets, faceDisplacement, displacements, spacing, dot, Fin.sum_univ_two,
      neighbor, rotate_zero, rotate_one, inverse_zero, inverse_one, u, gradients, expectedFactor,
      cellIndex, finProdFinEquiv, s]

private def traceTable (f : Face 2) : ℝ × ℝ :=
  (![ (1, 4), (2, 1), (3, 7), (7, 1), (1, 11/5), (5, 7), (9/5, 1), (7, 1)]
    : Fin 8 → ℝ × ℝ) (faceIndex 2 f)

theorem traces_exact : traces sizeTwo s u = traceTable := by
  unfold traces
  rw [gradients_exact, factors_exact]
  funext f
  obtain ⟨d, j, i⟩ := f
  fin_cases d <;> fin_cases j <;> fin_cases i <;>
    norm_num [tracesWithFactor, interiorTracesAt, evaluateAt, dot, Fin.sum_univ_two,
      geometry, interfaces, neighbor, rotate_zero, rotate_one, faceOffsets, faceDisplacement,
      displacements, spacing, u, gradients, expectedFactor, traceTable, faceIndex, cellIndex,
      finProdFinEquiv, s]

private def corner : Cell 2 := (1, 1)
private def east : Face 2 := (0, corner)
private def north : Face 2 := (1, corner)

theorem seam_traces :
    traces sizeTwo s u east = (7, 1) ∧ traces sizeTwo s u north = (7, 1) := by
  rw [traces_exact]
  exact ⟨rfl, rfl⟩

private def limitedFlux (f : Face 2) : ℝ :=
  (![3/4, 3/2, 9/4, 21/4, -11/10, -7/2, -1/2, -1/2] : Fin 8 → ℝ) (faceIndex 2 f)

theorem fluxes_exact : flux sizeTwo s a u = limitedFlux := by
  funext f
  change ScalarAdvection.flux a (G.interiorArea f) (traces sizeTwo s u f).1 (traces sizeTwo s u f).2 = _
  rw [traces_exact]
  obtain ⟨d, j, i⟩ := f
  fin_cases d <;> fin_cases j <;> fin_cases i <;>
    norm_num [ScalarAdvection.flux, dotProduct, Fin.sum_univ_two, a, G, geometry, area, spacing,
      traceTable, limitedFlux, faceIndex, cellIndex, finProdFinEquiv, s]

theorem seam_fluxes :
    flux sizeTwo s a u east = 21/4 ∧ flux sizeTwo s a u north = -1/2 := by
  rw [fluxes_exact]
  exact ⟨rfl, rfl⟩

private def firstFlux (f : Face 2) : ℝ :=
  (![3/4, 9/4, 3/2, 21/4, -1, -7/2, -1/2, -3/2] : Fin 8 → ℝ) (faceIndex 2 f)

private theorem first_fluxes :
    fluxWithFactor G a u (rawGradient sizeTwo s u) (fun _ => 0) (faceOffsets s) = firstFlux := by
  rw [fluxWithFactor_zero]
  funext f
  obtain ⟨d, j, i⟩ := f
  fin_cases d <;> fin_cases j <;> fin_cases i <;>
    norm_num [ScalarAdvection.interiorFlux, ScalarAdvection.flux, dotProduct, Fin.sum_univ_two,
      a, G, geometry, interfaces, neighbor, rotate_zero, rotate_one, area, spacing,
      u, firstFlux, faceIndex, cellIndex, finProdFinEquiv, s]

private def limitedMeans (k : Cell 2) : ℝ :=
  (![67/40, 33/8, 16/5, 4] : Fin 4 → ℝ) (cellIndex 2 k)

theorem limited_step : step sizeTwo s a (1/8) u = limitedMeans := by
  change FixedMesh.step G.volume (1/8) u (FixedMesh.residual G.interfaces (flux sizeTwo s a u) Fin.elim0) = _
  rw [fluxes_exact]
  funext k
  obtain ⟨j, i⟩ := k
  fin_cases j <;> fin_cases i <;>
    norm_num [FixedMesh.step, FixedMesh.residual, FixedMesh.interior, Fintype.sum_prod_type,
      Fin.sum_univ_two, G, geometry, interfaces, neighbor, rotate_zero, rotate_one, spacing,
      u, limitedMeans, limitedFlux, faceIndex, cellIndex, finProdFinEquiv, s]

private def firstMeans (k : Cell 2) : ℝ :=
  (![2, 13/4, 29/8, 33/8] : Fin 4 → ℝ) (cellIndex 2 k)

theorem first_step : stepWithFactor G a (1/8) u (rawGradient sizeTwo s u) (fun _ => 0) (faceOffsets s) =
    firstMeans := by
  unfold stepWithFactor residualWithFactor
  rw [first_fluxes]
  funext k
  obtain ⟨j, i⟩ := k
  fin_cases j <;> fin_cases i <;>
    norm_num [FixedMesh.step, FixedMesh.residual, FixedMesh.interior, Fintype.sum_prod_type,
      Fin.sum_univ_two, G, geometry, interfaces, neighbor, rotate_zero, rotate_one, spacing,
      u, firstMeans, firstFlux, faceIndex, cellIndex, finProdFinEquiv, s]

theorem amount_integral :
    ∑ k, G.volume k * step sizeTwo s a (1/8) u k = 13/4 := by
  rw [show (∑ k, G.volume k * step sizeTwo s a (1/8) u k) = ∑ k, G.volume k * u k from
    step_balance sizeTwo s a (1/8) u]
  norm_num [G, geometry, spacing, Fintype.sum_prod_type, Fin.sum_univ_two, u, cellIndex, finProdFinEquiv]

private def reversedG (f : Face 2) : FixedMesh.Geometry 2 (Cell 2) (Face 2) (Fin 0) :=
  { G with
      interfaces := G.interfaces.reverse (· = f)
      interiorArea := fun j => if j = f then -G.interiorArea j else G.interiorArea j }

private def reversedOffsets (f j : Face 2) : Vector 2 × Vector 2 :=
  if j = f then (faceOffsets s j).swap else faceOffsets s j

theorem reversed_seams :
    tracesWithFactor (reversedG east) u (rawGradient sizeTwo s u) (factor sizeTwo s u)
      (reversedOffsets east) east = (1, 7) ∧
    tracesWithFactor (reversedG north) u (rawGradient sizeTwo s u) (factor sizeTwo s u)
      (reversedOffsets north) north = (1, 7) ∧
    fluxWithFactor (reversedG east) a u (rawGradient sizeTwo s u) (factor sizeTwo s u)
      (reversedOffsets east) east = -(21/4) ∧
    fluxWithFactor (reversedG north) a u (rawGradient sizeTwo s u) (factor sizeTwo s u)
      (reversedOffsets north) north = 1/2 := by
  have ht (f : Face 2) := tracesWithFactor_reverse G (· = f) u (rawGradient sizeTwo s u)
    (factor sizeTwo s u) (faceOffsets s) f rfl
  have hf (f : Face 2) := fluxWithFactor_reverse G (· = f) a u (rawGradient sizeTwo s u)
    (factor sizeTwo s u) (faceOffsets s) f rfl
  refine ⟨(ht east).trans (congrArg Prod.swap seam_traces.1),
    (ht north).trans (congrArg Prod.swap seam_traces.2),
    (hf east).trans (congrArg Neg.neg seam_fluxes.1), ?_⟩
  exact (hf north).trans ((congrArg Neg.neg seam_fluxes.2).trans (by norm_num))

private def c : Cell 2 ≃ Cell 2 := (cellIndex 2).trans ((finRotate 4).trans (cellIndex 2).symm)
private def e : Face 2 ≃ Face 2 := (faceIndex 2).trans (((finRotate 8) ^ 3).trans (faceIndex 2).symm)

theorem relabeled_update :
    let G' := G.reindex c e (Equiv.refl _)
    let u' := u ∘ c.symm
    let d := displacements s ∘ c.symm
    let g' := fun k => gradientAt (reindexStencil sampleLabels c) d u' k
      (displacement_det_ne sizeTwo s (c.symm k))
    let φ' := factorAt u' g' (reindexInc (incidences s) c)
    (∀ k, φ' (c k) = expectedFactor k) ∧
    (∀ f, tracesWithFactor G' u' g' φ' (faceOffsets s ∘ e.symm) (e f) = traceTable f) ∧
    (∀ k, stepWithFactor G' a (1/8) u' g' φ' (faceOffsets s ∘ e.symm) (c k) = limitedMeans k) := by
  have transported := limited_reindex G (fun k => (volume_geometry sizeTwo s k).2.2.2)
    sampleLabels (displacements s) (displacement_det_ne sizeTwo s) (incidences s) (faceOffsets s)
    u a (1/8) c e
  exact ⟨fun k => (transported.1 k).trans (congrFun factors_exact k),
    fun f => (transported.2.1 f).trans (congrFun traces_exact f),
    fun k => (transported.2.2.2.2 k).trans (congrFun limited_step k)⟩

private def affineField (shear : ℝ) (k : Cell 4) : ℝ :=
  4 + dot ![2, -3] (centroid shear k)

private def chartCell : Cell 4 := (1, 1)
private def chartEast : Face 4 := (0, chartCell)
private def chartNorth : Face 4 := (1, chartCell)

private theorem allAffine (shear : ℝ) (k : Cell 4) :
    AffineSamples shear 4 ![2, -3] (affineField shear) k :=
  ⟨rfl, fun _ => rfl⟩

private theorem chart_factors (shear : ℝ) :
    factor sizeFour shear (affineField shear) chartCell = 1 := by
  apply factor_affine _ _ 4 ![2, -3] _ _
  · unfold CardinalChart Nonwrapping
    decide
  · exact allAffine _ _

private theorem chart_traces (shear : ℝ) :
    traces sizeFour shear (affineField shear) chartEast =
      (4 + dot ![2, -3] (facePoint shear chartEast), 4 + dot ![2, -3] (facePoint shear chartEast)) ∧
    traces sizeFour shear (affineField shear) chartNorth =
      (4 + dot ![2, -3] (facePoint shear chartNorth), 4 + dot ![2, -3] (facePoint shear chartNorth)) := by
  constructor <;> apply traces_affine _ _ 4 ![2, -3] _ _
  all_goals first | exact allAffine _ _ | (unfold CardinalChart Nonwrapping; decide)

theorem affine_cartesian :
    factor sizeFour 0 (affineField 0) chartCell = 1 ∧
    traces sizeFour 0 (affineField 0) chartEast = (31/8, 31/8) ∧
    traces sizeFour 0 (affineField 0) chartNorth = (13/4, 13/4) := by
  refine ⟨chart_factors 0, (chart_traces 0).1.trans ?_, (chart_traces 0).2.trans ?_⟩ <;>
    norm_num [chartEast, chartNorth, chartCell, facePoint, shear, spacing, dot, Fin.sum_univ_two]

theorem affine_sheared :
    factor sizeFour s (affineField s) chartCell = 1 ∧
    traces sizeFour s (affineField s) chartEast = (17/4, 17/4) ∧
    traces sizeFour s (affineField s) chartNorth = (15/4, 15/4) := by
  refine ⟨chart_factors s, (chart_traces s).1.trans ?_, (chart_traces s).2.trans ?_⟩ <;>
    norm_num [chartEast, chartNorth, chartCell, facePoint, shear, spacing, dot, Fin.sum_univ_two, s]

theorem constant_cartesian_and_sheared :
    (∀ k, factor sizeFour 0 (fun _ => 9) k = 1 ∧ step sizeFour 0 a (1/8) (fun _ => 9) k = 9) ∧
    (∀ k, factor sizeFour s (fun _ => 9) k = 1 ∧ step sizeFour s a (1/8) (fun _ => 9) k = 9) :=
  ⟨fun k => ⟨factor_constant _ _ _ k, step_constant _ _ _ _ _ k⟩,
   fun k => ⟨factor_constant _ _ _ k, step_constant _ _ _ _ _ k⟩⟩

end ReviewCases.PeriodicScalarMUSCL

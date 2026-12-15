import CFDLean.Entropy.Scalar.ClosedMeshBurgers
import CFDLean.Exec.FV.Contracts.Periodic2DBalance

/-! Bind the Cartesian Burgers entropy criterion to the shared oriented update. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Entropy.Cartesian

open CFDLean.Scalar.FiniteVolume (quadraticEntropy)
open CFDLean.Scalar.FiniteVolume.ClosedMesh
open Mesh2D (Area Values)
open Mesh2D.PeriodicMUSCL (realMesh realSeam)
open scoped BigOperators

variable {n : ℕ}

abbrev grid (h : 2 ≤ n) := realMesh h 0
abbrev geometry (h : 2 ≤ n) := Mesh2D.geometry (grid h)
abbrev topology (n : ℕ) := Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0

def length (h : 2 ≤ n) (f : Fin (2 * (n * n))) : ℝ :=
  let area := (grid h).interior[f].area
  area.1 + area.2

private theorem length_eq (h : 2 ≤ n) (f : Fin (2 * (n * n))) : length h f = (1 : ℝ) / n := by
  simp only [length, grid, realMesh, Mesh2D.Periodic.generate, Fin.getElem_fin, Vector.getElem_ofFn]
  split <;> simp

private theorem positiveLength (h : 2 ≤ n) (f : Fin (2 * (n * n))) : 0 ≤ length h f := by
  rw [length_eq]
  positivity

private theorem metric_closed (h : 2 ≤ n) (c : Fin (n * n)) :
    divergence (geometry h).interfaces (length h) c = 0 := by
  let addComponents : CFDLean.Vector 2 →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2) : CFDLean.Vector 2 →ₗ[ℝ] ℝ) + LinearMap.proj (1 : Fin 2)
  let g := geometry h
  have hClosure : FixedMesh.residual g.interfaces g.interiorArea g.boundaryArea c = 0 :=
    generated_metric_closed h 0 c
  have flux (f : Fin (2 * (n * n))) : length h f = addComponents (g.interiorArea f) := rfl
  have exterior (f : Fin 0) : (0 : ℝ) = addComponents (g.boundaryArea f) := Fin.elim0 f
  exact FixedMesh.constant_residual g.interfaces addComponents g.interiorArea g.boundaryArea
    (length h) (fun _ => 0) flux exterior c hClosure

/-- The selected transfer is advanced by the ordinary Cartesian scatter and update. -/
def advance (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n))
    (transfer : Values ℝ (2 * (n * n))) : Values ℝ (n * n) :=
  Fixed2D.advanceFromTransfers (grid h) (topology n) Periodic2D.burgersModel 1 dt u transfer
    (Vector.ofFn Fin.elim0)

/-- The shared indexed scatter agrees with the exact orientation used by the entropy criterion. -/
theorem advance_eq_candidate (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n))
    (transfer : Values ℝ (2 * (n * n))) (c : Fin (n * n)) :
    (advance h dt u transfer)[c] =
      candidate (geometry h).interfaces (geometry h).volume dt u.get transfer.get c := by
  rw [advance, Fixed2D.advance_refines _ _ Periodic2D.burgersModel rfl rfl rfl rfl]
  have boundary : (Vector.ofFn (Fin.elim0 : Fin 0 → ℝ)).get = fun _ => 0 := funext fun f => f.elim0
  rw [boundary]
  rfl

/-- The time remainder is exact for any transfers shared between the incident cells. -/
theorem advance_entropy_change (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n))
    (transfer : Values ℝ (2 * (n * n))) :
    entropy (geometry h).volume (advance h dt u transfer).get - entropy (geometry h).volume u.get =
      -dt * production (geometry h).interfaces u.get transfer.get +
        dt^2 * squaredDivergence (geometry h).interfaces (geometry h).volume transfer.get / 2 := by
  have out : (advance h dt u transfer).get =
      candidate (geometry h).interfaces (geometry h).volume dt u.get transfer.get :=
    funext (advance_eq_candidate h dt u transfer)
  rw [out]
  exact candidate_entropy_change _ _ _ _ _ (generated_volume_positive h 0)

/-- The guarded shared advance preserves amount and dissipates the total quadratic entropy. -/
theorem advance_entropy (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n))
    (transfer : Values ℝ (2 * (n * n))) (nonneg : 0 ≤ dt)
    (guard : dt * squaredDivergence (geometry h).interfaces (geometry h).volume transfer.get ≤
      2 * production (geometry h).interfaces u.get transfer.get) :
    entropy (geometry h).volume (advance h dt u transfer).get ≤ entropy (geometry h).volume u.get ∧
    (∑ c, (geometry h).volume c * (advance h dt u transfer)[c]) = ∑ c, (geometry h).volume c * u[c] := by
  have out : (advance h dt u transfer).get =
      candidate (geometry h).interfaces (geometry h).volume dt u.get transfer.get :=
    funext (advance_eq_candidate h dt u transfer)
  change entropy (geometry h).volume (advance h dt u transfer).get ≤ entropy (geometry h).volume u.get ∧
    (∑ c, (geometry h).volume c * (advance h dt u transfer).get c) = ∑ c, (geometry h).volume c * u.get c
  rw [out]
  exact ⟨candidate_entropy _ _ _ _ _ (generated_volume_positive h 0) nonneg guard,
    candidate_mass _ _ _ _ _ (generated_volume_positive h 0)⟩

/-- The integrated first-order transfer agrees with periodic Burgers on the zero-shear axes. -/
theorem transfer_eq_rusanov (h : 2 ≤ n) (u : Values ℝ (n * n)) (f : Fin (2 * (n * n))) :
    Periodic2D.burgersTransfer (grid h).interior[f].area
      u[(geometry h).interfaces.tail f] u[(geometry h).interfaces.head f] =
    burgersTransfer (geometry h).interfaces (length h) u.get f := by
  rw [Periodic2D.burgersTransfer, Instances.burgersDiagonalTransfer_apply]
  change length h f * ((Scalar.burgersFlux _ + Scalar.burgersFlux _) / Scalar.two) -
      (abs (length h f) * max (abs _) (abs _) / Scalar.two) * (_ - _) = _
  rw [abs_of_nonneg (positiveLength h f)]
  have read (i : Fin (n * n)) : u[i] = u.get i := rfl
  simp only [read, burgersTransfer, Burgers.Rusanov.eval, Burgers.Rusanov.waveSpeed,
    Burgers.physicalFlux, Scalar.burgersFlux, Scalar.two]
  ring

/-- The first-order face transfer is read through the shared lift and two-state operator. -/
def firstOrderTransfers (h : 2 ≤ n) (u : Values ℝ (n * n)) : Values ℝ (2 * (n * n)) :=
  (Fixed2D.faceArrays (grid h) (topology n) Periodic2D.burgersTransfer
    (Fixed2D.firstTraces (grid h) (topology n) Periodic2D.burgersModel (scalarComponents ℝ) u)
    (Vector.ofFn Fin.elim0)).1

private theorem firstOrderTransfers_eq (h : 2 ≤ n) (u : Values ℝ (n * n)) :
    (firstOrderTransfers h u).get = burgersTransfer (geometry h).interfaces (length h) u.get := by
  funext f
  unfold firstOrderTransfers
  rw [Fixed2D.transfers_eqGeneric _ _ _ _ _ _ _ rfl (fun _ => rfl)]
  change (Vector.ofFn fun j : Fin (2 * (n * n)) => Periodic2D.burgersTransfer
    (grid h).interior[j].area u[(grid h).interior[j].owner] u[(grid h).interior[j].neighbor])[f.val] = _
  rw [Vector.getElem_ofFn]
  exact transfer_eq_rusanov h u f

/-- The first-order fallback has the geometric cellwise numerical entropy flux balance. -/
theorem firstOrder_cell_entropy (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n)) (c : Fin (n * n))
    (nonneg : 0 ≤ dt)
    (cfl : burgersCourant (geometry h).interfaces (length h) (geometry h).volume dt u.get c ≤ 1 / 3) :
    quadraticEntropy ((advance h dt u (firstOrderTransfers h u))[c]) - quadraticEntropy u[c] +
      dt / (geometry h).volume c * divergence (geometry h).interfaces
        (burgersEntropyTransfer (geometry h).interfaces (length h) u.get) c ≤ 0 := by
  rw [advance_eq_candidate, firstOrderTransfers_eq]
  exact burgers_cell_entropy _ _ _ _ _ _ (positiveLength h) (generated_volume_positive h 0 c)
    nonneg (metric_closed h c) cfl

/-- The first-order fallback dissipates total quadratic entropy under its cellwise CFL. -/
theorem firstOrder_total_entropy (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n)) (nonneg : 0 ≤ dt)
    (cfl : ∀ c, burgersCourant (geometry h).interfaces (length h) (geometry h).volume dt u.get c ≤ 1 / 3) :
    entropy (geometry h).volume (advance h dt u (firstOrderTransfers h u)).get ≤ entropy (geometry h).volume u.get := by
  have out : (advance h dt u (firstOrderTransfers h u)).get = candidate (geometry h).interfaces
      (geometry h).volume dt u.get (firstOrderTransfers h u).get :=
    funext (advance_eq_candidate h dt u (firstOrderTransfers h u))
  rw [out, firstOrderTransfers_eq]
  exact burgers_total_entropy _ _ _ _ _ (positiveLength h) (generated_volume_positive h 0)
    nonneg (metric_closed h) cfl

/-- A uniform first-order state is a fixed point of the exact Cartesian advance. -/
theorem firstOrder_constant (h : 2 ≤ n) (dt value : ℝ) :
    let u := Vector.replicate (n * n) value
    advance h dt u (firstOrderTransfers h u) = u := by
  dsimp only
  apply Vector.ext
  intro i hi
  let c : Fin (n * n) := ⟨i, hi⟩
  let u := Vector.replicate (n * n) value
  change (advance h dt u (firstOrderTransfers h u))[c] = u[c]
  rw [advance_eq_candidate, firstOrderTransfers_eq]
  have read (k : Fin (n * n)) : u.get k = value := by
    change u[k] = value
    simp [u]
  have transfer : burgersTransfer (geometry h).interfaces (length h) u.get =
      fun f => length h f * Burgers.physicalFlux value := by
    funext f
    simp only [burgersTransfer, read, Burgers.Rusanov.eval, sub_self, mul_zero, sub_zero]
    ring
  have residual :
      divergence (geometry h).interfaces (fun f => length h f * Burgers.physicalFlux value) c =
        divergence (geometry h).interfaces (length h) c * Burgers.physicalFlux value := by
    simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      FixedMesh.interior, Finset.sum_mul, sub_mul, ite_mul, zero_mul]
  simp only [candidate, FixedMesh.step, smul_eq_mul, transfer, residual, metric_closed h c, zero_mul, mul_zero, sub_zero]
  rfl

end CFDLean.Exec.FV.Contracts.Entropy.Cartesian

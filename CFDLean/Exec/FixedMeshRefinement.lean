import CFDLean.Exec.FixedMesh
import CFDLean.Schemes.ScalarAdvectionGeometry

noncomputable section
namespace CFDLean.Exec.Mesh2D
open CFDLean

variable {n ni nb : Nat} {S : Type}

def areaVector (a : Area ℝ) : CFDLean.Vector 2 := ![a.1, a.2]

def geometry (m : Mesh ℝ n ni nb) : FixedMesh.Geometry 2 (Fin n) (Fin ni) (Fin nb) where
  interfaces := ⟨fun j => m.interior[j].owner, fun j => m.interior[j].neighbor,
    fun j => m.interior[j].distinct, fun j => m.boundary[j].1⟩
  volume i := m.volume[i]
  interiorArea j := areaVector m.interior[j].area
  boundaryArea j := areaVector m.boundary[j].2

/-- Project an additive update from a fold onto one accumulated quantity. -/
theorem read_fold {X : Type} [AddCommMonoid S] (read : X → S) (x : X)
    (k : Nat) (update : X → Fin k → X) (delta : Fin k → S)
    (h : ∀ a j, read (update a j) = read a + delta j) :
    read (Fin.foldl k update x) = read x + ∑ j, delta j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, h, Fin.sum_univ_castSucc, ← add_assoc]
    congr 1
    exact ih _ _ (fun a j => h a j.castSucc)

variable (m : Mesh ℝ n ni nb)

theorem scatter_refines [AddCommGroup S] (fs : Values S ni) (bs : Values S nb) (i : Fin n) :
    (scatter m fs bs)[i] = FixedMesh.residual (geometry m).interfaces
      (fun j => fs[j]) (fun j => bs[j]) i := by
  unfold scatter FixedMesh.residual
  dsimp only
  let read := fun (r : Values S n) => r[i]
  rw [show ∀ x : Values S n, x[i] = read x from fun _ => rfl]
  rw [read_fold read _ nb _ (fun j => if m.boundary[j].1 = i then bs[j] else 0)]
  · rw [read_fold read _ ni _ (fun j => FixedMesh.interior (geometry m).interfaces j fs[j] i)]
    · simp [read, geometry]
      rfl
    · intro r j
      have hd := (m.interior[j]).distinct
      change ((r.set _ _).set _ _)[i.val] = _
      by_cases ho : m.interior[j].owner = i <;> by_cases hn : m.interior[j].neighbor = i <;>
        simp_all [read, FixedMesh.interior, geometry, Fin.val_inj, sub_eq_add_neg]
  · intro r j
    by_cases h : m.boundary[j].1 = i <;> simp_all [read, Fin.val_inj]

theorem step_refines [AddCommGroup S] [Module ℝ S] (flux : Area ℝ → S → S → S)
    (dt : ℝ) (u : Values S n) (ext : Values S nb) (i : Fin n) :
    (step m (· • ·) flux dt u ext)[i] =
      FixedMesh.step (geometry m).volume dt (fun j => u[j])
        (FixedMesh.residual (geometry m).interfaces
          (fun j => (transfers m flux u ext).1[j]) (fun j => (transfers m flux u ext).2[j])) i := by
  simp [step, advance, FixedMesh.step]
  exact congrArg (fun x => (dt / m.volume[i]) • x) (scatter_refines m (transfers m flux u ext).1 (transfers m flux u ext).2 i)

theorem upwind_refines (v a : Area ℝ) (l r : ℝ) :
    upwind v a l r = ScalarAdvection.flux (areaVector v) (areaVector a) l r := by
  simp [upwind, ScalarAdvection.flux, areaVector, dotProduct, Fin.sum_univ_two]

theorem interior_refines (v : Area ℝ) (u : Values ℝ n) (ext : Values ℝ nb) (j : Fin ni) :
    (transfers m (upwind v) u ext).1[j] = ScalarAdvection.interiorFlux (areaVector v)
      (geometry m).interfaces (geometry m).interiorArea (fun i => u[i]) j := by
  simp [transfers, ScalarAdvection.interiorFlux, geometry, upwind_refines]

theorem boundary_refines (v : Area ℝ) (u : Values ℝ n) (ext : Values ℝ nb) (j : Fin nb) :
    (transfers m (upwind v) u ext).2[j] = ScalarAdvection.boundaryFlux (areaVector v)
      (geometry m).interfaces (geometry m).boundaryArea (fun i => u[i]) (fun b => ext[b]) j := by
  simp [transfers, ScalarAdvection.boundaryFlux, geometry, upwind_refines]

theorem scalar_step_refines (_positive : ∀ i : Fin n, 0 < m.volume[i]) (v : Area ℝ)
    (dt : ℝ) (u : Values ℝ n) (ext : Values ℝ nb) (i : Fin n) :
    (step m (· * ·) (upwind v) dt u ext)[i] =
      ScalarAdvection.geometryStep (areaVector v) (geometry m) dt (fun j => u[j]) (fun j => ext[j]) i := by
  apply (step_refines m (upwind v) dt u ext i).trans
  simp only [interior_refines, boundary_refines]
  rfl

end CFDLean.Exec.Mesh2D

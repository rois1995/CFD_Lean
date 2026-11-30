import CFDLean.Exec.PeriodicMesh2D
import CFDLean.Discrete.PeriodicMeshSeam

/-! Separate indexed stencil readings for periodic reconstruction. -/
namespace CFDLean.Exec.Mesh2D.Periodic

open CFDLean.PeriodicMesh2D

structure SeamData (α : Type) (N : ℕ) where
  samples : Values (Fin (N * N) × Fin (N * N)) (N * N)
  displacements : Values (Area α × Area α) (N * N)
  offsets : Values (Area α × Area α) (2 * (N * N))

def generateSeam {α : Type} [Scalar α] {N : ℕ} (_h : 2 ≤ N) (embed : ℕ → α) (s : α) :
    SeamData α N :=
  let q := embed 1 / embed N
  let d : Area α := (q, 0)
  let e : Area α := (s * q, q)
  let half := Scalar.half (α := α)
  { samples := Vector.ofFn fun i =>
      let k := (cellIndex N).symm i
      (cellIndex N (neighbor 0 k), cellIndex N (neighbor 1 k))
    displacements := Vector.replicate (N * N) (d, e)
    offsets := Vector.ofFn fun f =>
      let v := if ((faceIndex N).symm f).1 = 0 then d else e
      ((half * v.1, half * v.2), (-(half * v.1), -(half * v.2))) }

noncomputable section

theorem seam_refines {N : ℕ} (h : 2 ≤ N) (s : ℝ) :
    let a := generateSeam h (fun n => (n : ℝ)) s
    (∀ k, a.samples[cellIndex N k] =
      (cellIndex N (sampleLabels k).1, cellIndex N (sampleLabels k).2)) ∧
    (∀ k, let d := a.displacements[cellIndex N k]
          (areaVector d.1, areaVector d.2) = displacements s k) ∧
    (∀ f, let o := a.offsets[faceIndex N f]
          (areaVector o.1, areaVector o.2) = faceOffsets s f) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp [generateSeam, sampleLabels]
  · intro k
    simp [generateSeam, displacements, areaVector, spacing]
  · rintro ⟨d, k⟩
    fin_cases d <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [generateSeam, faceOffsets, faceDisplacement, displacements, areaVector, spacing, Scalar.half]

end
end CFDLean.Exec.Mesh2D.Periodic

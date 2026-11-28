import CFDLean.Discrete.FixedGeometry
import CFDLean.Schemes.ScalarAdvection

noncomputable section
namespace CFDLean.ScalarAdvection

variable {d : ℕ} {C I B C' I' B' : Type*} [DecidableEq C] [Fintype I] [Fintype B]
variable (v : Vector d) (G : FixedMesh.Geometry d C I B)

def geometryResidual (U : C → ℝ) (g : B → ℝ) : C → ℝ :=
  residual v G.interfaces G.interiorArea G.boundaryArea U g

def geometryStep (dt : ℝ) (U : C → ℝ) (g : B → ℝ) : C → ℝ :=
  FixedMesh.step G.volume dt U (geometryResidual v G U g)

variable [DecidableEq C'] [Fintype I'] [Fintype B']

theorem geometryResidual_reindex (c : C ≃ C') (e : I ≃ I') (b : B ≃ B') (U : C → ℝ) (g : B → ℝ) (i : C) :
    geometryResidual v (G.reindex c e b) (U ∘ c.symm) (g ∘ b.symm) (c i) = geometryResidual v G U g i := by
  let G' := G.reindex c e b
  have hi : interiorFlux v G'.interfaces G'.interiorArea (U ∘ c.symm) =
      interiorFlux v G.interfaces G.interiorArea U ∘ e.symm := by
    funext f
    simp [G', interiorFlux, FixedMesh.Geometry.reindex, Assembly.Interfaces.reindex]
  have hb : boundaryFlux v G'.interfaces G'.boundaryArea (U ∘ c.symm) (g ∘ b.symm) =
      boundaryFlux v G.interfaces G.boundaryArea U g ∘ b.symm := by
    funext f
    simp [G', boundaryFlux, FixedMesh.Geometry.reindex, Assembly.Interfaces.reindex]
  unfold geometryResidual residual
  rw [hi, hb]
  exact FixedMesh.residual_reindex c e b _ _ _ i

end CFDLean.ScalarAdvection

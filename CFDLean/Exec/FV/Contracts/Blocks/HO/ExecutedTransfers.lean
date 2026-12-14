import CFDLean.Exec.FV.Contracts.Blocks.HO.Tableau
import CFDLean.Exec.FV.Contracts.Blocks.HO.WENO

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

variable {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}

/-- The quadrature layer lifts an existing exterior lookup without changing what it reads. -/
def timeOnlyExterior (exterior : ExteriorTrace ℝ m S) : ExteriorTrace (ℝ × Nat) m S :=
  fun time face tag owner => exterior time.1 face tag owner

abbrev pointQuadrature (m : Mesh ℝ) : FaceQuadrature m :=
  ⟨fun _ => 1, fun _ _ => 1⟩

theorem reconstructedTransfer_point (traces : m.Incidence → S) (exterior : ExteriorTrace ℝ m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (face : m.Face) :
    reconstructedTransfer (pointQuadrature m) (fun _ _ => traces) (timeOnlyExterior exterior) flux time face =
      transfers flux exterior time traces face := by
  rw [reconstructedTransfer]
  change (∑ q : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  change (1 : ℝ) • _ = _
  rw [one_smul]
  rfl

/-- Each term uses the full oriented face area and the actual shared quadrature nodes. -/
theorem reconstructedTransfer_gauss {m : Mesh ℝ}
    (traces : (face : m.Face) → Fin 3 → m.Incidence → S) (exterior : ExteriorTrace ℝ m S)
    (flux : NumericalTransfer m.Area S) (time : ℝ) (face : m.Face) :
    let rule : FaceQuadrature m := ⟨fun _ => 3, fun _ q => (gaussLegendre3[q]).2⟩
    let pair := fun q => facePair exterior time (traces face q) face
    let left := _root_.Vector.ofFn fun q => (pair q).1
    let right := _root_.Vector.ofFn fun q => (pair q).2
    (∑ q : Fin 3, rule.multiplier face q • flux (m.area face) left[q] right[q]) =
      reconstructedTransfer rule traces (timeOnlyExterior exterior) flux time face := by
  dsimp only
  unfold reconstructedTransfer
  apply Finset.sum_congr rfl
  intro q _
  simp [FaceQuadrature.pair, facePair, timeOnlyExterior]

/-- The arithmetic-polymorphic Cartesian integrator implements the same weighted sum. -/
theorem cartesianIntegrate_eq_sum (model : Model ℝ (Mesh2D.Area ℝ) S) (ops : StateOps model)
    (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (area : Mesh2D.Area ℝ)
    (q : CartesianWeno.Quadrature ℝ) (l r : _root_.Vector S 3) :
    CartesianWeno.integrate model flux q area l r =
      ∑ j : Fin 3, q[j].2 • flux area l[j] r[j] := by
  unfold CartesianWeno.integrate
  simp only [ops.add, ops.zero, ops.scale, Fin.foldl_succ, Fin.foldl_zero, Fin.sum_univ_three, zero_add]
  rfl

end CFDLean.Exec.FV.Contracts.Blocks

end

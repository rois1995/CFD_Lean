import CFDLean.Schemes.ScalarMUSCL
import CFDLean.Discrete.PeriodicMeshSeam

/-! Conservative exact-real scalar MUSCL on the accepted periodic meshes. -/
noncomputable section
namespace CFDLean.ScalarMUSCL

open FixedMesh.Reconstruction
open scoped BigOperators

variable {C I C' I' : Type*}

def tracesWithFactor (G : FixedMesh.Geometry 2 C I (Fin 0))
    (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ) (o : I → Vector 2 × Vector 2) (f : I) :
    ℝ × ℝ :=
  interiorTracesAt G.interfaces u (fun k => factors k • g k) f (o f)

def fluxWithFactor (G : FixedMesh.Geometry 2 C I (Fin 0))
    (a : Vector 2) (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ)
    (o : I → Vector 2 × Vector 2) (f : I) : ℝ :=
  let t := tracesWithFactor G u g factors o f
  ScalarAdvection.flux a (G.interiorArea f) t.1 t.2

variable [DecidableEq C] [Fintype I]

def residualWithFactor (G : FixedMesh.Geometry 2 C I (Fin 0))
    (a : Vector 2) (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ)
    (o : I → Vector 2 × Vector 2) : C → ℝ :=
  FixedMesh.residual G.interfaces (fluxWithFactor G a u g factors o) Fin.elim0

def stepWithFactor (G : FixedMesh.Geometry 2 C I (Fin 0)) (a : Vector 2)
    (dt : ℝ) (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ)
    (o : I → Vector 2 × Vector 2) : C → ℝ :=
  FixedMesh.step G.volume dt u (residualWithFactor G a u g factors o)

omit [DecidableEq C] [Fintype I] in
theorem tracesWithFactor_zero (G : FixedMesh.Geometry 2 C I (Fin 0))
    (u : C → ℝ) (g : C → Vector 2) (o : I → Vector 2 × Vector 2) (f : I) :
    tracesWithFactor G u g (fun _ => 0) o f = (u (G.interfaces.tail f), u (G.interfaces.head f)) :=
  interiorTracesAt_zero _ _ _ _ _ (zero_smul _ _) (zero_smul _ _)

omit [DecidableEq C] [Fintype I] in
theorem fluxWithFactor_zero (G : FixedMesh.Geometry 2 C I (Fin 0)) (a : Vector 2)
    (u : C → ℝ) (g : C → Vector 2) (o : I → Vector 2 × Vector 2) :
    fluxWithFactor G a u g (fun _ => 0) o =
      ScalarAdvection.interiorFlux a G.interfaces G.interiorArea u := by
  funext f
  simp [fluxWithFactor, tracesWithFactor_zero, ScalarAdvection.interiorFlux]

theorem residualWithFactor_zero (G : FixedMesh.Geometry 2 C I (Fin 0)) (a : Vector 2)
    (u : C → ℝ) (g : C → Vector 2) (o : I → Vector 2 × Vector 2) :
    residualWithFactor G a u g (fun _ => 0) o = ScalarAdvection.geometryResidual a G u Fin.elim0 := by
  unfold residualWithFactor ScalarAdvection.geometryResidual ScalarAdvection.residual
  rw [fluxWithFactor_zero]
  congr 1
  funext f
  exact f.elim0

theorem stepWithFactor_zero (G : FixedMesh.Geometry 2 C I (Fin 0)) (a : Vector 2) (dt : ℝ)
    (u : C → ℝ) (g : C → Vector 2) (o : I → Vector 2 × Vector 2) :
    stepWithFactor G a dt u g (fun _ => 0) o = ScalarAdvection.geometryStep a G dt u Fin.elim0 := by
  simp only [stepWithFactor, ScalarAdvection.geometryStep, residualWithFactor_zero]

omit [DecidableEq C] [Fintype I] in
theorem tracesWithFactor_reverse (G : FixedMesh.Geometry 2 C I (Fin 0))
    (rev : I → Prop) [DecidablePred rev] (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ)
    (o : I → Vector 2 × Vector 2) (f : I) (hf : rev f) :
    let G' := { G with
      interfaces := G.interfaces.reverse rev
      interiorArea := fun j => if rev j then -G.interiorArea j else G.interiorArea j }
    let o' := fun j => if rev j then (o j).swap else o j
    tracesWithFactor G' u g factors o' f = (tracesWithFactor G u g factors o f).swap := by
  simpa only [tracesWithFactor, ite_eq_left hf] using
    interiorTracesAt_reverse G rev u (fun k => factors k • g k) f (o f) hf

omit [DecidableEq C] [Fintype I] in
theorem fluxWithFactor_reverse (G : FixedMesh.Geometry 2 C I (Fin 0))
    (rev : I → Prop) [DecidablePred rev] (a : Vector 2) (u : C → ℝ) (g : C → Vector 2) (factors : C → ℝ)
    (o : I → Vector 2 × Vector 2) (f : I) (hf : rev f) :
    let G' := { G with
      interfaces := G.interfaces.reverse rev
      interiorArea := fun j => if rev j then -G.interiorArea j else G.interiorArea j }
    let o' := fun j => if rev j then (o j).swap else o j
    fluxWithFactor G' a u g factors o' f = -fluxWithFactor G a u g factors o f := by
  dsimp only [fluxWithFactor]
  rw [tracesWithFactor_reverse G rev u g factors o f hf, ite_eq_left hf]
  exact ScalarAdvection.flux_reverse a _ _ _

/-- Transport the recovered field and the cellwise factor before using LR-A1 and FG. -/
theorem limited_reindex [DecidableEq C'] [Fintype I']
    (G : FixedMesh.Geometry 2 C I (Fin 0)) (positive : ∀ k, 0 < G.volume k)
    (labels : C → C × C) (d : C → Vector 2 × Vector 2) (valid : ∀ k, det (d k).1 (d k).2 ≠ 0)
    (inc : C → Fin 4 → C × Vector 2) (o : I → Vector 2 × Vector 2)
    (u : C → ℝ) (a : Vector 2) (dt : ℝ) (c : C ≃ C') (e : I ≃ I') :
    let G' := G.reindex c e (Equiv.refl _)
    let u' := u ∘ c.symm
    let o' := o ∘ e.symm
    let g := fun k => gradientAt labels d u k (valid k)
    let g' := fun k => gradientAt (reindexStencil labels c) (d ∘ c.symm) u' k (valid (c.symm k))
    let φ := factorAt u g inc
    let φ' := factorAt u' g' (reindexInc inc c)
    (∀ k, φ' (c k) = φ k) ∧
    (∀ f, tracesWithFactor G' u' g' φ' o' (e f) = tracesWithFactor G u g φ o f) ∧
    (∀ f, fluxWithFactor G' a u' g' φ' o' (e f) = fluxWithFactor G a u g φ o f) ∧
    (∀ k, residualWithFactor G' a u' g' φ' o' (c k) = residualWithFactor G a u g φ o k) ∧
    (∀ k, stepWithFactor G' a dt u' g' φ' o' (c k) = stepWithFactor G a dt u g φ o k) := by
  intro G' u' o' g g' φ φ'
  have hg (k : C) : g' (c k) = g k := gradientAt_reindex labels d u c k (valid k)
  have hg' : g' = g ∘ c.symm := by
    funext j
    obtain ⟨k, rfl⟩ := c.surjective j
    exact (hg k).trans (congrArg g (c.symm_apply_apply k)).symm
  have hp (k : C) : φ' (c k) = φ k := by
    change factorAt u' g' (reindexInc inc c) (c k) = φ k
    rw [hg']
    exact factorAt_reindex u g inc c k
  have htrace (f : I) : tracesWithFactor G' u' g' φ' o' (e f) = tracesWithFactor G u g φ o f := by
    have moved (j : C') : φ' j • g' j = (fun k => φ k • g k) (c.symm j) := by
      obtain ⟨k, rfl⟩ := c.surjective j
      rw [hg, hp, c.symm_apply_apply]
    have movedField : (fun j => φ' j • g' j) = (fun k => φ k • g k) ∘ c.symm := funext moved
    unfold tracesWithFactor
    rw [movedField]
    exact interiorTracesAt_reindex G u (fun k => φ k • g k) o c e (Equiv.refl _) f
  have hf (f : I) : fluxWithFactor G' a u' g' φ' o' (e f) = fluxWithFactor G a u g φ o f := by
    simp only [fluxWithFactor, htrace]
    change ScalarAdvection.flux a (G.interiorArea (e.symm (e f))) _ _ = _
    rw [e.symm_apply_apply]
  have hF : fluxWithFactor G' a u' g' φ' o' = fluxWithFactor G a u g φ o ∘ e.symm := by
    funext j
    obtain ⟨f, rfl⟩ := e.surjective j
    exact (hf f).trans (congrArg (fluxWithFactor G a u g φ o) (e.symm_apply_apply f)).symm
  refine ⟨hp, htrace, hf, ?_, ?_⟩
  · intro k
    unfold residualWithFactor
    rw [hF]
    exact FixedMesh.residual_reindex c e (Equiv.refl _) G.interfaces _ Fin.elim0 k
  · intro k
    unfold stepWithFactor residualWithFactor
    rw [hF]
    exact FixedMesh.step_reindex G c e (Equiv.refl _) positive dt u _ Fin.elim0 k

end CFDLean.ScalarMUSCL

namespace CFDLean.PeriodicScalarMUSCL

open PeriodicMesh2D FixedMesh.Reconstruction ScalarMUSCL
open scoped BigOperators

variable {N : ℕ}

def incidences (s : ℝ) (k : Cell N) : Fin 4 → Cell N × Vector 2 :=
  ![(neighbor 0 k, (faceOffsets s (0, k)).1),
    ((neighbor 0).symm k, (faceOffsets s (0, (neighbor 0).symm k)).2),
    (neighbor 1 k, (faceOffsets s (1, k)).1),
    ((neighbor 1).symm k, (faceOffsets s (1, (neighbor 1).symm k)).2)]

def rawGradient (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) (k : Cell N) : Vector 2 :=
  gradientAt sampleLabels (displacements s) u k (displacement_det_ne h s k)

def factor (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) : Cell N → ℝ :=
  factorAt u (rawGradient h s u) (incidences s)

theorem factor_eq_factorAt (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) (k : Cell N) :
    factor h s u k = factorAt u (rawGradient h s u) (incidences s) k := rfl

def traces (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) : Face N → ℝ × ℝ :=
  tracesWithFactor (geometry h s) u (rawGradient h s u) (factor h s u) (faceOffsets s)

def flux (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (u : Cell N → ℝ) : Face N → ℝ :=
  fluxWithFactor (geometry h s) a u (rawGradient h s u) (factor h s u) (faceOffsets s)

def residual (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (u : Cell N → ℝ) : Cell N → ℝ :=
  residualWithFactor (geometry h s) a u (rawGradient h s u) (factor h s u) (faceOffsets s)

def step (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (dt : ℝ) (u : Cell N → ℝ) : Cell N → ℝ :=
  stepWithFactor (geometry h s) a dt u (rawGradient h s u) (factor h s u) (faceOffsets s)

theorem trace_bounds (h : 2 ≤ N) (s : ℝ) (u : Cell N → ℝ) (f : Face N) :
    let t := traces h s u f
    let m := (geometry h s).interfaces
    (stencilMin u (incidences s) (m.tail f) ≤ t.1 ∧ t.1 ≤ stencilMax u (incidences s) (m.tail f)) ∧
    (stencilMin u (incidences s) (m.head f) ≤ t.2 ∧ t.2 ≤ stencilMax u (incidences s) (m.head f)) := by
  obtain ⟨a, k⟩ := f
  fin_cases a
  · refine ⟨factorAt_bound u _ (incidences s) k 0, ?_⟩
    simpa [traces, tracesWithFactor, interiorTracesAt, geometry, interfaces, factor, incidences] using
      factorAt_bound u (rawGradient h s u) (incidences s) (neighbor 0 k) 1
  · refine ⟨factorAt_bound u _ (incidences s) k 2, ?_⟩
    simpa [traces, tracesWithFactor, interiorTracesAt, geometry, interfaces, factor, incidences] using
      factorAt_bound u (rawGradient h s u) (incidences s) (neighbor 1 k) 3

theorem rawGradient_constant (h : 2 ≤ N) (s K : ℝ) :
    rawGradient h s (fun _ => K) = fun _ => 0 :=
  funext fun k => gradientAt_constant sampleLabels (displacements s) K k (displacement_det_ne h s k)

theorem factor_constant (h : 2 ≤ N) (s K : ℝ) (k : Cell N) :
    factor h s (fun _ => K) k = 1 := by
  unfold factor
  rw [rawGradient_constant]
  exact factorAt_zeroGradient _ _ _

theorem traces_constant (h : 2 ≤ N) (s K : ℝ) (f : Face N) :
    traces h s (fun _ => K) f = (K, K) := by
  unfold traces tracesWithFactor
  rw [rawGradient_constant]
  exact interiorTracesAt_zero _ _ _ _ _ (smul_zero ..) (smul_zero ..)

theorem residual_constant (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (K : ℝ) (k : Cell N) :
    residual h s a (fun _ => K) k = 0 := by
  unfold residual residualWithFactor
  have hf : fluxWithFactor (geometry h s) a (fun _ => K) (rawGradient h s (fun _ => K))
        (factor h s (fun _ => K)) (faceOffsets s) =
      ScalarAdvection.interiorFlux a (geometry h s).interfaces (geometry h s).interiorArea (fun _ => K) := by
    funext f
    change ScalarAdvection.flux a ((geometry h s).interiorArea f)
      (traces h s (fun _ => K) f).1 (traces h s (fun _ => K) f).2 =
        ScalarAdvection.flux a ((geometry h s).interiorArea f) K K
    rw [traces_constant]
  rw [hf]
  have hb : (Fin.elim0 : Fin 0 → ℝ) =
      ScalarAdvection.boundaryFlux a (geometry h s).interfaces (geometry h s).boundaryArea
        (fun _ => K) (fun _ => K) := funext fun f => f.elim0
  rw [hb]
  exact ScalarAdvection.constant_residual a _ _ _ K k (closure h s k)

theorem step_constant (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (dt K : ℝ) (k : Cell N) :
    step h s a dt (fun _ => K) k = K := by
  change FixedMesh.step (geometry h s).volume dt (fun _ => K) (residual h s a (fun _ => K)) k = K
  exact FixedMesh.step_zero_residual _ _ _ _ _ (residual_constant h s a K k)

theorem residual_balance (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (u : Cell N → ℝ) :
    ∑ k, residual h s a u k = 0 := FixedMesh.closed_balance (geometry h s).interfaces (flux h s a u) Fin.elim0

theorem step_balance (h : 2 ≤ N) (s : ℝ) (a : Vector 2) (dt : ℝ) (u : Cell N → ℝ) :
    ∑ k, (geometry h s).volume k * step h s a dt u k = ∑ k, (geometry h s).volume k * u k := by
  exact FixedMesh.step_closed (geometry h s).interfaces (geometry h s).volume
    (fun k => (volume_geometry h s k).2.2.2) dt u (flux h s a u) Fin.elim0

end CFDLean.PeriodicScalarMUSCL

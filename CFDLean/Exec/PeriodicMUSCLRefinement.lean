import CFDLean.Exec.PeriodicMUSCL
import CFDLean.Exec.FV.Periodic2DCompatibility
import CFDLean.Schemes.PeriodicScalarMUSCL
import CFDLean.Time.SSP

/-! Exact-real interpretation of the generated periodic MUSCL kernel. -/
noncomputable section
namespace CFDLean.Exec.Mesh2D.PeriodicMUSCL

open CFDLean.FixedMesh.Reconstruction
open scoped BigOperators


variable {N : ℕ}

abbrev realMesh (h : 2 ≤ N) (s : ℝ) : Grid ℝ N :=
  (Periodic.generate h (fun n => (n : ℝ)) s).mesh

abbrev realSeam (h : 2 ≤ N) (s : ℝ) : Periodic.SeamData ℝ N :=
  Periodic.generateSeam h (fun n => (n : ℝ)) s

def read (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) : ℝ := u[PeriodicMesh2D.cellIndex N k]

def refFactor (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : PeriodicMesh2D.Cell N → ℝ) : PeriodicMesh2D.Cell N → ℝ :=
  match mode with
  | .first => fun _ => 0
  | .musclNone => fun _ => 1
  | .musclBJ => PeriodicScalarMUSCL.factor h s u

def refTraces (mode : Mode) (h : 2 ≤ N) (s : ℝ) (u : PeriodicMesh2D.Cell N → ℝ) : PeriodicMesh2D.Face N → ℝ × ℝ :=
  ScalarMUSCL.tracesWithFactor (PeriodicMesh2D.geometry h s) u (PeriodicScalarMUSCL.rawGradient h s u) (refFactor mode h s u)
    (PeriodicMesh2D.faceOffsets s)

def refFlux (mode : Mode) (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2)
    (u : PeriodicMesh2D.Cell N → ℝ) : PeriodicMesh2D.Face N → ℝ :=
  ScalarMUSCL.fluxWithFactor (PeriodicMesh2D.geometry h s) a u (PeriodicScalarMUSCL.rawGradient h s u) (refFactor mode h s u)
    (PeriodicMesh2D.faceOffsets s)

def refResidual (mode : Mode) (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2)
    (u : PeriodicMesh2D.Cell N → ℝ) : PeriodicMesh2D.Cell N → ℝ :=
  FixedMesh.residual (PeriodicMesh2D.geometry h s).interfaces (refFlux mode h s a u) Fin.elim0

def refStep (mode : Mode) (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (dt : ℝ)
    (u : PeriodicMesh2D.Cell N → ℝ) : PeriodicMesh2D.Cell N → ℝ :=
  FixedMesh.step (PeriodicMesh2D.geometry h s).volume dt u (refResidual mode h s a u)

theorem refTraces_first (h : 2 ≤ N) (s : ℝ) (u : PeriodicMesh2D.Cell N → ℝ)
    (f : PeriodicMesh2D.Face N) :
    let G := PeriodicMesh2D.geometry h s
    refTraces .first h s u f = (u (G.interfaces.tail f), u (G.interfaces.head f)) :=
  ScalarMUSCL.tracesWithFactor_zero _ _ _ _ _

theorem refFlux_first (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (u : PeriodicMesh2D.Cell N → ℝ) :
    let G := PeriodicMesh2D.geometry h s
    refFlux .first h s a u = ScalarAdvection.interiorFlux a G.interfaces G.interiorArea u :=
  ScalarMUSCL.fluxWithFactor_zero _ _ _ _ _

theorem refResidual_first (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (u : PeriodicMesh2D.Cell N → ℝ) :
    refResidual .first h s a u = ScalarAdvection.geometryResidual a (PeriodicMesh2D.geometry h s) u Fin.elim0 :=
  ScalarMUSCL.residualWithFactor_zero _ _ _ _ _

theorem refStep_first (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (dt : ℝ)
    (u : PeriodicMesh2D.Cell N → ℝ) :
    refStep .first h s a dt u = ScalarAdvection.geometryStep a (PeriodicMesh2D.geometry h s) dt u Fin.elim0 :=
  ScalarMUSCL.stepWithFactor_zero _ _ _ _ _ _

theorem refStep_musclNone (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (dt : ℝ)
    (u : PeriodicMesh2D.Cell N → ℝ) :
    refStep .musclNone h s a dt u =
      ScalarMUSCL.stepWithFactor (PeriodicMesh2D.geometry h s) a dt u (PeriodicScalarMUSCL.rawGradient h s u) (fun _ => 1)
        (PeriodicMesh2D.faceOffsets s) := rfl

theorem refStep_musclBJ (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2) (dt : ℝ)
    (u : PeriodicMesh2D.Cell N → ℝ) :
    refStep .musclBJ h s a dt u = PeriodicScalarMUSCL.step h s a dt u := rfl

theorem incidences_refine (h : 2 ≤ N) (s : ℝ) (k : PeriodicMesh2D.Cell N) (j : Fin 4) :
    let actual := incidences (realSeam h s) (PeriodicMesh2D.cellIndex N k) j
    let expected := PeriodicScalarMUSCL.incidences s k j
    actual.1 = PeriodicMesh2D.cellIndex N expected.1 ∧ areaVector actual.2 = expected.2 := by
  have labels := (Periodic.seam_refines h s).1 k
  have east := congrArg Prod.fst ((Periodic.seam_refines h s).2.2 (0, k))
  have west := congrArg Prod.snd ((Periodic.seam_refines h s).2.2 (0, (PeriodicMesh2D.neighbor 0).symm k))
  have north := congrArg Prod.fst ((Periodic.seam_refines h s).2.2 (1, k))
  have south := congrArg Prod.snd ((Periodic.seam_refines h s).2.2 (1, (PeriodicMesh2D.neighbor 1).symm k))
  fin_cases j
  · have lbl := congrArg Prod.fst labels
    simp [incidences, PeriodicScalarMUSCL.incidences]
    exact ⟨lbl, east⟩
  · simpa [incidences, PeriodicScalarMUSCL.incidences] using west
  · have lbl := congrArg Prod.snd labels
    simp [incidences, PeriodicScalarMUSCL.incidences]
    exact ⟨lbl, north⟩
  · simpa [incidences, PeriodicScalarMUSCL.incidences] using south

private theorem solve_refines (d e : Area ℝ) (r t : ℝ)
    (valid : det (areaVector d) (areaVector e) ≠ 0) :
    areaVector (solve d e r t) = gradientOf (areaVector d) (areaVector e) r t valid := rfl

theorem rawGradients_refine (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    areaVector (FV.Reconstruction2D.rawGradient (realSeam h s) u.get (PeriodicMesh2D.cellIndex N k)) =
      PeriodicScalarMUSCL.rawGradient h s (read u) k := by
  let i := PeriodicMesh2D.cellIndex N k
  let seam := realSeam h s
  let d := seam.displacements[i]
  have dp : (areaVector d.1, areaVector d.2) = PeriodicMesh2D.displacements s k :=
    (Periodic.seam_refines h s).2.1 k
  have labels : seam.samples[i] = (PeriodicMesh2D.cellIndex N (PeriodicMesh2D.sampleLabels k).1, PeriodicMesh2D.cellIndex N (PeriodicMesh2D.sampleLabels k).2) :=
    (Periodic.seam_refines h s).1 k
  have valid : det (areaVector d.1) (areaVector d.2) ≠ 0 := by
    change det (areaVector d.1, areaVector d.2).1 (areaVector d.1, areaVector d.2).2 ≠ 0
    rw [dp]
    exact PeriodicMesh2D.displacement_det_ne h s k
  change areaVector (solve d.1 d.2 (u[(seam.samples[i]).1] - u[i]) (u[(seam.samples[i]).2] - u[i])) = _
  have hd := congrArg (fun (l : Fin (N * N) × Fin (N * N)) => u.get l.1 - u.get i) labels
  have he := congrArg (fun (l : Fin (N * N) × Fin (N * N)) => u.get l.2 - u.get i) labels
  change areaVector (solve d.1 d.2 (u.get (seam.samples[i]).1 - u.get i)
    (u.get (seam.samples[i]).2 - u.get i)) = _
  rw [hd, he, solve_refines _ _ _ _ valid]
  unfold PeriodicScalarMUSCL.rawGradient gradientAt gradientOf
  have d₁ : areaVector d.1 = (PeriodicMesh2D.displacements s k).1 := congrArg Prod.fst dp
  have d₂ : areaVector d.2 = (PeriodicMesh2D.displacements s k).2 := congrArg Prod.snd dp
  rw [d₁, d₂]
  rfl

private theorem minScalar_real (a b : ℝ) : minScalar a b = min a b := by
  change -max (-a) (-b) = min a b
  rcases le_total a b with h | h
  · rw [max_eq_left (neg_le_neg h), min_eq_left h, neg_neg]
  · rw [max_eq_right (neg_le_neg h), min_eq_right h, neg_neg]

private theorem dotPair_real (a b : Area ℝ) : dotPair a b = dot (areaVector a) (areaVector b) := by
  simp [dotPair, dot, areaVector, Fin.sum_univ_two]

private theorem candidate_real (lo u hi δ : ℝ) :
    candidate 1 lo u hi δ = ScalarMUSCL.candidate lo u hi δ := by
  simp [candidate, ScalarMUSCL.candidate, minScalar_real]

theorem factors_refine (h : 2 ≤ N) (s : ℝ) (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    let i := PeriodicMesh2D.cellIndex N k
    FV.Reconstruction2D.barthJespersen 1 (realSeam h s) u.get i
      (FV.Reconstruction2D.rawGradient (realSeam h s) u.get i) =
      PeriodicScalarMUSCL.factor h s (read u) k := by
  let i := PeriodicMesh2D.cellIndex N k
  let seam := realSeam h s
  let inc := incidences seam i
  have vals : (fun j => u[(inc j).1]) = fun j => read u (PeriodicScalarMUSCL.incidences s k j).1 := by
    funext j
    exact congrArg u.get (incidences_refine h s k j).1
  have proj (j : Fin 4) :
      dotPair (FV.Reconstruction2D.rawGradient seam u.get i) (inc j).2 =
        dot (PeriodicScalarMUSCL.rawGradient h s (read u) k) (PeriodicScalarMUSCL.incidences s k j).2 := by
    rw [dotPair_real, rawGradients_refine h s u k, (incidences_refine h s k j).2]
  change minFour (fun j => candidate 1
    (minScalar u[i] (minFour fun z => u[(inc z).1])) u[i]
    (Scalar.max u[i] (maxFour fun z => u[(inc z).1]))
    (dotPair (FV.Reconstruction2D.rawGradient seam u.get i) (inc j).2)) = _
  rw [vals]
  simp only [candidate_real, proj, PeriodicScalarMUSCL.factor, ScalarMUSCL.factorAt,
    ScalarMUSCL.stencilMin, ScalarMUSCL.stencilMax, minFour, maxFour,
    ScalarMUSCL.minFour, ScalarMUSCL.maxFour, minScalar_real, Scalar.max,
    read, i]

private theorem scalePair_real (a : ℝ) (v : Area ℝ) :
    areaVector (scalePair a v) = a • areaVector v := by
  funext j
  fin_cases j <;> rfl

theorem traces_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : PeriodicMesh2D.Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) ()
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (.inl (PeriodicMesh2D.faceIndex N f)) =
      refTraces mode h s (read u) f := by
  let m := realMesh h s
  let seam := realSeam h s
  let G := PeriodicMesh2D.geometry h s
  let j := PeriodicMesh2D.faceIndex N f
  have geo := (Periodic.geometry_refines h s).2 j
  have own : m.interior[j].owner = PeriodicMesh2D.cellIndex N (G.interfaces.tail f) := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, Assembly.Interfaces.reindex, j] using geo.1
  have nbr : m.interior[j].neighbor = PeriodicMesh2D.cellIndex N (G.interfaces.head f) := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, Assembly.Interfaces.reindex, j] using geo.2.1
  have ot : areaVector seam.offsets[j].1 = (PeriodicMesh2D.faceOffsets s f).1 :=
    congrArg Prod.fst ((Periodic.seam_refines h s).2.2 f)
  have oh : areaVector seam.offsets[j].2 = (PeriodicMesh2D.faceOffsets s f).2 :=
    congrArg Prod.snd ((Periodic.seam_refines h s).2.2 f)
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let r := FV.Reconstruction2D.reconstruct m t seam mode 1
  let model := FV.Periodic2D.advectionModel v
  let selected := FV.Periodic2D.stageTraces m t seam model r u
  have sideReading (side : Bool) :
      selected (.inl (j, side)) =
        r u.get (FV.Indexed2D.incidentCell m (.inl (j, side))) (.inl (j, side)) :=
    FV.lift_scalar (m := FV.Indexed2D.mesh m t) model r (FV.Reconstruction2D.stencilCells seam)
      (FV.Indexed2D.cellIndex m t) (FV.Indexed2D.incidenceIndex m t) u.get
      (.inl (j, side)) rfl rfl
  change (selected (.inl (j, false)), selected (.inl (j, true))) = _
  rw [sideReading false, sideReading true]
  dsimp only [r]
  simp only [FV.Reconstruction2D.reconstruct_interior]
  have gradReading (k : PeriodicMesh2D.Cell N) :
      areaVector (FV.Reconstruction2D.rawGradient seam u.get (PeriodicMesh2D.cellIndex N k)) =
        PeriodicScalarMUSCL.rawGradient h s (read u) k := rawGradients_refine h s u k
  have factorReading (k : PeriodicMesh2D.Cell N) :
      FV.Reconstruction2D.barthJespersen 1 seam u.get (PeriodicMesh2D.cellIndex N k)
        (FV.Reconstruction2D.rawGradient seam u.get (PeriodicMesh2D.cellIndex N k)) =
        PeriodicScalarMUSCL.factor h s (read u) k := factors_refine h s u k
  simp only [FV.Indexed2D.incidentCell, Bool.false_eq_true, ite_false, ite_true, own, nbr]
  cases mode with
  | first => exact (refTraces_first h s (read u) f).symm
  | musclNone =>
    simp only [dotPair_real, scalePair_real, ot, oh, gradReading, refTraces,
      ScalarMUSCL.tracesWithFactor, interiorTracesAt, evaluateAt, refFactor, read]
    rfl
  | musclBJ =>
    simp only [dotPair_real, scalePair_real, ot, oh, gradReading, factorReading, refTraces,
      ScalarMUSCL.tracesWithFactor, interiorTracesAt, evaluateAt, refFactor, read]
    rfl

theorem transfers_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (f : PeriodicMesh2D.Face N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let fs := (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
        (FV.Reconstruction2D.reconstruct g t z mode 1) u) (Vector.ofFn Fin.elim0)).1
    fs[PeriodicMesh2D.faceIndex N f] = refFlux mode h s (areaVector v) (read u) f := by
  let g := realMesh h s
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let z := realSeam h s
  let j := PeriodicMesh2D.faceIndex N f
  let selected := FV.Periodic2D.stageTraces g t z (FV.Periodic2D.advectionModel v)
    (FV.Reconstruction2D.reconstruct g t z mode 1) u
  let pair := FV.facePair (m := FV.Indexed2D.mesh g t) (fun (_ : Unit) _ tag _ => Fin.elim0 tag)
    () selected (.inl j)
  have both : pair = _ := traces_refine mode h s v u f
  have areaEq : areaVector g.interior[j].area = (PeriodicMesh2D.geometry h s).interiorArea f := by
    simpa [Mesh2D.geometry, FixedMesh.Geometry.reindex, j] using
      ((Periodic.geometry_refines h s).2 j).2.2
  simp only [FV.Fixed2D.faceArrays, Fin.getElem_fin, Vector.getElem_ofFn]
  change upwind v g.interior[j].area pair.1 pair.2 = _
  rw [both, upwind_refines, areaEq]
  rfl

private theorem geometry_eq_zeroBoundary
    {C I : Type*} (G G' : FixedMesh.Geometry 2 C I (Fin 0))
    (hv : G.volume = G'.volume) (ht : G.interfaces.tail = G'.interfaces.tail)
    (hh : G.interfaces.head = G'.interfaces.head) (ha : G.interiorArea = G'.interiorArea) : G = G' := by
  cases G with
  | mk iface vol area b =>
    cases G' with
    | mk iface' vol' area' b' =>
      have hb : b = b' := funext fun f => f.elim0
      cases hv
      cases ha
      cases hb
      congr 1
      cases iface
      cases iface'
      simp only [Assembly.Interfaces.mk.injEq]
      exact ⟨ht, hh, funext fun f => f.elim0⟩

private theorem realGeometry (h : 2 ≤ N) (s : ℝ) :
    Mesh2D.geometry (realMesh h s) =
      (PeriodicMesh2D.geometry h s).reindex (PeriodicMesh2D.cellIndex N)
        (PeriodicMesh2D.faceIndex N) (Equiv.refl _) := by
  have g := Periodic.geometry_refines h s
  exact geometry_eq_zeroBoundary _ _ (funext g.1) (funext fun f => (g.2 f).1)
    (funext fun f => (g.2 f).2.1) (funext fun f => (g.2 f).2.2)

theorem indexedScatter_eq_scatter {N : Nat} (g : Grid ℝ N)
    (t : FV.Indexed2D.Topology ℝ (N * N) (2 * (N * N)) 0)
    (model : FV.Model ℝ (Area ℝ) ℝ)
    (zero : model.zero = 0) (add : model.add = (· + ·)) (sub : model.sub = (· - ·))
    (inside : Values ℝ (2 * (N * N))) (cell : Fin (N * N)) :
    FV.scatter (m := FV.Indexed2D.mesh g t) model (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → ℝ)) cell =
        (Mesh2D.scatter g inside (Vector.ofFn Fin.elim0))[cell] := by
  let exterior : Values ℝ 0 := Vector.ofFn Fin.elim0
  have faces :
      FV.Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → ℝ) =
        (fun | Sum.inl f => inside[f] | Sum.inr f => exterior[f]) := by
    funext f
    cases f with
    | inl f => rfl
    | inr f => exact f.elim0
  let slots := FV.scatterSlots (m := FV.Indexed2D.mesh g t) model (FV.Indexed2D.cellIndex g t)
    (fun | Sum.inl f => inside[f] | Sum.inr f => exterior[f])
  let archived := Mesh2D.scatter g inside exterior
  have arrays : slots.toArray = archived.toArray :=
    FV.Indexed2D.scatter_eqGeneric g t model zero add sub inside exterior
  have inSlots : cell.val < slots.toArray.size := by simp [slots, FV.Indexed2D.mesh]
  have inArchive : cell.val < archived.toArray.size := by simp [archived]
  have access := congrArg (fun entries : Array ℝ => entries[cell.val]?) arrays
  change slots.toArray[cell.val]? = archived.toArray[cell.val]? at access
  rw [Array.getElem?_eq_getElem inSlots, Array.getElem?_eq_getElem inArchive,
    Vector.getElem_toArray, Vector.getElem_toArray] at access
  simpa only [FV.scatter, FV.Indexed2D.cellIndex, Fin.getElem_fin, faces, slots, archived]
    using Option.some.inj access

theorem residual_refine (mode : Mode) (h : 2 ≤ N) (s : ℝ) (v : Area ℝ)
    (u : Values ℝ (N * N)) (k : PeriodicMesh2D.Cell N) :
    let g := realMesh h s
    let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
    let z := realSeam h s
    let M := FV.Periodic2D.advectionModel v
    let fs := (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
      (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z mode 1) u)
      (Vector.ofFn Fin.elim0)).1
    FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t)
      (FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)) (PeriodicMesh2D.cellIndex N k) =
        refResidual mode h s (areaVector v) (read u) k := by
  let g := realMesh h s
  let t := FV.Periodic2D.generatedTopology N (fun n => (n : ℝ)) s
  let z := realSeam h s
  let M := FV.Periodic2D.advectionModel v
  let fs := (FV.Fixed2D.faceArrays g t (FV.upwind (dotPair v))
    (FV.Periodic2D.stageTraces g t z M (FV.Reconstruction2D.reconstruct g t z mode 1) u)
    (Vector.ofFn Fin.elim0)).1
  let boundary : Values ℝ 0 := Vector.ofFn Fin.elim0
  let c := PeriodicMesh2D.cellIndex N
  let e := PeriodicMesh2D.faceIndex N
  let i := c k
  let value := FV.Indexed2D.faceValues fs.get (Fin.elim0 : Fin 0 → ℝ)
  change FV.scatter (m := FV.Indexed2D.mesh g t) M (FV.Indexed2D.cellIndex g t) value i = _
  rw [indexedScatter_eq_scatter g t M rfl rfl rfl fs i, Mesh2D.scatter_refines, realGeometry h s]
  have interior : (fun j => fs[j]) = refFlux mode h s (areaVector v) (read u) ∘ e.symm := by
    funext j
    obtain ⟨f, rfl⟩ := e.surjective j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      transfers_refine mode h s v u f
  rw [interior]
  have empty : (fun j => boundary[j]) =
      (Fin.elim0 : Fin 0 → ℝ) ∘ (Equiv.refl (Fin 0)).symm := funext fun j => j.elim0
  rw [empty]
  exact FixedMesh.residual_reindex c e (Equiv.refl _) (PeriodicMesh2D.geometry h s).interfaces
    (refFlux mode h s (areaVector v) (read u)) Fin.elim0 k

def amount (h : 2 ≤ N) (s : ℝ) : (PeriodicMesh2D.Cell N → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ k, (PeriodicMesh2D.geometry h s).volume k * u k
  map_add' u v := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem refStep_amount (mode : Mode) (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2)
    (dt : ℝ) (u : PeriodicMesh2D.Cell N → ℝ) :
    amount h s (refStep mode h s a dt u) = amount h s u := by
  let G := PeriodicMesh2D.geometry h s
  exact FixedMesh.step_closed G.interfaces G.volume
    (fun k => (PeriodicMesh2D.volume_geometry h s k).2.2.2) dt u
      (refFlux mode h s a u) Fin.elim0

private theorem refTraces_constant (mode : Mode) (h : 2 ≤ N) (s K : ℝ)
    (f : PeriodicMesh2D.Face N) : refTraces mode h s (fun _ => K) f = (K, K) := by
  unfold refTraces ScalarMUSCL.tracesWithFactor
  rw [PeriodicScalarMUSCL.rawGradient_constant]
  exact interiorTracesAt_zero _ _ _ _ _ (smul_zero ..) (smul_zero ..)

private theorem refStep_constant (mode : Mode) (h : 2 ≤ N) (s : ℝ)
    (a : CFDLean.Vector 2) (dt K : ℝ) :
    refStep mode h s a dt (fun _ => K) = fun _ => K := by
  let G := PeriodicMesh2D.geometry h s
  have hf : refFlux mode h s a (fun _ => K) =
      ScalarAdvection.interiorFlux a G.interfaces G.interiorArea (fun _ => K) := by
    funext f
    change ScalarAdvection.flux a (G.interiorArea f) (refTraces mode h s (fun _ => K) f).1
      (refTraces mode h s (fun _ => K) f).2 = ScalarAdvection.flux a (G.interiorArea f) K K
    rw [refTraces_constant]
  have hb : (Fin.elim0 : Fin 0 → ℝ) =
      ScalarAdvection.boundaryFlux a G.interfaces G.boundaryArea (fun _ => K) (fun _ => K) :=
    funext fun f => f.elim0
  funext k
  apply FixedMesh.step_zero_residual
  unfold refResidual
  rw [hf, hb]
  exact ScalarAdvection.constant_residual a G.interfaces G.interiorArea G.boundaryArea K k
    (PeriodicMesh2D.closure h s k)

theorem refStep_ssp_invariants (mode : Mode) (h : 2 ≤ N) (s : ℝ) (a : CFDLean.Vector 2)
    (dt K : ℝ) (u : PeriodicMesh2D.Cell N → ℝ) :
    let E := refStep mode h s a dt
    (Time.SSP.ssprk2 E (fun _ => K) = (fun _ => K) ∧
      amount h s (Time.SSP.ssprk2 E u) = amount h s u) ∧
    (Time.SSP.ssprk3 E (fun _ => K) = (fun _ => K) ∧
      amount h s (Time.SSP.ssprk3 E u) = amount h s u) := by
  dsimp only
  have hc := refStep_constant mode h s a dt K
  have hm := refStep_amount mode h s a dt
  exact ⟨⟨Time.SSP.ssprk2_fixed _ _ hc, Time.SSP.ssprk2_linear _ _ hm _⟩,
    ⟨Time.SSP.ssprk3_fixed _ _ hc, Time.SSP.ssprk3_linear _ _ hm _⟩⟩

end CFDLean.Exec.Mesh2D.PeriodicMUSCL

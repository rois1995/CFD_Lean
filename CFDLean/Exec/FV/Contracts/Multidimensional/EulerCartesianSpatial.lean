import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianMuscl

/-! One set of selected Cartesian traces supplies both the Euler transfer and exact CFL audit. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)
open CartesianEuler (State)
open scoped CFDLean.Exec.E1.Interval

variable {α : Type} {p n : Nat}

def eulerCartesianPlainPoints [Scalar α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0) (seam : Mesh2D.Periodic.SeamData α n)
    (m : Model α (Area α) (State α)) (reconstruction : Option (ScalarReconstruction (Indexed2D.mesh grid t)))
    (u : Values (State α) (n * n)) : Values (EulerFacePoints α) (2 * (n * n)) :=
  CartesianEuler.withTraces grid t m reconstruction (Reconstruction2D.stencilCells seam) u fun read =>
    Vector.ofFn fun f => (Vector.replicate 3 (read (.inl (f, false))), Vector.replicate 3 (read (.inl (f, true))))

def eulerCartesianPoints [Scalar α] [ScalarSign α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0) (seam : Mesh2D.Periodic.SeamData α n)
    (method : CartesianEuler.Method) (m : Model α (Area α) (State α))
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values (State α) (n * n)) :
    Values (EulerFacePoints α) (2 * (n * n)) :=
  match method with
  | .firstOrder => eulerCartesianPlainPoints grid t seam m none u
  | .vanLeer => eulerCartesianPlainPoints grid t seam m (some (Reconstruction2D.directional grid t .vanLeer)) u
  | .weno => CartesianWeno.faceSamples grid (CartesianEuler.components α) m.testAdmissible epsilon rule u

def eulerCartesianTransfers [Scalar α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0) (method : CartesianEuler.Method)
    (m : Model α (Area α) (State α)) (rule : CartesianWeno.Quadrature α)
    (points : Values (EulerFacePoints α) (2 * (n * n))) :
    Values (State α) (2 * (n * n)) :=
  match method with
  | .weno => CartesianWeno.integratedTransfers grid m (rusanov m (1 / 2)) rule points
  | _ => Vector.ofFn fun f =>
      let (l, r) := points.get f
      rusanov m (1 / 2) grid.interior[f].area (l.get 0) (r.get 0)

def eulerCartesianCoefficients [Scalar α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0) (method : CartesianEuler.Method)
    (m : Model α (Area α) (State α)) (points : Values (EulerFacePoints α) (2 * (n * n))) :
    Values α (2 * (n * n)) :=
  Vector.ofFn fun f =>
    let speed := m.speed grid.interior[f].area
    let l := (points.get f).1
    let r := (points.get f).2
    match method with
    | .weno => CartesianWeno.foldFaceRate (M := Id) speed l r
    | _ => speed (l.get 0) (r.get 0)

theorem eulerCartesianTransfers_eq_shared [Scalar α] [ScalarSign α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0) (seam : Mesh2D.Periodic.SeamData α n)
    (method : CartesianEuler.Method) (m : Model α (Area α) (State α))
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values (State α) (n * n)) :
    eulerCartesianTransfers grid method m rule (eulerCartesianPoints grid t seam method m epsilon rule u) =
      CartesianEuler.faceTransfers grid t seam method m epsilon rule u := by
  have replicated (x : State α) : (Vector.replicate 3 x).get 0 = x := by
    change (Vector.replicate 3 x)[0] = x
    rw [Vector.getElem_replicate]
  cases method
  · apply Vector.ext
    intro i hi
    simp only [eulerCartesianTransfers, eulerCartesianPoints, eulerCartesianPlainPoints, CartesianEuler.faceTransfers,
      CartesianEuler.withTraces, Fixed2D.faceArrays, Vector.getElem_ofFn, ofFn_get, replicated]
    rfl
  · apply Vector.ext
    intro i hi
    simp only [eulerCartesianTransfers, eulerCartesianPoints, eulerCartesianPlainPoints, CartesianEuler.faceTransfers,
      CartesianEuler.withTraces, LiftedTraces.use, Fixed2D.faceArrays, Vector.getElem_ofFn, ofFn_get, replicated]
    rfl
  · rfl

abbrev EulerFacePointsFits (x : EulerFacePoints (Eval p)) (y : EulerFacePoints ℝ) : Prop :=
  RelatedValues EulerCartesianFits x.1 y.1 ∧ RelatedValues EulerCartesianFits x.2 y.2

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}

theorem eulerCartesianTransfers_related {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianEuler.Method)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values (EulerFacePoints (Eval p)) (2 * (n * n))}
    {v : Values (EulerFacePoints ℝ) (2 * (n * n))} (held : RelatedValues EulerFacePointsFits u v) :
    RelatedValues EulerCartesianFits (eulerCartesianTransfers left method (intervalEulerCartesianModel gamma) rule u)
      (eulerCartesianTransfers right method (realEulerCartesianModel g) exactRule v) := by
  intro f
  cases method
  · simp only [eulerCartesianTransfers, Fin.getElem_fin, Vector.getElem_ofFn]
    exact eulerCartesianTransfer_fits hg (geometry.area f) ((held f).1 0) ((held f).2 0)
  · simp only [eulerCartesianTransfers, Fin.getElem_fin, Vector.getElem_ofFn]
    exact eulerCartesianTransfer_fits hg (geometry.area f) ((held f).1 0) ((held f).2 0)
  · simp only [eulerCartesianTransfers, CartesianWeno.integratedTransfers, Fin.getElem_fin, Vector.getElem_ofFn]
    exact integrate_related quadrature (held f).1 (held f).2 (eulerCartesianZero_fits gamma g)
      (eulerCartesianAdd_fits gamma g) (eulerCartesianScale_fits gamma g) (eulerCartesianTransfer_fits hg (geometry.area f))

theorem eulerCartesianCoefficients_related {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianEuler.Method)
    {u : Values (EulerFacePoints (Eval p)) (2 * (n * n))}
    {v : Values (EulerFacePoints ℝ) (2 * (n * n))} (held : RelatedValues EulerFacePointsFits u v) :
    RelatedValues Eval.Fits (eulerCartesianCoefficients left method (intervalEulerCartesianModel gamma) u)
      (eulerCartesianCoefficients right method (realEulerCartesianModel g) v) := by
  intro f
  cases method
  · simp only [eulerCartesianCoefficients, Fin.getElem_fin, Vector.getElem_ofFn]
    exact eulerCartesianSpeed_fits hg (geometry.area f) ((held f).1 0) ((held f).2 0)
  · simp only [eulerCartesianCoefficients, Fin.getElem_fin, Vector.getElem_ofFn]
    exact eulerCartesianSpeed_fits hg (geometry.area f) ((held f).1 0) ((held f).2 0)
  · simp only [eulerCartesianCoefficients, Fin.getElem_fin, Vector.getElem_ofFn, CartesianWeno.foldFaceRate_pure]
    apply finFoldl_related _ _ _ _ (evalNat_fits 0)
    intro k _ _ fit
    exact Eval.fitsMax fit (eulerCartesianSpeed_fits hg (geometry.area f) ((held f).1 k) ((held f).2 k))

theorem eulerCartesianAdvance_related {gamma : Eval p} {g : ℝ}
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (geometry : GeometryRelation Eval.Fits left right) {dt : Eval p} {step : ℝ} (ht : dt.Fits step)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (states : RelatedValues EulerCartesianFits u v)
    {fs : Values (State (Eval p)) (2 * (n * n))} {gs : Values (State ℝ) (2 * (n * n))}
    (faces : RelatedValues EulerCartesianFits fs gs) :
    RelatedValues EulerCartesianFits
      (Fixed2D.advanceFromTransfers left lt (intervalEulerCartesianModel gamma) 1 dt u fs (Vector.ofFn Fin.elim0))
      (Fixed2D.advanceFromTransfers right rt (realEulerCartesianModel g) 1 step v gs (Vector.ofFn Fin.elim0)) := by
  let ml := intervalEulerCartesianModel gamma
  let mr := realEulerCartesianModel g
  let : Zero (State (Eval p)) := ⟨ml.zero⟩
  let : Zero (State ℝ) := ⟨mr.zero⟩
  let : Add (State (Eval p)) := ⟨ml.add⟩
  let : Add (State ℝ) := ⟨mr.add⟩
  let : Sub (State (Eval p)) := ⟨ml.sub⟩
  let : Sub (State ℝ) := ⟨mr.sub⟩
  exact advance_related lt rt ml mr rfl rfl rfl rfl rfl rfl geometry 1 1 ht states faces
    (eulerCartesianZero_fits gamma g) (eulerCartesianAdd_fits gamma g) (eulerCartesianSub_fits gamma g)
    Eval.fitsDiv (eulerCartesianScale_fits gamma g)

end CFDLean.Exec.FV.Contracts.Multidimensional

import CFDLean.Exec.FV.Contracts.Multidimensional.DirectionalNeighbors
import CFDLean.Exec.E1.IntervalLimiter
import CFDLean.Exec.FV.CartesianBurgers
import CFDLean.Exec.FV.Contracts.Multidimensional.WenoFaces

/-! Spatial enclosure of the ordinary periodic Cartesian Burgers profiles. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

/-- Audit the actual directional van Leer test at a used face endpoint. -/
def directionalAudit (u : Fin (n * n) → Eval p) (c : Fin (n * n)) (f : Fin (2 * (n * n))) :
    Except Failure Unit :=
  let (before, after) := Reconstruction2D.directionalNeighbors c f
  auditSign ((u c - u before) * (u after - u c))

theorem directional_vanLeer_fits
    {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0} {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    {u : Fin (n * n) → Eval p} {v : Fin (n * n) → ℝ}
    (states : ∀ i, (u i).Fits (v i)) (c : Fin (n * n)) (f : Fin (2 * (n * n))) (s : Bool)
    (audited : directionalAudit u c f = .ok ()) :
    (Reconstruction2D.directional left lt .vanLeer u c (.inl (f, s))).Fits
      (Reconstruction2D.directional right rt .vanLeer v c (.inl (f, s))) := by
  let sides := Reconstruction2D.directionalNeighbors c f
  have x := Eval.fitsSub (states c) (states sides.1)
  have y := Eval.fitsSub (states sides.2) (states c)
  have slope := limiterSlope_fits (L := .vanLeer) x y
    (fun _ => auditSign_agrees (Eval.fitsMul x y) audited)
  have increment := Eval.fitsDiv slope (evalNat_fits 2)
  cases s
  · exact Eval.fitsAdd (states c) increment
  · exact Eval.fitsSub (states c) increment

private theorem burgersFlux_fits {a : Eval p} {x : ℝ} (h : a.Fits x) :
    (Scalar.burgersFlux a).Fits (Scalar.burgersFlux x) := Eval.fitsDiv (Eval.fitsMul h h) (evalNat_fits 2)

theorem burgersTransfer_fits {a : Area (Eval p)} {b : Area ℝ} {l r : Eval p} {x y : ℝ}
    (ar : a.1.Fits b.1 ∧ a.2.Fits b.2) (hl : l.Fits x) (hr : r.Fits y) :
    (Periodic2D.burgersTransfer a l r).Fits (Periodic2D.burgersTransfer b x y) := by
  simp only [Periodic2D.burgersTransfer, Instances.burgersDiagonalTransfer_apply]
  have area := Eval.fitsAdd ar.1 ar.2
  have central := Eval.fitsDiv (Eval.fitsAdd (burgersFlux_fits hl) (burgersFlux_fits hr)) (evalNat_fits 2)
  have waves := Eval.fitsMul (Eval.fitsAbs area) (Eval.fitsMax (Eval.fitsAbs hl) (Eval.fitsAbs hr))
  exact Eval.fitsSub (Eval.fitsMul area central)
    (Eval.fitsMul (Eval.fitsDiv waves (evalNat_fits 2)) (Eval.fitsSub hr hl))

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}

theorem stageTraces_scalar {α : Type} [Scalar α]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0) (seam : Mesh2D.Periodic.SeamData α n)
    (r : ScalarReconstruction (Indexed2D.mesh grid t)) (u : Values α (n * n))
    (i : Indexed2D.Incidence (2 * (n * n)) 0) :
    Periodic2D.stageTraces grid t seam Periodic2D.burgersModel r u i =
      r u.get (Indexed2D.incidentCell grid i) i := by
  let m := Indexed2D.mesh grid t
  let model : Model α m.Area α := Periodic2D.burgersModel
  change lift (m := m) model (scalarComponents α) r (Reconstruction2D.stencilCells seam)
    (Indexed2D.cellIndex grid t) (Indexed2D.incidenceIndex grid t) u.get i =
    r u.get (Indexed2D.incidentCell grid i) i
  rw [lift_scalar (m := m) model r (Reconstruction2D.stencilCells seam)
    (Indexed2D.cellIndex grid t) (Indexed2D.incidenceIndex grid t) u.get i rfl rfl]

private theorem reconstructed_burgers_faces
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    (geometry : GeometryRelation Eval.Fits left right)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)}
    (lr : ScalarReconstruction (Indexed2D.mesh left lt)) (rr : ScalarReconstruction (Indexed2D.mesh right rt))
    (reconstruct : ∀ (c : Fin (n * n)) (f : Fin (2 * (n * n))) (s : Bool),
      (lr u.get c (.inl (f, s))).Fits (rr v.get c (.inl (f, s)))) :
    RelatedValues Eval.Fits
      (Fixed2D.faceArrays left lt Periodic2D.burgersTransfer
        (Periodic2D.stageTraces left lt ls Periodic2D.burgersModel lr u) (Vector.ofFn Fin.elim0)).1
      (Fixed2D.faceArrays right rt Periodic2D.burgersTransfer
        (Periodic2D.stageTraces right rt rs Periodic2D.burgersModel rr v) (Vector.ofFn Fin.elim0)).1 := by
  intro f
  simp only [Fixed2D.faceArrays, Fin.getElem_fin, Vector.getElem_ofFn]
  apply burgersTransfer_fits (geometry.area f)
  · simp only [stageTraces_scalar, Indexed2D.incidentCell, ← geometry.owner f]
    exact reconstruct _ f false
  · simp only [stageTraces_scalar, Indexed2D.incidentCell, ← geometry.neighbor f]
    exact reconstruct _ f true

/-- All three transfers use the unchanged shared face reconstruction and flux. -/
theorem burgersFaceTransfers_fits
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianBurgers.Reconstruction)
    {e : Eval p} {epsilon : ℝ} (he : e.Fits epsilon)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)}
    (states : RelatedValues Eval.Fits u v)
    (audit : method = .vanLeer → ∀ c f, directionalAudit u.get c f = .ok ()) :
    RelatedValues Eval.Fits
      (CartesianBurgers.faceTransfers left lt ls method (fun _ => true) e rule u)
      (CartesianBurgers.faceTransfers right rt rs method (fun _ => true) epsilon exactRule v) := by
  cases method
  · exact reconstructed_burgers_faces lt rt ls rs geometry _ _ (fun c _ _ => states c)
  · exact reconstructed_burgers_faces lt rt ls rs geometry _ _
      (fun c f s => directional_vanLeer_fits lt rt states c f s (audit rfl c f))
  · have samples := faceSamples_related scalarComponents_related geometry he quadrature states
      (fun _ => true) (fun _ => true) (fun _ _ =>
        (Array.all_eq_true'.2 (fun _ _ => rfl)).trans (Array.all_eq_true'.2 (fun _ _ => rfl)).symm)
    intro f
    simp only [CartesianBurgers.faceTransfers, CartesianWeno.integratedTransfers, Fin.getElem_fin, Vector.getElem_ofFn]
    exact integrate_related quadrature (samples f).1 (samples f).2 (evalNat_fits 0)
      Eval.fitsAdd Eval.fitsMul (burgersTransfer_fits (geometry.area f))

/-- The conservative advance preserves the dyadic enclosure for each cell. -/
theorem burgersForward_fits
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianBurgers.Reconstruction)
    {e dt : Eval p} {epsilon step : ℝ} (he : e.Fits epsilon) (hd : dt.Fits step)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)}
    (states : RelatedValues Eval.Fits u v)
    (audit : method = .vanLeer → ∀ c f, directionalAudit u.get c f = .ok ()) :
    RelatedValues Eval.Fits
      (CartesianBurgers.forward left lt ls method (fun _ => true) e rule dt u)
      (CartesianBurgers.forward right rt rs method (fun _ => true) epsilon exactRule step v) :=
  advance_related lt rt Periodic2D.burgersModel Periodic2D.burgersModel rfl rfl rfl rfl rfl rfl geometry 1 1 hd states
    (burgersFaceTransfers_fits lt rt ls rs geometry method he quadrature states audit)
    (evalNat_fits 0) Eval.fitsAdd Eval.fitsSub Eval.fitsDiv Eval.fitsMul

end CFDLean.Exec.FV.Contracts.Multidimensional

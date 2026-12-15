import CFDLean.Exec.FV.Contracts.Multidimensional.MaterializedTraces
import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersSpatial
import CFDLean.Exec.FV.Contracts.Multidimensional.Checks

/-! Cartesian Burgers CFL coefficients computed from the same used traces as the advance. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)
open scoped CFDLean.Exec.E1.Interval

variable {α : Type} {p n : Nat}

def burgersCoefficients [Scalar α] [ScalarSign α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (topology : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData α n) (method : CartesianBurgers.Reconstruction)
    (epsilon : α) (rule : CartesianWeno.Quadrature α) (u : Values α (n * n)) :
    Values α (2 * (n * n)) :=
  let model : Model α (Area α) α := Periodic2D.burgersModel
  let ofTraces (reconstruct : ScalarReconstruction (Indexed2D.mesh grid topology)) :=
    Periodic2D.withStageTraces grid topology seam model reconstruct u fun traces =>
      Vector.ofFn fun f => Mesh2D.PeriodicBurgers.dissipation grid.interior[f].area
        (traces (.inl (f, false))) (traces (.inl (f, true)))
  match method with
  | .firstOrder => ofTraces firstOrder
  | .vanLeer => ofTraces (Reconstruction2D.directional grid topology .vanLeer)
  | .weno =>
    let samples := CartesianWeno.faceSamples grid (scalarComponents α) (fun _ => true) epsilon rule u
    Vector.ofFn fun f => CartesianWeno.foldFaceRate (M := Id) (model.speed grid.interior[f].area)
      samples[f].1 samples[f].2

theorem burgersSpeed_fits {a : Area (Eval p)} {b : Area ℝ} {l r : Eval p} {x y : ℝ}
    (ar : a.1.Fits b.1 ∧ a.2.Fits b.2) (hl : l.Fits x) (hr : r.Fits y) :
    (Periodic2D.burgersModel.speed a l r).Fits (Periodic2D.burgersModel.speed b x y) :=
  Eval.fitsMul (Eval.fitsAbs (Eval.fitsAdd ar.1 ar.2)) (Eval.fitsMax (Eval.fitsAbs hl) (Eval.fitsAbs hr))

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}

theorem burgersCoefficients_fits
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianBurgers.Reconstruction)
    {e : Eval p} {epsilon : ℝ} (he : e.Fits epsilon)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)}
    (states : RelatedValues Eval.Fits u v)
    (audit : method = .vanLeer → ∀ c f, directionalAudit u.get c f = .ok ()) (f : Fin (2 * (n * n))) :
    ((burgersCoefficients left lt ls method e rule u).get f).Fits
      ((burgersCoefficients right rt rs method epsilon exactRule v).get f) := by
  have traced (lr : ScalarReconstruction (Indexed2D.mesh left lt)) (rr : ScalarReconstruction (Indexed2D.mesh right rt))
      (h : ∀ c s, (lr u.get c (.inl (f, s))).Fits (rr v.get c (.inl (f, s)))) :
      let l := Periodic2D.stageTraces left lt ls Periodic2D.burgersModel lr u
      let r := Periodic2D.stageTraces right rt rs Periodic2D.burgersModel rr v
      (Mesh2D.PeriodicBurgers.dissipation left.interior[f].area (l (.inl (f, false))) (l (.inl (f, true)))).Fits
        (Mesh2D.PeriodicBurgers.dissipation right.interior[f].area (r (.inl (f, false))) (r (.inl (f, true)))) := by
    apply burgersSpeed_fits (geometry.area f)
    · simp only [stageTraces_scalar, Indexed2D.incidentCell, ← geometry.owner f]
      exact h _ false
    · simp only [stageTraces_scalar, Indexed2D.incidentCell, ← geometry.neighbor f]
      exact h _ true
  cases method
  · simpa only [burgersCoefficients, Periodic2D.withStageTraces_eq, ofFn_get] using
      traced firstOrder firstOrder (fun c _ => states c)
  · simpa only [burgersCoefficients, Periodic2D.withStageTraces_eq, ofFn_get] using
      traced (Reconstruction2D.directional left lt .vanLeer) (Reconstruction2D.directional right rt .vanLeer)
        (fun c s => directional_vanLeer_fits lt rt states c f s (audit rfl c f))
  · have samples := faceSamples_related scalarComponents_related geometry he quadrature states
      (fun _ => true) (fun _ => true) (fun _ _ =>
        (Array.all_eq_true'.2 (fun _ _ => rfl)).trans (Array.all_eq_true'.2 (fun _ _ => rfl)).symm)
    simp only [burgersCoefficients, ofFn_get, CartesianWeno.foldFaceRate_pure]
    apply finFoldl_related _ _ _ _ (evalNat_fits 0)
    intro i a b fit
    exact Eval.fitsMax fit (burgersSpeed_fits (geometry.area f) ((samples f).1 i) ((samples f).2 i))

end CFDLean.Exec.FV.Contracts.Multidimensional

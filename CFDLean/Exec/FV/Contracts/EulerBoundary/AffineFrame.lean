import CFDLean.Exec.FV.AffineChart
import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.FV.Contracts.EulerBoundary.Geometry

/-! Exact affine changes of chart for ordered tensor geometry. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area Values)
open scoped E1

structure QuadFrame where
  origin : Point
  column : Point
  row : Point

def QuadFrame.determinant (f : QuadFrame) : ℚ := f.column.1 * f.row.2 - f.row.1 * f.column.2

def QuadFrame.toPhysical (f : QuadFrame) (q : Point) : Point :=
  ((f.origin.1 + f.column.1*q.1) + f.row.1*q.2,
    (f.origin.2 + f.column.2*q.1) + f.row.2*q.2)

def QuadFrame.toLogical (f : QuadFrame) (p : Point) : Point :=
  let x := p.1-f.origin.1
  let y := p.2-f.origin.2
  ((f.row.2*x-f.row.1*y)/f.determinant, (f.column.1*y-f.column.2*x)/f.determinant)

def QuadFrame.cofactor (f : QuadFrame) (area : Area ℚ) : Area ℚ :=
  (f.row.2*area.1-f.column.2*area.2, f.column.1*area.2-f.row.1*area.1)

def QuadFrame.pullArea (f : QuadFrame) (area : Area ℚ) : Area ℚ :=
  ((f.column.1*area.1+f.column.2*area.2)/f.determinant,
    (f.row.1*area.1+f.row.2*area.2)/f.determinant)

theorem QuadFrame.physical_logical (f : QuadFrame) (h : f.determinant ≠ 0) (p : Point) :
    f.toPhysical (f.toLogical p) = p := by
  apply Prod.ext <;> simp only [toPhysical, toLogical] <;> field_simp [h] <;>
    unfold determinant <;> ring

theorem QuadFrame.area_logical (f : QuadFrame) (h : f.determinant ≠ 0) (area : Area ℚ) :
    f.cofactor (f.pullArea area) = area := by
  apply Prod.ext <;> simp only [cofactor, pullArea] <;> field_simp [h] <;>
    unfold determinant <;> ring

def QuadFrame.mapEdge (f : QuadFrame) (e : Edge) : Edge :=
  ⟨f.toPhysical e.start, f.toPhysical e.finish⟩

theorem affine_quad_area_map (frame : QuadFrame) (edge : Edge) :
    (frame.mapEdge edge).outward = frame.cofactor edge.outward := by
  apply Prod.ext <;> simp only [QuadFrame.mapEdge, Edge.outward, QuadFrame.toPhysical,
    QuadFrame.cofactor] <;> ring

theorem affine_quad_volume (frame : QuadFrame) (q : Quad) :
    quadVolume (frame.toPhysical ∘ q) = frame.determinant * quadVolume q := by
  simp only [quadVolume, crossTerm, edgeOf, Function.comp_apply,
    QuadFrame.toPhysical, QuadFrame.determinant]
  rw [show (0 : Fin 4) + 1 = 1 by decide, show (1 : Fin 4) + 1 = 2 by decide,
    show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide]
  ring

theorem affine_sample_moment_transport (frame : QuadFrame) (x y : Point) (t : ℚ) :
    frame.toPhysical ((1-t)*x.1 + t*y.1, (1-t)*x.2 + t*y.2) =
      let p := frame.toPhysical x
      let q := frame.toPhysical y
      ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2) := by
  apply Prod.ext <;> simp only [QuadFrame.toPhysical] <;> ring

theorem affine_barth_jespersen_projection (frame : QuadFrame) (h : frame.determinant ≠ 0)
    (g x y : Point) :
    let p := frame.toPhysical x
    let q := frame.toPhysical y
    let physicalGradient :=
      ((frame.row.2*g.1-frame.column.2*g.2)/frame.determinant,
        (frame.column.1*g.2-frame.row.1*g.1)/frame.determinant)
    physicalGradient.1*(q.1-p.1) + physicalGradient.2*(q.2-p.2) =
      g.1*(y.1-x.1) + g.2*(y.2-x.2) := by
  dsimp only [QuadFrame.toPhysical]
  field_simp [h]
  unfold QuadFrame.determinant
  ring

theorem affine_chart_common_point (frame : QuadFrame) (chart : AffineChart)
    (owner neighbor : Nat) (area : Area ℚ) (axis : ChartAxis) (upper : Bool) (x : ℚ)
    (checked : chart.interiorSide owner neighbor area = some (axis, upper)) :
    (chart.facePoint id owner axis upper x).map frame.toPhysical =
      (chart.facePoint id neighbor axis (!upper) x).map frame.toPhysical :=
  congrArg (·.map frame.toPhysical) (chart.interiorSide_commonPoint id owner neighbor area axis upper x checked)

def QuadFrame.pullMesh {n ni nb : Nat} (frame : QuadFrame) (mesh : Mesh2D.Mesh ℚ n ni nb) :
    Mesh2D.Mesh ℚ n ni nb :=
  ⟨mesh.volume.map (· / frame.determinant),
    mesh.interior.map fun f => ⟨f.owner, f.neighbor, f.distinct, frame.pullArea f.area⟩,
    mesh.boundary.map fun (owner, area) => (owner, frame.pullArea area)⟩

def cyclicQuad (v : Values Point 4) (offset : Fin 4) : Values Point 4 :=
  Vector.ofFn fun i => v[i + offset]

def legacyQuadOffset (v : Values Point 4) : Option (Fin 4) :=
  (List.finRange 4).find? fun offset => decide (IsShearedCell (cyclicQuad v offset).get)

def QuadFrame.fromQuad (v : Values Point 4) : QuadFrame :=
  let start := (List.finRange 4).foldl (fun (i : Fin 4) j =>
    if v[j].1 < v[i].1 || (v[j].1 == v[i].1 && v[j].2 < v[i].2) then j else i) 0
  let o := v[start]
  let r := v[start + 1]
  let t := v[start + 3]
  ⟨o, (r.1-o.1, r.2-o.2), (t.1-o.1, t.2-o.2)⟩

end CFDLean.Exec.FV.Contracts.EulerBoundary

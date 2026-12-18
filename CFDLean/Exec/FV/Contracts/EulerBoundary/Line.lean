import CFDLean.Exec.FV.Contracts.EulerBoundary.Geometry
import CFDLean.Exec.FV.Contracts.EulerBoundary.Wall
import CFDLean.Exec.FV.Instances.Euler

/-! A bounded line in the shared indexed FV mesh and Euler coordinates. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area Values)
open Mesh2D.Euler (physical waveSpeed)
open Multidimensional (embedEulerLine embedEulerLine_pressure embedEulerLine_density)

def lineRecords {α : Type} [Zero α] [OfNat α 1] [Neg α] (n : Nat) (dx : α) :
    Mesh2D.Mesh α (n + 1) n 2 where
  volume := Vector.replicate _ dx
  interior := Vector.ofFn fun f =>
    ⟨f.castSucc, f.succ, by intro h; have := congrArg Fin.val h; simp at this, (1, 0)⟩
  boundary := #v[(0, (-1, 0)), (Fin.last n, (1, 0))]

def lineTopology {α : Type} [Zero α] {n : Nat} (point : Fin (n + 2) → α) :
    Indexed2D.Topology α (n + 1) n 2 where
  Node := Fin (n + 2)
  Edge := Fin (n + 2)
  nodePosition := fun i => (point i, 0)
  cellNodes := fun i => #[i.castSucc, i.succ]
  faceEdges := fun
    | .inl i => #[i.succ.castSucc]
    | .inr i => #[if i = 0 then 0 else Fin.last (n + 1)]

def liftLineState {α : Type} [Zero α] (u : FV1D.EulerState α) : Mesh2D.Euler.State α :=
  Mesh2D.Euler.state (u 0) (u 1) 0 (u 2)

theorem liftLineState_real : liftLineState (α := ℝ) = embedEulerLine := rfl

theorem lineEulerEmbedding_agrees (gamma area : ℝ) (u : FV1D.EulerState ℝ) :
    Mesh2D.Euler.physical gamma (area, 0) (embedEulerLine u) =
      embedEulerLine ((Instances.euler gamma Real.sqrt).flux area u) := by
  let p := FV1D.pressure 1 2 gamma u
  have hn : Mesh2D.Euler.normalMomentum (embedEulerLine u) (area, 0) = u 1 * area := by
    change u 1 * area + 0 * 0 = _
    ring
  unfold Mesh2D.Euler.physical
  rw [embedEulerLine_pressure, hn]
  funext k
  fin_cases k
  · change u 1 * area = area * u 1
    ring
  · change u 1 * (u 1 * area / u 0) + p * area = area * (u 1 * (u 1 / u 0) + p)
    ring
  · change 0 * (u 1 * area / u 0) + p * 0 = 0
    ring
  · change (u 2 + p) * (u 1 * area / u 0) = area * ((u 2 + p) * (u 1 / u 0))
    ring

theorem lineEulerEmbedding_speed (gamma area : ℝ) (l r : FV1D.EulerState ℝ) :
    Mesh2D.Euler.waveSpeed gamma abs Real.sqrt max (area, 0) (embedEulerLine l) (embedEulerLine r) =
      (Instances.euler gamma Real.sqrt).speed area l r := by
  let sound := fun u : FV1D.EulerState ℝ => Real.sqrt (gamma * FV1D.pressure 1 2 gamma u / u 0)
  let length := Real.sqrt (area*area + (0 : ℝ)*0)
  let endpoint := fun u : FV1D.EulerState ℝ => |u 1 / u 0| + sound u
  have hn (u : FV1D.EulerState ℝ) :
      Mesh2D.Euler.normalMomentum (embedEulerLine u) (area, 0) = u 1*area := by
    change u 1*area + 0*0 = _
    ring
  have hlen : length = |area| := by
    change Real.sqrt (area*area + (0 : ℝ)*0) = _
    rw [mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  have h (u : FV1D.EulerState ℝ) :
      |u 1 * area / u 0| + sound u * length = |area| * endpoint u := by
    rw [hlen]
    have div : u 1 * area / u 0 = (u 1 / u 0) * area := by ring
    rw [div, abs_mul]
    dsimp only [endpoint]
    ring
  simp only [Mesh2D.Euler.waveSpeed, embedEulerLine_pressure, hn, embedEulerLine_density]
  change max (|l 1 * area / l 0| + sound l * length) (|r 1 * area / r 0| + sound r * length) =
    |area| * max (endpoint l) (endpoint r)
  rw [h, h, mul_max_of_nonneg _ _ (abs_nonneg area)]

theorem lineEulerEmbedding_rusanov (gamma area : ℝ) (l r : FV1D.EulerState ℝ) :
    Mesh2D.Euler.flux gamma abs Real.sqrt max (area, 0) (embedEulerLine l) (embedEulerLine r) =
      embedEulerLine (rusanov (Instances.euler gamma Real.sqrt) (1/2) area l r) := by
  change (1/2 : ℝ) • (physical gamma (area, 0) (embedEulerLine l) +
    physical gamma (area, 0) (embedEulerLine r)) -
      (waveSpeed gamma abs Real.sqrt max (area, 0) (embedEulerLine l) (embedEulerLine r) * (1/2)) •
        (embedEulerLine r - embedEulerLine l) =
    embedEulerLine ((1/2 : ℝ) • ((Instances.euler gamma Real.sqrt).flux area l +
      (Instances.euler gamma Real.sqrt).flux area r) -
        ((Instances.euler gamma Real.sqrt).speed area l r * (1/2)) • (r - l))
  rw [lineEulerEmbedding_agrees, lineEulerEmbedding_agrees, lineEulerEmbedding_speed]
  simp only [map_sub, map_smul, map_add]

variable {n ni nb : Nat}

private theorem lineScatter (mesh : Mesh2D.Mesh ℝ n ni nb)
    (inside : Values (FV1D.EulerState ℝ) ni) (outside : Values (FV1D.EulerState ℝ) nb) :
    Mesh2D.scatter mesh (inside.map embedEulerLine) (outside.map embedEulerLine) =
      (Mesh2D.scatter mesh inside outside).map embedEulerLine := by
  unfold Mesh2D.scatter
  simp only [Fin.foldl_eq_finRange_foldl]
  have zero : (Vector.replicate n (0 : FV1D.EulerState ℝ)).map embedEulerLine =
      Vector.replicate n (0 : Mesh2D.Euler.State ℝ) := by simp
  rw [← zero]
  have inner :
      (List.finRange ni).foldl (fun (acc : Values (Mesh2D.Euler.State ℝ) n) f =>
        let record := mesh.interior[f]
        (acc.set record.owner (acc[record.owner] + (inside.map embedEulerLine)[f])).set
          record.neighbor (acc[record.neighbor] - (inside.map embedEulerLine)[f]))
        ((Vector.replicate n 0).map embedEulerLine) =
        ((List.finRange ni).foldl (fun (acc : Values (FV1D.EulerState ℝ) n) f =>
          let record := mesh.interior[f]
          (acc.set record.owner (acc[record.owner] + inside[f])).set
            record.neighbor (acc[record.neighbor] - inside[f]))
          (Vector.replicate n 0)).map embedEulerLine := by
    apply List.foldl_hom (Vector.map embedEulerLine)
    intro acc f
    simp [map_add, map_sub]
  rw [inner]
  apply List.foldl_hom (Vector.map embedEulerLine)
  intro acc f
  simp [map_add]

theorem lineEulerFE_agrees (mesh : Mesh2D.Mesh ℝ n ni nb) (view : Indexed2D.Topology ℝ n ni nb)
    (gamma dt : ℝ) (u : Values (FV1D.EulerState ℝ) n)
    (inside : Values (FV1D.EulerState ℝ) ni) (outside : Values (FV1D.EulerState ℝ) nb) :
    Fixed2D.advanceFromTransfers mesh view
      (Fixed2D.eulerModel gamma abs Real.sqrt max (fun _ => True) (fun _ => true))
      1 dt (u.map embedEulerLine) (inside.map embedEulerLine) (outside.map embedEulerLine) =
      (Mesh2D.advance mesh (· • ·) dt u (Mesh2D.scatter mesh inside outside)).map embedEulerLine := by
  rw [Fixed2D.advance_eqGeneric _ _ _ rfl rfl rfl, lineScatter]
  apply Vector.ext
  intro i hi
  simp only [Mesh2D.advance, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map, map_sub, map_smul]
  rfl

private noncomputable def blendValues {k : Nat} (a : ℝ) (l : Values (Fin k → ℝ) n)
    (b : ℝ) (r : Values (Fin k → ℝ) n) : Values (Fin k → ℝ) n :=
  Vector.ofFn fun i => a • l[i] + b • r[i]

theorem lineEulerTableau_agrees (tableau : ShuOsherTableau ℝ) (time dt : ℝ)
    (lineFE : FEAction Id (Fin tableau.count) ℝ (Values (FV1D.EulerState ℝ) n))
    (planarFE : FEAction Id (Fin tableau.count) ℝ (Values (Mesh2D.Euler.State ℝ) n))
    (agrees : ∀ label t step u, (lineFE label t step u).map embedEulerLine =
      planarFE label t step (u.map embedEulerLine))
    (initial : Values (FV1D.EulerState ℝ) n) :
    (runTableau (M := Id) tableau (fun a t step => t + a*step) lineFE (fun _ => blendValues)
      time dt initial).map embedEulerLine =
      runTableau (M := Id) tableau (fun a t step => t + a*step) planarFE (fun _ => blendValues)
        time dt (initial.map embedEulerLine) := by
  refine runTableau_id_map tableau _ (Vector.map embedEulerLine)
    lineFE (fun _ => blendValues) planarFE (fun _ => blendValues) agrees ?_ time dt initial
  intro _ a l b r
  apply Vector.ext
  intro i hi
  simp [blendValues, map_add, map_smul]

end CFDLean.Exec.FV.Contracts.EulerBoundary

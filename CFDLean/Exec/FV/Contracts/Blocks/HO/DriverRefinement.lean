import CFDLean.Exec.FV.Contracts.Blocks.HO.Step
import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianChains
import CFDLean.Exec.FV.Contracts.Blocks.HO.CartesianSamples
import CFDLean.Exec.FV.Contracts.Blocks.HO.EulerReconstruction

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

variable {S : Type} {m : Mesh ℝ} {quadrature : FaceQuadrature m}
variable {samples : ReconstructionSamples quadrature S}

/-- The scheduler reads a rate divided by the weighted sample volume exactly once. -/
theorem reconstructedCFL_iff_normalized (partition : SubcellPartition samples)
    (traces : quadrature.Traces (S := S)) (exterior : ExteriorTrace (ℝ × Nat) m S)
    (rate : m.Area → S → S → ℝ) (time dt : ℝ) (positive : ∀ cell, 0 < m.measure cell) :
    ReconstructedCFL partition traces exterior rate time dt ↔
      ∀ cell j, 0 < samples.weight cell j →
        dt * (partition.rateSum cell traces exterior rate time j /
          (samples.weight cell j * m.measure cell)) ≤ 1 := by
  refine ⟨?_, ?_⟩ <;> intro cfl cell j weight
  · rw [← mul_div_assoc, div_le_one (mul_pos weight (positive cell))]
    exact cfl cell j weight
  · have normalized := cfl cell j weight
    rwa [← mul_div_assoc, div_le_one (mul_pos weight (positive cell))] at normalized

section ExecutedStep

variable [AddCommGroup S] [Module ℝ S]

/-- At one point per face, the exact-real driver step reads the selected pair once, scatters
the unscaled transfer, and divides by the original cell volume. -/
theorem point_reconstructedStep_eq_driver (model : Model ℝ m.Area S) (cells : CellIndex m)
    (traces : m.Incidence → S) (exterior : ExteriorTrace ℝ m S)
    (flux : NumericalTransfer m.Area S) (time dt : ℝ) (u : CellField m S) :
    reconstructedStep model cells (pointQuadrature m) (fun _ _ => traces)
      (timeOnlyExterior exterior) flux time dt u =
        advanceFV model (fvOperator model 1 (fun _ _ =>
          scatter model cells (transfers flux exterior time traces))) time dt u := by
  have eq : reconstructedTransfer (pointQuadrature m) (fun _ _ => traces)
      (timeOnlyExterior exterior) flux time = transfers flux exterior time traces :=
    funext (reconstructedTransfer_point traces exterior flux time)
  unfold reconstructedStep
  rw [eq]

variable {n : ℕ} (h : 2 ≤ n)

private abbrev records := Mesh2D.PeriodicMUSCL.realMesh h 0
private abbrev topology := Periodic2D.generatedTopology n (fun i => (i : ℝ)) 0
private abbrev quadratureExterior : ExteriorTrace ℝ (cartesianHoMesh h) S :=
  fun _ _ tag _ => Fin.elim0 tag

/-- On the generated Cartesian mesh the actual three-node flux reduction followed by the
native driver's shared update is the exact-real reconstructed operator. -/
theorem cartesian_reconstructedStep_eq_driver (model : Model ℝ (Mesh2D.Area ℝ) S) (ops : StateOps model)
    (traces : (cartesianRule h cartesianWenoWeight).Traces (S := S))
    (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (time dt : ℝ) (u : Mesh2D.Values S (n*n)) :
    let inside := _root_.Vector.ofFn fun f : Fin (2 * (n*n)) =>
      let pairs (q : Fin 3) := facePair (quadratureExterior h) time (traces (.inl f) q) (.inl f)
      CartesianWeno.integrate model flux gaussLegendre3 (records h).interior[f].area
        (_root_.Vector.ofFn fun q => (pairs q).1) (_root_.Vector.ofFn fun q => (pairs q).2)
    (Fixed2D.advanceFromTransfers (records h) (topology (n := n)) model 1 dt u inside
      (_root_.Vector.ofFn Fin.elim0)).get =
      reconstructedStep (m := cartesianHoMesh h) model
        (Indexed2D.cellIndex (records h) (topology (n := n))) (cartesianRule h cartesianWenoWeight)
        traces (cartesianChainExterior h) flux time dt u.get := by
  dsimp only
  unfold Fixed2D.advanceFromTransfers reconstructedStep
  simp only
  let inside := _root_.Vector.ofFn fun f : Fin (2 * (n*n)) =>
    let pairs (q : Fin 3) := facePair (quadratureExterior h) time (traces (.inl f) q) (.inl f)
    CartesianWeno.integrate model flux gaussLegendre3 (records h).interior[f].area
      (_root_.Vector.ofFn fun q => (pairs q).1) (_root_.Vector.ofFn fun q => (pairs q).2)
  have read : Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → S) =
      reconstructedTransfer (cartesianRule h cartesianWenoWeight) traces (cartesianChainExterior h) flux time := by
    funext f
    cases f with
    | inr tag => exact Fin.elim0 tag
    | inl f =>
      let pairs (q : Fin 3) := facePair (quadratureExterior h) time (traces (.inl f) q) (.inl f)
      let left := _root_.Vector.ofFn fun q => (pairs q).1
      let right := _root_.Vector.ofFn fun q => (pairs q).2
      have hh : inside.get f = CartesianWeno.integrate model flux gaussLegendre3 (records h).interior[f].area
          left right := by
        change inside[f.val] = _
        rw [Vector.getElem_ofFn]
      change inside.get f = _
      rw [hh, cartesianIntegrate_eq_sum model ops]
      exact reconstructedTransfer_gauss traces (quadratureExterior h) flux time (.inl f)
  have get (f : Fin (n*n) → S) (c : Fin (n*n)) : (_root_.Vector.ofFn f).get c = f c := by
    change (_root_.Vector.ofFn f)[c.val] = f c
    rw [Vector.getElem_ofFn]
  have noExterior : (_root_.Vector.ofFn (Fin.elim0 : Fin 0 → S)).get = Fin.elim0 :=
    by funext tag; exact (Nat.not_lt_zero _ tag.isLt).elim
  funext cell
  rw [get, noExterior]
  change (advanceFV (m := cartesianHoMesh h) model (fvOperator model 1 (fun _ _ =>
      scatter model (Indexed2D.cellIndex (records h) (topology (n := n)))
        (Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → S)))) dt dt u.get) cell =
    (advanceFV model (fvOperator model 1 (fun _ _ =>
      scatter model (Indexed2D.cellIndex (records h) (topology (n := n)))
        (reconstructedTransfer (cartesianRule h cartesianWenoWeight) traces (cartesianChainExterior h) flux time)))
      time dt u.get) cell
  rw [read]
  rfl

/-- The Cartesian midpoint path passes its single unscaled transfer directly to the shared update. -/
theorem cartesian_midpoint_reconstructedStep_eq_driver
    (model : Model ℝ (Mesh2D.Area ℝ) S) (traces : (cartesianHoMesh h).Incidence → S)
    (flux : NumericalTransfer (Mesh2D.Area ℝ) S) (time dt : ℝ) (u : Mesh2D.Values S (n*n)) :
    let inside := _root_.Vector.ofFn fun f : Fin (2 * (n*n)) =>
      transfers flux (quadratureExterior h) time traces (.inl f)
    (Fixed2D.advanceFromTransfers (records h) (topology (n := n)) model 1 dt u inside
      (_root_.Vector.ofFn Fin.elim0)).get =
      reconstructedStep (m := cartesianHoMesh h) model
        (Indexed2D.cellIndex (records h) (topology (n := n))) (cartesianRule h cartesianMidpointWeight)
        (fun _ _ => traces) (cartesianChainExterior h) flux time dt u.get := by
  dsimp only
  unfold Fixed2D.advanceFromTransfers reconstructedStep
  let inside := _root_.Vector.ofFn fun f : Fin (2 * (n*n)) =>
    transfers flux (quadratureExterior h) time traces (.inl f)
  have read : Indexed2D.faceValues inside.get (Fin.elim0 : Fin 0 → S) =
      reconstructedTransfer (cartesianRule h cartesianMidpointWeight) (fun _ _ => traces)
        (cartesianChainExterior h) flux time := by
    funext f
    cases f with
    | inr tag => exact Fin.elim0 tag
    | inl f =>
      have readInside : inside.get f = transfers flux (quadratureExterior h) time traces (.inl f) := by
        change inside[f.val] = _
        rw [Vector.getElem_ofFn]
      change inside.get f = _
      rw [readInside]
      exact (reconstructedTransfer_point traces (quadratureExterior h) flux time (.inl f)).symm
  have get (f : Fin (n*n) → S) (c : Fin (n*n)) : (_root_.Vector.ofFn f).get c = f c := by
    change (_root_.Vector.ofFn f)[c.val] = f c
    rw [Vector.getElem_ofFn]
  have noExterior : (_root_.Vector.ofFn (Fin.elim0 : Fin 0 → S)).get = Fin.elim0 := by
    funext tag
    exact (Nat.not_lt_zero _ tag.isLt).elim
  funext cell
  rw [get, noExterior, read]
  rfl

end ExecutedStep

section ConservedTrace

variable {X : Type}

private theorem raw_lift_value (model : Model ℝ m.Area X) (coordinates : Components ℝ X)
    (reconstruct : ScalarReconstruction m) (stencil : m.Cell → Array m.Cell)
    (cells : CellIndex m) (incidences : IncidenceIndex m) (u : CellField m X) (i : m.Incidence) :
    lift { model with testAdmissible := fun _ => true, variableMap := none }
      coordinates reconstruct stencil cells incidences u i =
      coordinates.pack (fun k => reconstruct (fun c => coordinates.unpack (u c) k) (m.incidentCell i) i) := by
  rw [lift_apply]
  have all (xs : Array X) : (xs.all fun _ => true) = true := Array.all_eq_true.mpr (fun _ _ => rfl)
  simp only [Internal.cellTraces, Internal.cellTracesWithComponents, all, ite_true]
  change (_root_.Vector.ofFn fun j : Fin (m.incidences (m.incidentCell i)).size =>
    coordinates.pack (fun k => reconstruct (fun c => coordinates.unpack (u c) k)
      (m.incidentCell i) (m.incidences (m.incidentCell i))[j.val]))[(incidences.slot i).val] = _
  have lookup : (m.incidences (m.incidentCell i))[(incidences.slot i).val] = i :=
    incidences.incidence_at_slot i
  rw [Vector.getElem_ofFn, lookup]

open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)

variable {N : ℕ} (h : 2 ≤ N)

private abbrev cartGrid := Mesh2D.PeriodicMUSCL.realMesh h 0
private abbrev cartTopology := Periodic2D.generatedTopology N (fun i => (i : ℝ)) 0
private abbrev cartSeam := Mesh2D.PeriodicMUSCL.realSeam h 0

def eulerCartesianMusclReconstruction (mode : EulerCartesianMusclMode) :
    ScalarReconstruction (cartesianHoMesh h) :=
  match mode with
  | .inl limiter => Reconstruction2D.directional (cartGrid h) (cartTopology (N := N)) limiter
  | .inr linear => Reconstruction2D.reconstruct (cartGrid h) (cartTopology (N := N)) (cartSeam h) linear 1

/-- Componentwise Euler MUSCL check mode reads the same conserved values as the shared
native lift instantiated over the reals, including the centered and Barth–Jespersen paths. -/
theorem eulerCartesianMusclTrace_eq_raw_lift (γ : ℝ) (test : Mesh2D.Euler.State ℝ → Bool)
    (mode : EulerCartesianMusclMode) (u : Mesh2D.Values (Mesh2D.Euler.State ℝ) (N*N))
    (face : Face N) (side : Bool) :
    let i : (cartesianHoMesh h).Incidence := .inl (faceIndex N face, side)
    eulerCartesianMusclTrace h mode u ((cartesianHoMesh h).incidentCell i) face.1 side =
      lift (m := cartesianHoMesh h) { euler2DModel γ test with testAdmissible := fun _ => true, variableMap := none }
        (conservedComponents ℝ 4) (eulerCartesianMusclReconstruction h mode)
        (Reconstruction2D.stencilCells (cartSeam h))
        (Indexed2D.cellIndex (cartGrid h) (cartTopology (N := N)))
        (Indexed2D.incidenceIndex (cartGrid h) (cartTopology (N := N))) u.get i := by
  dsimp only
  rw [raw_lift_value]
  funext k
  let i : (cartesianHoMesh h).Incidence := .inl (faceIndex N face, side)
  let c := (cartesianHoMesh h).incidentCell i
  let raw := eulerCartesianMusclReconstruction h mode
  let component : Mesh2D.Values ℝ (N*N) := u.map fun u => u k
  have values : component.get = fun c => u.get c k := by
    funext c
    change component[c.val] = u[c.val] k
    exact Vector.getElem_map _ _
  have cellEq : c = cellIndex N (if side then neighbor face.1 face.2 else face.2) := by
    cases side <;> simp [c, i, Indexed2D.incidentCell, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate]
  change eulerCartesianMusclTrace h mode u c face.1 side k = raw (fun c => u.get c k) c i
  rw [← values]
  cases mode with
  | inl limiter =>
    rw [cellEq]
    obtain ⟨d, k⟩ := face
    cases side <;> simp [eulerCartesianMusclTrace, directionalCartesianTrace, component, raw, i,
      eulerCartesianMusclReconstruction]
  | inr mode =>
    have scalar : (Periodic2D.stageTraces (cartGrid h) (cartTopology (N := N)) (cartSeam h)
        (Periodic2D.advectionModel (0, 0))
        (Reconstruction2D.reconstruct (cartGrid h) (cartTopology (N := N)) (cartSeam h) mode 1)
        component i) = Reconstruction2D.reconstruct (cartGrid h) (cartTopology (N := N)) (cartSeam h) mode 1
          component.get c i := by
      exact raw_lift_value (m := cartesianHoMesh h) (Periodic2D.advectionModel (0, 0))
        (scalarComponents ℝ) _ _ _ _ component.get i
    change _ = Reconstruction2D.reconstruct (cartGrid h) (cartTopology (N := N)) (cartSeam h) mode 1
      component.get c i
    rw [← scalar]
    cases side <;> simp [eulerCartesianMusclTrace, cartesianLinearPairs, facePair, i, component, cellEq]

end ConservedTrace


end CFDLean.Exec.FV.Contracts.Blocks

end

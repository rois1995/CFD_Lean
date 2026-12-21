import CFDLean.Exec.FV.Contracts.EulerBoundary.StageExecution
import CFDLean.Exec.FV.Contracts.EulerBoundary.StageComposition

/-! Interpretation of decoded geometry and conserved stage states over the reals. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Values Area)
open Mesh2D.Euler (State)
open scoped BigOperators E1

def castMesh {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb) :
    Mesh2D.Mesh ℝ n ni nb :=
  ⟨mesh.volume.map (fun q : ℚ => (q : ℝ)), mesh.interior.map fun f =>
    ⟨f.owner, f.neighbor, f.distinct, EulerFace.castArea f.area⟩,
    mesh.boundary.map fun f => (f.1, EulerFace.castArea f.2)⟩

noncomputable def PhysicalMesh.realTopology (mesh : PhysicalMesh) :
    Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside :=
  let view := mesh.exactTopology
  { Node := view.Node
    Edge := view.Edge
    nodePosition := EulerFace.castArea ∘ view.nodePosition
    cellNodes := view.cellNodes
    faceEdges := view.faceEdges }

def castCells {n : Nat} (u : Cells ℚ n) : Values (State ℝ) n :=
  u.map fun q => EulerFace.castState q.get

theorem castMesh_volume_pos (mesh : PhysicalMesh) (i : Fin mesh.cells) :
    0 < (castMesh mesh.exact).volume[i] := by
  simpa [castMesh, Rat.cast_pos] using mesh.positiveVolumes i

theorem castMesh_closed (mesh : PhysicalMesh) (i : Fin mesh.cells) :
    FixedMesh.residual (Mesh2D.geometry (castMesh mesh.exact)).interfaces
      (Mesh2D.geometry (castMesh mesh.exact)).interiorArea
      (Mesh2D.geometry (castMesh mesh.exact)).boundaryArea i = 0 := by
  have x := congrArg Prod.fst (mesh.closedCells i)
  have y := congrArg Prod.snd (mesh.closedCells i)
  have castX := congrArg (fun q : ℚ => (q : ℝ)) x
  have castY := congrArg (fun q : ℚ => (q : ℝ)) y
  simp [incidenceAreaSum, Rat.cast_sum, apply_ite] at castX castY
  funext k
  fin_cases k <;>
    simp [FixedMesh.residual, FixedMesh.interior, Mesh2D.geometry, castMesh, Mesh2D.areaVector,
      EulerFace.castArea, Finset.sum_sub_distrib, ite_apply] <;> first | exact castX | exact castY

theorem admissibleQ_real {g : ℚ} {u : State ℚ} (check : admissibleQ g u = true) :
    EulerFace.castState u ∈ Blocks.euler2DDomain (g : ℝ) := by
  simp [admissibleQ] at check
  constructor
  · change (0 : ℝ) < (u 0 : ℝ)
    exact_mod_cast check.1.2
  · simpa [Mesh2D.Euler.pressure, EulerFace.castState] using (Rat.cast_pos (K := ℝ)).2 check.2

private def castPacked (q : CartesianEuler.State ℚ) : State ℝ :=
  EulerFace.castState q.get

local instance : Zero (CartesianEuler.State ℚ) := ⟨CartesianEuler.pack (fun _ => 0)⟩
local instance : Add (CartesianEuler.State ℚ) :=
  ⟨fun a b => CartesianEuler.pack (fun k => a.get k + b.get k)⟩
local instance : Sub (CartesianEuler.State ℚ) :=
  ⟨fun a b => CartesianEuler.pack (fun k => a.get k - b.get k)⟩

private theorem castPacked_zero : castPacked 0 = 0 := by
  funext k
  change ((CartesianEuler.pack (fun _ => 0 : Fin 4 → ℚ)).get k : ℝ) = 0
  simp [CartesianEuler.unpack_pack]

private theorem castPacked_add (a b : CartesianEuler.State ℚ) :
    castPacked (a + b) = castPacked a + castPacked b := by
  funext k
  change ((CartesianEuler.pack (fun i => a.get i + b.get i)).get k : ℝ) = (a.get k : ℝ) + (b.get k : ℝ)
  simp [CartesianEuler.unpack_pack]

private theorem castPacked_sub (a b : CartesianEuler.State ℚ) :
    castPacked (a - b) = castPacked a - castPacked b := by
  funext k
  change ((CartesianEuler.pack (fun i => a.get i - b.get i)).get k : ℝ) = (a.get k : ℝ) - (b.get k : ℝ)
  simp [CartesianEuler.unpack_pack]

private theorem castPacked_scale (a : ℚ) (u : CartesianEuler.State ℚ) :
    castPacked (CartesianEuler.pack (fun k => a * u.get k)) = (a : ℝ) • castPacked u := by
  funext k
  simp [castPacked, EulerFace.castState, CartesianEuler.unpack_pack]

private theorem castScatter {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb)
    (inside : Cells ℚ ni) (outside : Cells ℚ nb) :
    Mesh2D.scatter (castMesh mesh) (inside.map castPacked) (outside.map castPacked) =
      (Mesh2D.scatter mesh inside outside).map castPacked := by
  unfold Mesh2D.scatter
  simp only [Fin.foldl_eq_finRange_foldl]
  have zero : (_root_.Vector.replicate n (0 : CartesianEuler.State ℚ)).map castPacked =
      _root_.Vector.replicate n (0 : State ℝ) := by simp [castPacked_zero]
  rw [← zero]
  have inner :
      (List.finRange ni).foldl (fun (acc : Values (State ℝ) n) f =>
        let record := (castMesh mesh).interior[f]
        (acc.set record.owner (acc[record.owner] + (inside.map castPacked)[f])).set
          record.neighbor (acc[record.neighbor] - (inside.map castPacked)[f]))
        ((_root_.Vector.replicate n 0).map castPacked) =
        ((List.finRange ni).foldl (fun (acc : Cells ℚ n) f =>
          let record := mesh.interior[f]
          (acc.set record.owner (acc[record.owner] + inside[f])).set
            record.neighbor (acc[record.neighbor] - inside[f]))
          (_root_.Vector.replicate n 0)).map castPacked := by
    apply List.foldl_hom (_root_.Vector.map castPacked)
    intro acc f
    simp [castMesh, castPacked_add, castPacked_sub]
  rw [inner]
  apply List.foldl_hom (_root_.Vector.map castPacked)
  intro acc f
  simp [castMesh, castPacked_add]

theorem referenceAdvance_cast (mesh : PhysicalMesh)
    (view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    (stage : ReferenceForward mesh) :
    castCells stage.output = realFE (castMesh mesh.exact) view stage.gamma stage.dt
      (castCells stage.input) (castCells (stage.inside.map (·.transfer)))
      (castCells (stage.outside.map (·.transfer))) := by
  rw [stage.outputSound]
  unfold referenceAdvance realFE
  rw [Fixed2D.advance_eqGeneric _ _ _ rfl rfl rfl, Fixed2D.advance_eqGeneric _ _ _ rfl rfl rfl]
  change ((Mesh2D.advance mesh.exact _ stage.dt stage.input _).map castPacked) =
    Mesh2D.advance (castMesh mesh.exact) _ (stage.dt : ℝ) (stage.input.map castPacked)
      (Mesh2D.scatter _ ((stage.inside.map (·.transfer)).map castPacked)
        ((stage.outside.map (·.transfer)).map castPacked))
  rw [castScatter]
  apply _root_.Vector.ext
  intro i hi
  simp only [Mesh2D.advance, _root_.Vector.getElem_map, _root_.Vector.getElem_ofFn, Fin.getElem_fin]
  rw [castPacked_sub]
  let r := (Mesh2D.scatter mesh.exact (stage.inside.map (·.transfer))
    (stage.outside.map (·.transfer)))[i]
  change castPacked stage.input[i] -
      castPacked (CartesianEuler.pack (fun k => (stage.dt / mesh.exact.volume[i]) * r.get k)) =
    castPacked stage.input[i] - (↑stage.dt / (castMesh mesh.exact).volume[i]) • castPacked r
  rw [castPacked_scale, Rat.cast_div]
  simp [castMesh]

theorem referenceForward_entropy (mesh : PhysicalMesh)
    (view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    (stage : ReferenceForward mesh) :
    let geometry := castMesh mesh.exact
    let u := castCells stage.input
    let next := castCells stage.output
    let inside := castCells (stage.inside.map (·.transfer))
    let outside := castCells (stage.outside.map (·.transfer))
    let r := timeRemainder geometry stage.gamma u next
    let d := interiorDissipation geometry stage.gamma u inside
    let b := entropyBoundarySum geometry stage.gamma u outside
    0 ≤ r ∧ 0 ≤ d ∧
      totalEntropy geometry stage.gamma next - totalEntropy geometry stage.gamma u + stage.dt*b =
        r - stage.dt*d := by
  dsimp only
  have gamma : (1 : ℝ) < (stage.gamma : ℝ) := by exact_mod_cast stage.gammaSound
  have dt : (0 : ℝ) ≤ (stage.dt : ℝ) := by exact_mod_cast stage.dtSound.le
  let geometry := castMesh mesh.exact
  let inside := castCells (stage.inside.map (·.transfer))
  let outside := castCells (stage.outside.map (·.transfer))
  let u := castCells stage.input
  have output := referenceAdvance_cast mesh view stage
  have hIn (i : Fin mesh.cells) : u[i] ∈ Blocks.euler2DDomain (stage.gamma : ℝ) := by
    have checked := admissibleQ_real (stage.inputSound i)
    change EulerFace.castState (stage.input[i.val]).get ∈ Blocks.euler2DDomain (stage.gamma : ℝ) at checked
    simpa [u, castCells] using checked
  have hOut (i : Fin mesh.cells) :
      (realFE geometry view stage.gamma stage.dt u inside outside)[i] ∈ Blocks.euler2DDomain (stage.gamma : ℝ) := by
    rw [← output]
    have checked := admissibleQ_real (stage.outputAdmissible i)
    change EulerFace.castState (stage.output[i.val]).get ∈ Blocks.euler2DDomain (stage.gamma : ℝ) at checked
    simpa [castCells] using checked
  have hFaces (f : Fin mesh.inside) :
      let record := geometry.interior[f]
      statePairing (entropyVariables stage.gamma u[record.neighbor] -
        entropyVariables stage.gamma u[record.owner]) inside[f] ≤
      entropyPotential stage.gamma record.area u[record.neighbor] -
        entropyPotential stage.gamma record.area u[record.owner] := by
    obtain ⟨hg, ha, hp, hl, hr⟩ := stage.insideSound f
    let incidence := mesh.exact.interior[f]
    let face := stage.inside[f]
    have left : EulerFace.castState face.proof.data.left = u[incidence.owner] := by
      funext k
      change (face.proof.data.left k : ℝ) =
        ((stage.input.map fun q => EulerFace.castState q.get)[incidence.owner.val]) k
      rw [_root_.Vector.getElem_map]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hl k)
    have right : EulerFace.castState face.proof.data.right = u[incidence.neighbor] := by
      funext k
      change (face.proof.data.right k : ℝ) =
        ((stage.input.map fun q => EulerFace.castState q.get)[incidence.neighbor.val]) k
      rw [_root_.Vector.getElem_map]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hr k)
    have speed : (0 : ℝ) < (face.coeff : ℝ) := by exact_mod_cast hp
    have result := face.tadmor
    dsimp only at result
    change face.proof.data.gamma = stage.gamma at hg
    change face.proof.data.normal = incidence.area at ha
    rw [hg, ha, left, right] at result
    simpa [geometry, castMesh, inside, castCells, incidence, face] using
      result gamma speed (hIn incidence.owner) (hIn incidence.neighbor)
  have result := physicalFE_entropy_budget geometry view gamma dt (castMesh_volume_pos mesh)
      (castMesh_closed mesh) u inside outside hIn hOut hFaces
  rw [← output] at result
  exact ⟨result.1, result.2.1, result.2.2.1⟩

def LineBoundaryData (resolved : ResolvedBoundary ℚ) : Prop :=
  match resolved with
  | .openBoundary (.subsonicInflow w) | .openBoundary (.supersonicInflow w) | .farField w =>
    w.velocity.2 = 0
  | _ => True

theorem physicalLineTransfer_transverse (g a rate : ℚ) (u : CartesianEuler.State ℚ)
    (resolved : ResolvedBoundary ℚ) (state : u.get 2 = 0) (sample : LineBoundaryData resolved) :
    (realizedTransfer (referenceModel g) g (a, 0) u rate resolved).get 2 = 0 := by
  have physicalY (v : State ℚ) (h : v 2 = 0) :
      Mesh2D.Euler.physical g (a,0) v 2 = 0 := by
    change v 2 * (Mesh2D.Euler.normalMomentum v (a,0) / v 0) +
      Mesh2D.Euler.pressure g v * 0 = 0
    simp [h]
  cases resolved with
  | slipWall realization =>
    cases realization
    · change Mesh2D.Euler.pressure g u.get * 0 = 0
      simp
    · change reflectedPressure g (a,0) rate u.get * 0 = 0
      simp
  | symmetry =>
    change reflectedPressure g (a,0) rate u.get * 0 = 0
    simp
  | openBoundary regime =>
    cases regime with
    | subsonicOutflow p =>
      rw [realizedTransfer, boundaryTransfer, BoundaryTransfer.evaluate, CartesianEuler.unpack_pack]
      change u.get 2 * (Mesh2D.Euler.normalMomentum u.get (a,0) / u.get 0) + p*0 = 0
      simp [state]
    | supersonicOutflow =>
      exact physicalY u.get state
    | supersonicInflow w =>
      rw [realizedTransfer, boundaryTransfer, BoundaryTransfer.evaluate, CartesianEuler.unpack_pack]
      apply physicalY
      change w.density * w.velocity.2 = 0
      simp [show w.velocity.2 = 0 from sample]
    | subsonicInflow w =>
      rw [realizedTransfer, boundaryTransfer, BoundaryTransfer.evaluate, CartesianEuler.unpack_pack]
      apply physicalY
      change w.density * (incomingVelocity (a,0) _ w.velocity).2 = 0
      simp [incomingVelocity, show w.velocity.2 = 0 from sample]
  | farField w =>
    have zero := physicalY u.get state
    have extState : w.conserved g 2 = 0 := by
      change w.density * w.velocity.2 = 0
      simp [show w.velocity.2 = 0 from sample]
    have ext := physicalY (w.conserved g) extState
    change (1/2 : ℚ) * (Mesh2D.Euler.physical g (a,0) u.get 2 +
      Mesh2D.Euler.physical g (a,0) (w.conserved g) 2) -
      (rate*(1/2)) * (w.conserved g 2 - u.get 2) = 0
    simp [zero, ext, extState, state]
  | copyOwner =>
    change (1/2 : ℚ) * (Mesh2D.Euler.physical g (a,0) u.get 2 +
      Mesh2D.Euler.physical g (a,0) u.get 2) - (rate*(1/2)) * (u.get 2 - u.get 2) = 0
    simp [physicalY _ state]

theorem castCells_blend {n : Nat} (g a b : ℚ) (u v : Cells ℚ n) :
    castCells (blendPacked (referenceModel g) a u b v) =
      blendStates a (castCells u) b (castCells v) := by
  apply _root_.Vector.ext
  intro i hi
  simp only [castCells, blendPacked, blendStates, _root_.Vector.getElem_map,
    _root_.Vector.getElem_ofFn, Fin.getElem_fin]
  change castPacked (CartesianEuler.pack (fun k => a * u[i].get k) +
    CartesianEuler.pack (fun k => b * v[i].get k)) =
    (a : ℝ) • castPacked u[i] + (b : ℝ) • castPacked v[i]
  rw [castPacked_add, castPacked_scale, castPacked_scale]

structure SSPStageChain (mesh : PhysicalMesh) (g dt : ℚ)
    (first second third : ReferenceForward mesh) (out : Cells ℚ mesh.cells) : Prop where
  gamma : first.gamma = g ∧ second.gamma = g ∧ third.gamma = g
  timestep : first.dt = dt ∧ second.dt = dt ∧ third.dt = dt
  secondInput : second.input = first.output
  thirdInput : third.input = blendPacked (referenceModel g) (3/4) first.input (1/4) second.output
  output : out = blendPacked (referenceModel g) (1/3) first.input (2/3) third.output

noncomputable def ReferenceForward.boundaryEntropyTotal {mesh : PhysicalMesh}
    (stage : ReferenceForward mesh) : ℝ :=
  entropyBoundarySum (castMesh mesh.exact) stage.gamma (castCells stage.input)
    (castCells (stage.outside.map (·.transfer)))

noncomputable def ReferenceForward.timeRemainderTotal {mesh : PhysicalMesh}
    (stage : ReferenceForward mesh) : ℝ :=
  timeRemainder (castMesh mesh.exact) stage.gamma (castCells stage.input) (castCells stage.output)

noncomputable def ReferenceForward.dissipationTotal {mesh : PhysicalMesh}
    (stage : ReferenceForward mesh) : ℝ :=
  interiorDissipation (castMesh mesh.exact) stage.gamma (castCells stage.input)
    (castCells (stage.inside.map (·.transfer)))

theorem referenceSSP_entropy {mesh : PhysicalMesh} {g dt : ℚ}
    (view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    {first second third : ReferenceForward mesh} {out : Cells ℚ mesh.cells}
    (chain : SSPStageChain mesh g dt first second third out) :
    let geometry := castMesh mesh.exact
    totalEntropy geometry g (castCells out) - totalEntropy geometry g (castCells first.input) +
      (dt : ℝ) * ((first.boundaryEntropyTotal+second.boundaryEntropyTotal)/6 +
        (2/3)*third.boundaryEntropyTotal) ≤
      (first.timeRemainderTotal+second.timeRemainderTotal)/6 + (2/3)*third.timeRemainderTotal -
      (dt : ℝ)*((first.dissipationTotal+second.dissipationTotal)/6 + (2/3)*third.dissipationTotal) := by
  dsimp only
  let geometry := castMesh mesh.exact
  have gamma : (1 : ℝ) < (g : ℝ) := by
    rw [← chain.gamma.1]
    exact_mod_cast first.gammaSound
  have admissible {S : ReferenceForward mesh} (eq : S.gamma = g) (i : Fin mesh.cells) :
      (castCells S.output)[i] ∈ Blocks.euler2DDomain (g : ℝ) := by
    rw [← eq]
    have checked := admissibleQ_real (S.outputAdmissible i)
    change EulerFace.castState S.output[i.val].get ∈ Blocks.euler2DDomain (S.gamma : ℝ) at checked
    simpa [castCells] using checked
  have initial (i : Fin mesh.cells) :
      (castCells first.input)[i] ∈ Blocks.euler2DDomain (g : ℝ) := by
    rw [← chain.gamma.1]
    have checked := admissibleQ_real (first.inputSound i)
    change EulerFace.castState first.input[i.val].get ∈ Blocks.euler2DDomain (first.gamma : ℝ) at checked
    simpa [castCells] using checked
  have one := (referenceForward_entropy mesh view first).2.2
  have two := (referenceForward_entropy mesh view second).2.2
  have three := (referenceForward_entropy mesh view third).2.2
  change totalEntropy geometry first.gamma (castCells first.output) -
    totalEntropy geometry first.gamma (castCells first.input) + (first.dt : ℝ)*first.boundaryEntropyTotal =
    first.timeRemainderTotal - (first.dt : ℝ)*first.dissipationTotal at one
  change totalEntropy geometry second.gamma (castCells second.output) -
    totalEntropy geometry second.gamma (castCells second.input) + (second.dt : ℝ)*second.boundaryEntropyTotal =
    second.timeRemainderTotal - (second.dt : ℝ)*second.dissipationTotal at two
  change totalEntropy geometry third.gamma (castCells third.output) -
    totalEntropy geometry third.gamma (castCells third.input) + (third.dt : ℝ)*third.boundaryEntropyTotal =
    third.timeRemainderTotal - (third.dt : ℝ)*third.dissipationTotal at three
  rw [chain.gamma.1, chain.timestep.1] at one
  rw [chain.gamma.2.1, chain.timestep.2.1, chain.secondInput] at two
  rw [chain.gamma.2.2, chain.timestep.2.2, chain.thirdInput, castCells_blend] at three
  norm_num at three
  rw [chain.output, castCells_blend]
  norm_num
  exact physicalSSP_entropy_budget geometry gamma (castMesh_volume_pos mesh) initial
    (admissible chain.gamma.2.1) (admissible chain.gamma.2.2) one.le two.le three.le

def checkSSPStageChain (mesh : PhysicalMesh) (g dt : ℚ)
    (first second third : ReferenceForward mesh) (out : Cells ℚ mesh.cells) :
    Option (PLift (SSPStageChain mesh g dt first second third out)) :=
  if gamma : first.gamma = g ∧ second.gamma = g ∧ third.gamma = g then
    if time : first.dt = dt ∧ second.dt = dt ∧ third.dt = dt then
      if secondInput : second.input = first.output then
        if thirdInput : third.input = blendPacked (referenceModel g) (3/4) first.input (1/4) second.output then
          if output : out = blendPacked (referenceModel g) (1/3) first.input (2/3) third.output then
            some ⟨⟨gamma, time, secondInput, thirdInput, output⟩⟩
          else none
        else none
      else none
    else none
  else none

end CFDLean.Exec.FV.Contracts.EulerBoundary

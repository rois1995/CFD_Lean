import CFDLean.Exec.FV.Contracts.EulerBoundary.EntropyBalance
import CFDLean.Exec.FV.Contracts.EulerBoundary.Line

/-! Component and entropy identities for the actual shared indexed FE update. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area Values)
open Mesh2D.Euler (State)
open Multidimensional (physicalEulerEntropy)
open scoped BigOperators

private def pairingMap (w : State ℝ) : State ℝ →ₗ[ℝ] ℝ where
  toFun := statePairing w
  map_add' u v := by
    simp only [statePairing, Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [statePairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem pairingMap_apply (w v : State ℝ) : pairingMap w v = statePairing w v := rfl

private theorem pairing_sub_left (u v w : State ℝ) :
    statePairing (u-v) w = statePairing u w - statePairing v w := by
  simp only [statePairing, Pi.sub_apply]
  ring

private def potentialMap (gamma : ℝ) (u : State ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun a => (gamma - 1) * (u 1 * a 0 + u 2 * a 1)
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem weightedResidual {C I B S : Type} [DecidableEq C] [Fintype C] [Fintype I] [Fintype B]
    [AddCommGroup S] [Module ℝ S] (mesh : Assembly.Interfaces C I B)
    (w : C → S →ₗ[ℝ] ℝ) (inside : I → S) (outside : B → S) :
    (∑ i, w i (FixedMesh.residual mesh inside outside i)) =
      (∑ f, (w (mesh.tail f) (inside f) - w (mesh.head f) (inside f))) +
        ∑ f, w (mesh.owner f) (outside f) := by
  simp only [FixedMesh.residual, map_add, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i f => w i (FixedMesh.interior mesh f (inside f) i)),
    Finset.sum_comm (f := fun i f => w i (if mesh.owner f = i then outside f else 0))]
  have interior (f : I) (i : C) :
      w i (FixedMesh.interior mesh f (inside f) i) =
        (if mesh.tail f = i then w i (inside f) else 0) -
        (if mesh.head f = i then w i (inside f) else 0) := by
    by_cases h : mesh.tail f = i <;> by_cases k : mesh.head f = i <;>
      simp [FixedMesh.interior, h, k]
  have exterior (f : B) (i : C) :
      w i (if mesh.owner f = i then outside f else 0) =
        if mesh.owner f = i then w i (outside f) else 0 := by
    by_cases h : mesh.owner f = i <;> simp [h]
  simp only [interior, exterior, Finset.sum_sub_distrib]
  simp

variable {n ni nb np : Nat}

def realFE (mesh : Mesh2D.Mesh ℝ n ni nb) (view : Indexed2D.Topology ℝ n ni nb)
    (gamma dt : ℝ) (u : Values (State ℝ) n) (inside : Values (State ℝ) ni)
    (outside : Values (State ℝ) nb) : Values (State ℝ) n :=
  Fixed2D.advanceFromTransfers mesh view
    (Fixed2D.eulerModel gamma abs Real.sqrt max (fun _ => True) (fun _ => true))
    1 dt u inside outside

def amount (mesh : Mesh2D.Mesh ℝ n ni nb) (u : Values (State ℝ) n) : State ℝ :=
  ∑ i : Fin n, mesh.volume[i] • u[i]

def patchAmount (patch : Fin nb → Fin np) (outside : Values (State ℝ) nb) (p : Fin np) :
    State ℝ := ∑ b ∈ Finset.univ.filter (fun b => patch b = p), outside[b]

theorem physicalFE_component_balance (mesh : Mesh2D.Mesh ℝ n ni nb)
    (view : Indexed2D.Topology ℝ n ni nb) (gamma dt : ℝ) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    (u : Values (State ℝ) n) (inside : Values (State ℝ) ni) (outside : Values (State ℝ) nb)
    (patch : Fin nb → Fin np) :
    amount mesh (realFE mesh view gamma dt u inside outside) =
      amount mesh u - dt • ∑ p, patchAmount patch outside p := by
  unfold amount realFE patchAmount
  rw [patchPartition_sound]
  exact Fixed2D.advance_amount_balance mesh view _ rfl rfl rfl rfl positive dt u inside outside

def totalEntropy (mesh : Mesh2D.Mesh ℝ n ni nb) (gamma : ℝ) (u : Values (State ℝ) n) : ℝ :=
  ∑ i : Fin n, mesh.volume[i] * physicalEulerEntropy gamma u[i]

def boundaryEntropy (gamma : ℝ) (area : Area ℝ) (u transfer : State ℝ) : ℝ :=
  statePairing (entropyVariables gamma u) transfer - entropyPotential gamma area u

def timeRemainder (mesh : Mesh2D.Mesh ℝ n ni nb) (gamma : ℝ) (u next : Values (State ℝ) n) : ℝ :=
  ∑ i : Fin n, mesh.volume[i] *
    (physicalEulerEntropy gamma next[i] - physicalEulerEntropy gamma u[i] -
      statePairing (entropyVariables gamma u[i]) (next[i] - u[i]))

def interiorDissipation (mesh : Mesh2D.Mesh ℝ n ni nb) (gamma : ℝ)
    (u : Values (State ℝ) n) (inside : Values (State ℝ) ni) : ℝ :=
  ∑ f : Fin ni,
    let record := mesh.interior[f]
    let l := u[record.owner]
    let r := u[record.neighbor]
    entropyPotential gamma record.area r - entropyPotential gamma record.area l -
      statePairing (entropyVariables gamma r - entropyVariables gamma l) inside[f]

def entropyBoundarySum (mesh : Mesh2D.Mesh ℝ n ni nb) (gamma : ℝ)
    (u : Values (State ℝ) n) (outside : Values (State ℝ) nb) : ℝ :=
  ∑ f : Fin nb, boundaryEntropy gamma mesh.boundary[f].2 u[mesh.boundary[f].1] outside[f]

private theorem residualEntropy_balance (mesh : Mesh2D.Mesh ℝ n ni nb) (gamma : ℝ)
    (closed : ∀ i : Fin n, FixedMesh.residual (Mesh2D.geometry mesh).interfaces
      (Mesh2D.geometry mesh).interiorArea (Mesh2D.geometry mesh).boundaryArea i = 0)
    (u : Values (State ℝ) n) (inside : Values (State ℝ) ni) (outside : Values (State ℝ) nb)
    (hρ : ∀ i : Fin n, u[i] 0 ≠ 0) (hp : ∀ i : Fin n, Mesh2D.Euler.pressure gamma u[i] ≠ 0) :
    (∑ i : Fin n, statePairing (entropyVariables gamma u[i]) (Mesh2D.scatter mesh inside outside)[i]) =
      interiorDissipation mesh gamma u inside + entropyBoundarySum mesh gamma u outside := by
  let geom := Mesh2D.geometry mesh
  have psi (i : Fin n) (area : Area ℝ) :
      potentialMap gamma u[i] (Mesh2D.areaVector area) = entropyPotential gamma area u[i] := by
    rw [entropyPotential_eq _ _ _ (hρ i) (hp i)]
    rfl
  have potentials := weightedResidual geom.interfaces (fun i => potentialMap gamma u[i])
    geom.interiorArea geom.boundaryArea
  simp only [geom, closed, map_zero, Finset.sum_const_zero] at potentials
  change 0 =
    (∑ f : Fin ni, (potentialMap gamma u[mesh.interior[f].owner] (Mesh2D.areaVector mesh.interior[f].area) -
      potentialMap gamma u[mesh.interior[f].neighbor] (Mesh2D.areaVector mesh.interior[f].area))) +
      ∑ b : Fin nb, potentialMap gamma u[mesh.boundary[b].1] (Mesh2D.areaVector mesh.boundary[b].2) at potentials
  simp only [psi, Finset.sum_sub_distrib] at potentials
  have transfers := weightedResidual geom.interfaces (fun i => pairingMap (entropyVariables gamma u[i]))
    inside.get outside.get
  simp only [Mesh2D.scatter_refines]
  change (∑ i : Fin n, pairingMap (entropyVariables gamma u[i])
      (FixedMesh.residual geom.interfaces inside.get outside.get i)) = _
  rw [transfers]
  change ((∑ f : Fin ni,
      (statePairing (entropyVariables gamma u[mesh.interior[f].owner]) inside[f] -
        statePairing (entropyVariables gamma u[mesh.interior[f].neighbor]) inside[f])) +
    (∑ f : Fin nb, statePairing (entropyVariables gamma u[mesh.boundary[f].1]) outside[f])) = _
  simp only [interiorDissipation, entropyBoundarySum, boundaryEntropy, pairing_sub_left, Finset.sum_sub_distrib]
  linarith only [potentials]

theorem physicalFE_entropy_budget {gamma dt : ℝ} (mesh : Mesh2D.Mesh ℝ n ni nb)
    (view : Indexed2D.Topology ℝ n ni nb) (hg : 1 < gamma) (hdt : 0 ≤ dt)
    (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    (closed : ∀ i : Fin n, FixedMesh.residual (Mesh2D.geometry mesh).interfaces
      (Mesh2D.geometry mesh).interiorArea (Mesh2D.geometry mesh).boundaryArea i = 0)
    (u : Values (State ℝ) n) (inside : Values (State ℝ) ni) (outside : Values (State ℝ) nb)
    (input_ok : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (output_ok : ∀ i : Fin n,
      (realFE mesh view gamma dt u inside outside)[i] ∈ Blocks.euler2DDomain gamma)
    (faces : ∀ f : Fin ni,
      let record := mesh.interior[f]
      statePairing (entropyVariables gamma u[record.neighbor] - entropyVariables gamma u[record.owner])
        inside[f] ≤ entropyPotential gamma record.area u[record.neighbor] -
        entropyPotential gamma record.area u[record.owner]) :
    let out := realFE mesh view gamma dt u inside outside
    let r := timeRemainder mesh gamma u out
    let d := interiorDissipation mesh gamma u inside
    let b := entropyBoundarySum mesh gamma u outside
    0 ≤ r ∧ 0 ≤ d ∧
      totalEntropy mesh gamma out - totalEntropy mesh gamma u + dt*b = r - dt*d ∧
      totalEntropy mesh gamma out - totalEntropy mesh gamma u + dt*b ≤ r := by
  dsimp only
  let out := realFE mesh view gamma dt u inside outside
  have nonnegR : 0 ≤ timeRemainder mesh gamma u out := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (positive i).le
      (sub_nonneg.mpr (physicalEntropy_tangent hg (input_ok i) (output_ok i)))
  have nonnegD : 0 ≤ interiorDissipation mesh gamma u inside :=
    Finset.sum_nonneg (fun f _ => sub_nonneg.mpr (faces f))
  have update (i : Fin n) :
      out[i] = u[i] - (dt / mesh.volume[i]) • (Mesh2D.scatter mesh inside outside)[i] := by
    unfold out realFE
    rw [Fixed2D.advance_eqGeneric _ _ _ rfl rfl rfl]
    simp only [Mesh2D.advance, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  have cellDelta (i : Fin n) : mesh.volume[i] * statePairing (entropyVariables gamma u[i]) (out[i]-u[i]) =
      -dt * statePairing (entropyVariables gamma u[i]) (Mesh2D.scatter mesh inside outside)[i] := by
    have d : out[i]-u[i] = (-(dt / mesh.volume[i])) • (Mesh2D.scatter mesh inside outside)[i] := by
      rw [update, neg_smul]
      abel
    rw [d]
    change mesh.volume[i] * pairingMap (entropyVariables gamma u[i])
      ((-(dt / mesh.volume[i])) • (Mesh2D.scatter mesh inside outside)[i]) = _
    rw [map_smul]
    change mesh.volume[i] * (-(dt / mesh.volume[i]) *
      statePairing (entropyVariables gamma u[i]) (Mesh2D.scatter mesh inside outside)[i]) = _
    calc
      _ = -((dt / mesh.volume[i]) * mesh.volume[i]) *
          statePairing (entropyVariables gamma u[i]) (Mesh2D.scatter mesh inside outside)[i] := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (positive i).ne']
  have del :
      totalEntropy mesh gamma out - totalEntropy mesh gamma u =
        timeRemainder mesh gamma u out -
          dt * (∑ i : Fin n, statePairing (entropyVariables gamma u[i]) (Mesh2D.scatter mesh inside outside)[i]) := by
    unfold totalEntropy timeRemainder
    simp only [mul_sub, Finset.sum_sub_distrib, cellDelta, ← Finset.mul_sum]
    ring
  rw [residualEntropy_balance mesh gamma closed u inside outside
    (fun i => (input_ok i).1.ne') (fun i => (input_ok i).2.ne')] at del
  refine ⟨nonnegR, nonnegD, ?_, ?_⟩
  · linarith only [del]
  · have := mul_nonneg hdt nonnegD
    linarith only [del, this]

end CFDLean.Exec.FV.Contracts.EulerBoundary

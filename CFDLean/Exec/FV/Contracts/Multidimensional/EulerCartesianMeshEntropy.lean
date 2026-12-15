import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianEntropy

/-! Conditional local and global Euler entropy through the exact Cartesian advance. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Mesh2D (Values Area)
open Mesh2D.Euler (State physical)
open CFDLean.PeriodicMesh2D (Cell Face cellIndex faceIndex neighbor)
open CFDLean.Scalar.FiniteVolume.ClosedMesh (candidate divergence)
open scoped BigOperators


variable {n : Nat}

abbrev EulerCartesianField (n : Nat) := Cell n → State ℝ

def packEulerField (u : EulerCartesianField n) : Values (CartesianEuler.State ℝ) (n * n) :=
  Vector.ofFn fun i => CartesianEuler.pack (u ((cellIndex n).symm i))

def unpackEulerField (u : Values (CartesianEuler.State ℝ) (n * n)) : EulerCartesianField n :=
  fun i => (u.get (cellIndex n i)).get

theorem unpackEulerField_pack (u : EulerCartesianField n) : unpackEulerField (packEulerField u) = u := by
  funext i
  simp only [unpackEulerField, packEulerField, ofFn_get, Equiv.symm_apply_apply, CartesianEuler.unpack_pack]

theorem packEulerField_unpack (u : Values (CartesianEuler.State ℝ) (n * n)) :
    packEulerField (unpackEulerField u) = u := by
  apply Vector.ext
  intro i hi
  simp only [packEulerField, unpackEulerField, Vector.getElem_ofFn, Equiv.apply_symm_apply, CartesianEuler.pack_unpack]
  rfl

private theorem divergence_directions (h : 2 ≤ n) (transfer : Fin (2 * (n * n)) → ℝ) (c : Cell n) :
    divergence (Entropy.Cartesian.geometry h).interfaces transfer (cellIndex n c) =
      ∑ d : Fin 2, (transfer (faceIndex n (d, c)) - transfer (faceIndex n (d, (neighbor d).symm c))) := by
  simp only [divergence, FixedMesh.residual, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  let term (j : Fin (2 * (n * n))) :=
    FixedMesh.interior (Entropy.Cartesian.geometry h).interfaces j (transfer j) (cellIndex n c)
  change (∑ j, term j) = _
  rw [← Fintype.sum_equiv (faceIndex n) (fun f => term (faceIndex n f)) term (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp [term, FixedMesh.interior, Entropy.Cartesian.ownerOf, Entropy.Cartesian.neighborOf, Finset.sum_sub_distrib,
    ← (neighbor d).eq_symm_apply, Finset.sum_ite_eq']

private theorem orderedEulerAdvance_component (h : 2 ≤ n) (g dt : ℝ)
    (u : Values (CartesianEuler.State ℝ) (n * n)) (transfers : Values (CartesianEuler.State ℝ) (2 * (n * n)))
    (i : Fin (n * n)) (k : Fin 4) :
    ((Fixed2D.advanceFromTransfers (Entropy.Cartesian.grid h) (Entropy.Cartesian.topology n)
        (realEulerCartesianModel g) 1 dt u transfers (Vector.ofFn Fin.elim0)).get i).get k =
      candidate (Entropy.Cartesian.geometry h).interfaces (Entropy.Cartesian.geometry h).volume dt
        (fun j => (u.get j).get k) (fun f => (transfers.get f).get k) i := by
  let grid := Entropy.Cartesian.grid h
  let topology := Entropy.Cartesian.topology n
  let model := realEulerCartesianModel g
  let state := Vector.ofFn fun j : Fin (n * n) => (u.get j).get k
  let flux := Vector.ofFn fun f : Fin (2 * (n * n)) => (transfers.get f).get k
  let : Zero (CartesianEuler.State ℝ) := ⟨model.zero⟩
  let : Add (CartesianEuler.State ℝ) := ⟨model.add⟩
  let : Sub (CartesianEuler.State ℝ) := ⟨model.sub⟩
  have geometry : GeometryRelation Eq grid grid := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  have projected : RelatedValues (fun (x : CartesianEuler.State ℝ) a => x.get k = a) u state := by
    intro j
    change (u.get j).get k = (Vector.ofFn (fun j => (u.get j).get k)).get j
    rw [ofFn_get]
  have projectedFlux : RelatedValues (fun (x : CartesianEuler.State ℝ) a => x.get k = a) transfers flux := by
    intro j
    change (transfers.get j).get k = (Vector.ofFn (fun j => (transfers.get j).get k)).get j
    rw [ofFn_get]
  have flow := advance_related (scalar := Eq) (rel := fun (x : CartesianEuler.State ℝ) a => x.get k = a)
    topology topology model Periodic2D.burgersModel rfl rfl rfl rfl rfl rfl geometry 1 1 (dt := dt) rfl
    projected projectedFlux (by change (CartesianEuler.pack _).get k = _; rw [CartesianEuler.unpack_pack]; rfl)
    (by intro a b c d hab hcd
        change (CartesianEuler.pack _).get k = _
        rw [CartesianEuler.unpack_pack]
        change a.get k + c.get k = _
        rw [hab, hcd])
    (by intro a b c d hab hcd
        change (CartesianEuler.pack _).get k = _
        rw [CartesianEuler.unpack_pack]
        change a.get k - c.get k = _
        rw [hab, hcd])
    (by intro a b c d hab hcd; rw [hab, hcd])
    (by intro a b x y hab hxy
        change (CartesianEuler.pack _).get k = _
        rw [CartesianEuler.unpack_pack]
        change a * x.get k = b * y
        rw [hab, hxy]) i
  have scalar := Entropy.Cartesian.advance_eq_candidate h dt state flux i
  have stateRead : state.get = fun j => (u.get j).get k := funext (ofFn_get _)
  have fluxRead : flux.get = fun f => (transfers.get f).get k := funext (ofFn_get _)
  rw [stateRead, fluxRead] at scalar
  exact flow.trans scalar

private theorem q_positive (h : 2 ≤ n) : 0 < (1 : ℝ) / n := by
  have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  positivity

private theorem area_scale (h : 2 ≤ n) (d : Fin 2) (c : Cell n) :
    (Entropy.Cartesian.grid h).interior[(faceIndex n (d, c)).val].area =
      ((1/n : ℝ) * (cartesianEulerNormal d).1, (1/n : ℝ) * (cartesianEulerNormal d).2) := by
  rw [Entropy.Cartesian.areaOf]
  by_cases axis : d = 0 <;> simp [axis, cartesianEulerNormal]

private theorem cell_volume (h : 2 ≤ n) (c : Cell n) :
    (Entropy.Cartesian.geometry h).volume (cellIndex n c) = (1/n : ℝ)^2 := by
  simp [Mesh2D.geometry, Entropy.Cartesian.grid, Mesh2D.PeriodicMUSCL.realMesh, Mesh2D.Periodic.generate, pow_two]

def cartesianEulerRusanov (g : ℝ) (d : Fin 2) (l r : State ℝ) : State ℝ :=
  rusanovTransfer (physical g (cartesianEulerNormal d)) (eulerUnitRate g (cartesianEulerNormal d) l r) l r

def exactEulerCartesianFirstOrder (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) : EulerCartesianField n :=
  unpackEulerField (realEulerCartesianForward h .firstOrder g 0 dt (packEulerField u))

private theorem firstOrderEuler_transfers (h : 2 ≤ n) (g : ℝ) (u : EulerCartesianField n) (d : Fin 2) (c : Cell n) :
    ((CartesianEuler.faceTransfers (Entropy.Cartesian.grid h) (Entropy.Cartesian.topology n)
      (Mesh2D.PeriodicMUSCL.realSeam h 0) .firstOrder (realEulerCartesianModel g) 0 Blocks.gaussLegendre3
      (packEulerField u)).get (faceIndex n (d, c))).get =
      (1/n : ℝ) • cartesianEulerRusanov g d (u c) (u (neighbor d c)) := by
  simp only [CartesianEuler.faceTransfers, CartesianEuler.withTraces, Fixed2D.faceArrays, ofFn_get]
  change ((rusanov (realEulerCartesianModel g) (1/2) _ _ _).get) = _
  rw [eulerCartesianRusanov_unpack]
  let j := faceIndex n (d, c)
  let a := (Entropy.Cartesian.grid h).interior[j.val].area
  let l := ((packEulerField u).get ((Entropy.Cartesian.geometry h).interfaces.tail j)).get
  let r := ((packEulerField u).get ((Entropy.Cartesian.geometry h).interfaces.head j)).get
  change rusanovTransfer (physical g a) (eulerUnitRate g a l r) l r = _
  have scaled : a = ((1/n : ℝ) * (cartesianEulerNormal d).1, (1/n : ℝ) * (cartesianEulerNormal d).2) := area_scale h d c
  rw [scaled, eulerCartesianRusanov_area g (q_positive h).le]
  have left : l = u c := by
    dsimp only [l, j]
    rw [Entropy.Cartesian.ownerOf]
    exact congrFun (unpackEulerField_pack u) c
  have right : r = u (neighbor d c) := by
    dsimp only [r, j]
    rw [Entropy.Cartesian.neighborOf]
    exact congrFun (unpackEulerField_pack u) (neighbor d c)
  rw [left, right]
  rfl

theorem exactEulerCartesianFirstOrder_cell (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) (c : Cell n) :
    exactEulerCartesianFirstOrder h g dt u c =
      u c - (dt / (1/n : ℝ)^2) • ∑ d : Fin 2,
        ((1/n : ℝ) • cartesianEulerRusanov g d (u c) (u (neighbor d c)) -
          (1/n : ℝ) • cartesianEulerRusanov g d (u ((neighbor d).symm c)) (u c)) := by
  funext k
  unfold exactEulerCartesianFirstOrder unpackEulerField realEulerCartesianForward CartesianEuler.forward
  rw [orderedEulerAdvance_component]
  let transfers := CartesianEuler.faceTransfers (Entropy.Cartesian.grid h) (Entropy.Cartesian.topology n)
    (Mesh2D.PeriodicMUSCL.realSeam h 0) .firstOrder (realEulerCartesianModel g) 0 Blocks.gaussLegendre3 (packEulerField u)
  let scalar := fun f : Fin (2 * (n * n)) => (transfers.get f).get k
  change candidate (Entropy.Cartesian.geometry h).interfaces (Entropy.Cartesian.geometry h).volume dt
    (fun j => ((packEulerField u).get j).get k) scalar (cellIndex n c) = _
  have flux (d : Fin 2) (c : Cell n) : scalar (faceIndex n (d, c)) =
      (1/n : ℝ) * cartesianEulerRusanov g d (u c) (u (neighbor d c)) k := by
    exact congrFun (firstOrderEuler_transfers h g u d c) k
  simp only [candidate, FixedMesh.step, divergence_directions, cell_volume, flux, Equiv.apply_symm_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  change unpackEulerField (packEulerField u) c k - _ = _
  rw [unpackEulerField_pack]

def cartesianEulerIncidences (g q : ℝ) (u : EulerCartesianField n) (c : Cell n) : EulerCellFaces (Fin 2 × Bool) 4 where
  length := fun _ => q
  rate := fun (d, positive) => eulerUnitRate g (cartesianEulerNormal d) (u c)
    (u (if positive then neighbor d c else (neighbor d).symm c))
  neighbor := fun (d, positive) => u (if positive then neighbor d c else (neighbor d).symm c)
  physical := fun (d, positive) x => if positive then physical g (cartesianEulerNormal d) x
    else -physical g (cartesianEulerNormal d) x
  normalFlux := fun (d, positive) x => if positive then eulerEntropyFlux g (cartesianEulerNormal d) x
    else -eulerEntropyFlux g (cartesianEulerNormal d) x

theorem cartesianEulerIncidences_closure (g q : ℝ) (u : EulerCartesianField n) (c : Cell n) :
    (∑ e, (cartesianEulerIncidences g q u c).length e • (cartesianEulerIncidences g q u c).physical e (u c)) = 0 ∧
    (∑ e, (cartesianEulerIncidences g q u c).length e * (cartesianEulerIncidences g q u c).normalFlux e (u c)) = 0 := by
  simp [Fintype.sum_prod_type, cartesianEulerIncidences]

theorem exactEulerCartesianFirstOrder_eq_incidentAdvance (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) (c : Cell n) :
    exactEulerCartesianFirstOrder h g dt u c =
      (cartesianEulerIncidences g (1/n) u c).advance (dt / (1/n : ℝ)^2) (u c) := by
  rw [exactEulerCartesianFirstOrder_cell]
  unfold EulerCellFaces.advance
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cartesianEulerIncidences, Bool.false_eq_true, ite_false, ite_true]
  congr 1
  apply congrArg ((dt / (1/n : ℝ)^2) • ·)
  apply Finset.sum_congr rfl
  intro d _
  rw [eulerUnitRate_symmetric g (cartesianEulerNormal d) (u c) (u ((neighbor d).symm c)), rusanovTransfer_reverse]
  simp only [cartesianEulerRusanov, smul_neg, sub_eq_add_neg]

def cartesianEulerEntropyRate (g q : ℝ) (u : EulerCartesianField n) (c : Cell n) : ℝ :=
  ∑ e, (cartesianEulerIncidences g q u c).length e * (cartesianEulerIncidences g q u c).rate e

def cartesianEulerEntropyReady (g dt : ℝ) (u : EulerCartesianField n) : Prop :=
  (∀ (d : Fin 2) (c : Cell n), cartesianEulerFaceEntropy g d (u c) (u (neighbor d c))) ∧
  ∀ c, (dt / (1/n : ℝ)^2) * cartesianEulerEntropyRate g (1/n) u c ≤ 1

def cartesianEulerEntropyDivergence (g : ℝ) (u : EulerCartesianField n) (c : Cell n) : ℝ :=
  ∑ d : Fin 2, ((1/n : ℝ) * cartesianEulerQ g d (u c) (u (neighbor d c)) -
    (1/n : ℝ) * cartesianEulerQ g d (u ((neighbor d).symm c)) (u c))

theorem exactEulerCartesianFirstOrder_localEntropy (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (c : Cell n) (mean : u c ∈ Blocks.euler2DDomain g)
    (ready : cartesianEulerEntropyReady g dt u) :
    exactEulerCartesianFirstOrder h g dt u c ∈ Blocks.euler2DDomain g ∧
    physicalEulerEntropy g (exactEulerCartesianFirstOrder h g dt u c) ≤
      physicalEulerEntropy g (u c) - (dt / (1/n : ℝ)^2) * cartesianEulerEntropyDivergence g u c := by
  rw [exactEulerCartesianFirstOrder_eq_incidentAdvance]
  let f := cartesianEulerIncidences g (1/n) u c
  have length (e : Fin 2 × Bool) : 0 ≤ f.length e := (q_positive h).le
  have speed (e : Fin 2 × Bool) : 0 < f.rate e :=
    cartesianEulerRate_positive hg e.1 mean
  have cfl : ∑ e, f.weight (dt / (1/n : ℝ)^2) e ≤ 1 := by
    simpa only [EulerCellFaces.weight, mul_assoc, ← Finset.mul_sum, f, cartesianEulerEntropyRate] using ready.2 c
  have guards (i : Fin 2 × Bool) :
      RusanovFaceEntropy (Blocks.euler2DDomain g) (physicalEulerEntropy g) (f.physical i)
        (f.normalFlux i) (f.rate i) (u c) (f.neighbor i) := by
    obtain ⟨d, b⟩ := i
    cases b
    · have hface : cartesianEulerFaceEntropy g d (u ((neighbor d).symm c)) (u c) := by
        simpa only [Equiv.apply_symm_apply] using ready.1 d ((neighbor d).symm c)
      simpa only [f, cartesianEulerIncidences, Bool.false_eq_true, ite_false,
        eulerUnitRate_symmetric g (cartesianEulerNormal d) (u c) (u ((neighbor d).symm c))]
        using rusanovFaceEntropy_reverse hface
    · exact ready.1 d c
  have closure := cartesianEulerIncidences_closure g (1/n) u c
  have bound := f.advance_entropy (dt / (1/n : ℝ)^2) (u c) (physicalEulerEntropy_convex hg) mean
    (div_nonneg ht (sq_nonneg _)) length speed cfl closure.1 closure.2 guards
  refine ⟨bound.1, bound.2.trans_eq ?_⟩
  congr 1
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f, cartesianEulerIncidences, Bool.false_eq_true, ite_false, ite_true]
  apply Finset.sum_congr rfl
  intro d _
  rw [eulerUnitRate_symmetric g (cartesianEulerNormal d) (u c) (u ((neighbor d).symm c)), rusanovEntropyFlux_reverse]
  simp only [cartesianEulerQ, mul_neg, sub_eq_add_neg]

private theorem sum_cartesianDifferences (term : Fin 2 → Cell n → ℝ) :
    ∑ c : Cell n, (∑ d : Fin 2, (term d c - term d ((neighbor d).symm c))) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (neighbor d).symm (term d)).symm

theorem exactEulerCartesianFirstOrder_globalEntropy (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (mean : ∀ c, u c ∈ Blocks.euler2DDomain g) (ready : cartesianEulerEntropyReady g dt u) :
    (∀ c, exactEulerCartesianFirstOrder h g dt u c ∈ Blocks.euler2DDomain g) ∧
    ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (exactEulerCartesianFirstOrder h g dt u c) ≤
      ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (u c) := by
  have cell (c : Cell n) := exactEulerCartesianFirstOrder_localEntropy h hg ht u c (mean c) ready
  refine ⟨fun c => (cell c).1, ?_⟩
  have bounded (c : Cell n) :
      (1/n : ℝ)^2 * physicalEulerEntropy g (exactEulerCartesianFirstOrder h g dt u c) ≤
      (1/n : ℝ)^2 * physicalEulerEntropy g (u c) -
        (1/n : ℝ)^2 * ((dt / (1/n : ℝ)^2) * cartesianEulerEntropyDivergence g u c) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (cell c).2 (sq_nonneg _)
  have global := Finset.sum_le_sum (s := Finset.univ) fun c _ => bounded c
  let q (d : Fin 2) (c : Cell n) := (1/n : ℝ) * cartesianEulerQ g d (u c) (u (neighbor d c))
  have divergence (c : Cell n) : cartesianEulerEntropyDivergence g u c =
      ∑ d : Fin 2, (q d c - q d ((neighbor d).symm c)) := by
    simp only [cartesianEulerEntropyDivergence, q, Equiv.apply_symm_apply]
  have loss : (∑ c : Cell n, (1/n : ℝ)^2 * ((dt / (1/n : ℝ)^2) * cartesianEulerEntropyDivergence g u c)) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [divergence, sum_cartesianDifferences, mul_zero]
  simpa only [Finset.sum_sub_distrib, loss, sub_zero] using global

theorem exactEulerCartesianFirstOrder_conserved (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) (k : Fin 4) :
    ∑ c : Cell n, (1/n : ℝ)^2 * exactEulerCartesianFirstOrder h g dt u c k =
      ∑ c : Cell n, (1/n : ℝ)^2 * u c k := by
  let transfer (d : Fin 2) (c : Cell n) := (1/n : ℝ) * cartesianEulerRusanov g d (u c) (u (neighbor d c)) k
  have read (c : Cell n) : exactEulerCartesianFirstOrder h g dt u c k = u c k -
      (dt / (1/n : ℝ)^2) * ∑ d : Fin 2, (transfer d c - transfer d ((neighbor d).symm c)) := by
    rw [exactEulerCartesianFirstOrder_cell]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, transfer, Equiv.apply_symm_apply]
  have step (c : Cell n) :
      (1/n : ℝ)^2 * exactEulerCartesianFirstOrder h g dt u c k = (1/n : ℝ)^2 * u c k -
        (1/n : ℝ)^2 * ((dt / (1/n : ℝ)^2) * ∑ d, (transfer d c - transfer d ((neighbor d).symm c))) := by
    rw [read, mul_sub]
  have loss : (∑ c : Cell n, (1/n : ℝ)^2 *
      ((dt / (1/n : ℝ)^2) * ∑ d, (transfer d c - transfer d ((neighbor d).symm c)))) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_cartesianDifferences, mul_zero, mul_zero]
  simp only [step]
  rw [Finset.sum_sub_distrib, loss, sub_zero]

private theorem packEulerField_blend (g a b : ℝ) (x y : EulerCartesianField n) :
    eulerCartesianBlend (realEulerCartesianModel g) a (packEulerField x) b (packEulerField y) =
      packEulerField (a • x + b • y) := by
  apply Vector.ext
  intro i hi
  simp only [eulerCartesianBlend, packEulerField, Vector.getElem_ofFn, ofFn_get]
  change CartesianEuler.pack _ = CartesianEuler.pack _
  simp only [Pi.smul_apply, Pi.add_apply]
  rfl

theorem exactEulerCartesianSSP_eq_nativeProfile (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) :
    packEulerField (Time.SSP.ssprk3 (exactEulerCartesianFirstOrder h g dt) u) =
      (realEulerCartesianStages h .firstOrder g 0 dt (packEulerField u))[5] := by
  have fe (x : EulerCartesianField n) :
      packEulerField (exactEulerCartesianFirstOrder h g dt x) =
        realEulerCartesianForward h .firstOrder g 0 dt (packEulerField x) :=
    packEulerField_unpack _
  rw [realEulerCartesianStages, stages_last, FV1DDriver.observedStep_eq_legacy]
  unfold Time.SSP.ssprk3
  rw [← packEulerField_blend g, fe, ← packEulerField_blend g, fe, fe]
  rfl

theorem exactEulerCartesianSSP_localEntropy (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (c : Cell n) (mean : u c ∈ Blocks.euler2DDomain g)
    (first : cartesianEulerEntropyReady g dt u)
    (second : cartesianEulerEntropyReady g dt (exactEulerCartesianFirstOrder h g dt u))
    (third : cartesianEulerEntropyReady g dt ((3/4 : ℝ) • u +
      (1/4 : ℝ) • exactEulerCartesianFirstOrder h g dt (exactEulerCartesianFirstOrder h g dt u))) :
    let f := exactEulerCartesianFirstOrder h g dt
    let mid := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
    Time.SSP.ssprk3 f u c ∈ Blocks.euler2DDomain g ∧
    physicalEulerEntropy g (Time.SSP.ssprk3 f u c) ≤ physicalEulerEntropy g (u c) - (dt / (1/n : ℝ)^2) *
      ((cartesianEulerEntropyDivergence g u c + cartesianEulerEntropyDivergence g (f u) c)/6 +
        (2/3) * cartesianEulerEntropyDivergence g mid c) := by
  dsimp only
  let f := exactEulerCartesianFirstOrder h g dt
  let mid := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
  have convex := physicalEulerEntropy_convex hg
  have h₁ := exactEulerCartesianFirstOrder_localEntropy h hg ht u c mean first
  have h₂ := exactEulerCartesianFirstOrder_localEntropy h hg ht (f u) c h₁.1 second
  have hm : mid c ∈ Blocks.euler2DDomain g :=
    convex.1 mean h₂.1 (show 0 ≤ (3/4 : ℝ) by norm_num) (show 0 ≤ (1/4 : ℝ) by norm_num) (by norm_num)
  have h₄ := exactEulerCartesianFirstOrder_localEntropy h hg ht mid c hm third
  have balance := eulerSSP_localBalance convex mean h₂.1 h₄.1 h₁.2 h₂.2 h₄.2
  exact ⟨balance.1, balance.2.trans_eq (by ring)⟩

private def eulerCartesianComponentTotal (n : Nat) (k : Fin 4) : EulerCartesianField n →ₗ[ℝ] ℝ where
  toFun := fun u => ∑ c : Cell n, (1/n : ℝ)^2 * u c k
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem exactEulerCartesianSSP_conserved (h : 2 ≤ n) (g dt : ℝ) (u : EulerCartesianField n) (k : Fin 4) :
    ∑ c : Cell n, (1/n : ℝ)^2 * Time.SSP.ssprk3 (exactEulerCartesianFirstOrder h g dt) u c k =
      ∑ c : Cell n, (1/n : ℝ)^2 * u c k :=
  Time.SSP.ssprk3_linear (exactEulerCartesianFirstOrder h g dt) (eulerCartesianComponentTotal n k)
    (fun v => exactEulerCartesianFirstOrder_conserved h g dt v k) u

theorem exactEulerCartesianSSP_globalEntropy (h : 2 ≤ n) {g dt : ℝ} (hg : 1 < g) (ht : 0 ≤ dt)
    (u : EulerCartesianField n) (mean : ∀ c, u c ∈ Blocks.euler2DDomain g)
    (first : cartesianEulerEntropyReady g dt u)
    (second : cartesianEulerEntropyReady g dt (exactEulerCartesianFirstOrder h g dt u))
    (third : cartesianEulerEntropyReady g dt ((3/4 : ℝ) • u +
      (1/4 : ℝ) • exactEulerCartesianFirstOrder h g dt (exactEulerCartesianFirstOrder h g dt u))) :
    ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (Time.SSP.ssprk3 (exactEulerCartesianFirstOrder h g dt) u c) ≤
      ∑ c : Cell n, (1/n : ℝ)^2 * physicalEulerEntropy g (u c) := by
  let f := exactEulerCartesianFirstOrder h g dt
  let mid := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
  let q (v : EulerCartesianField n) (d : Fin 2) (c : Cell n) :=
    (1/n : ℝ) * cartesianEulerQ g d (v c) (v (neighbor d c))
  let total (d : Fin 2) (c : Cell n) := (q u d c + q (f u) d c)/6 + (2/3) * q mid d c
  have sumFlux (c : Cell n) :
      ((cartesianEulerEntropyDivergence g u c + cartesianEulerEntropyDivergence g (f u) c)/6 +
        (2/3) * cartesianEulerEntropyDivergence g mid c) =
      ∑ d : Fin 2, (total d c - total d ((neighbor d).symm c)) := by
    simp only [cartesianEulerEntropyDivergence, total, q, Equiv.apply_symm_apply, Fin.sum_univ_two]
    ring
  have bounded (c : Cell n) := (exactEulerCartesianSSP_localEntropy h hg ht u c (mean c) first second third).2
  have cell (c : Cell n) :
      (1/n : ℝ)^2 * physicalEulerEntropy g (Time.SSP.ssprk3 f u c) ≤ (1/n : ℝ)^2 *
        (physicalEulerEntropy g (u c) - (dt / (1/n : ℝ)^2) *
          ∑ d : Fin 2, (total d c - total d ((neighbor d).symm c))) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sumFlux]
    exact bounded c
  have boundedSum (c : Cell n) :
      (1/n : ℝ)^2 * physicalEulerEntropy g (Time.SSP.ssprk3 f u c) ≤
        (1/n : ℝ)^2 * physicalEulerEntropy g (u c) - (1/n : ℝ)^2 * ((dt / (1/n : ℝ)^2) *
          ∑ d : Fin 2, (total d c - total d ((neighbor d).symm c))) := by
    rw [← mul_sub]
    exact cell c
  have sum := Finset.sum_le_sum (s := Finset.univ) fun c _ => boundedSum c
  have loss : (∑ c : Cell n, (1/n : ℝ)^2 *
      ((dt / (1/n : ℝ)^2) * ∑ d : Fin 2, (total d c - total d ((neighbor d).symm c)))) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_cartesianDifferences, mul_zero, mul_zero]
  rw [Finset.sum_sub_distrib, loss, sub_zero] at sum
  exact sum

end CFDLean.Exec.FV.Contracts.Multidimensional

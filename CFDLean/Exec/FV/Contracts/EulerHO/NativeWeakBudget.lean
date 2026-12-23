import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalReport
import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial
import CFDLean.Exec.FV.Contracts.EulerHO.BudgetEnclosure

/-! EPO uses the nodal two-state entropy flux and the checked direct-law contribution. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Area Values)
open E1.Interval

private abbrev ExactState := CartesianEuler.State ℚ

private def interval (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

def stateEntropy (p terms : Nat) (gamma : ℚ) (u : ExactState) : Eval p :=
  if normalizedZeroEntropy gamma u then interval p 0
  else (evaluateSampleEntropy p terms gamma u (#v[] : Values ℚ 0) #v[]).meanEntropy

theorem stateEntropy_sound (p terms : Nat) (gamma : ℚ) (u : ExactState) :
    (stateEntropy p terms gamma u).Fits
      (Multidimensional.physicalEulerEntropy gamma (EulerFace.castState u.get)) := by
  unfold stateEntropy
  split
  · rw [normalizedZeroEntropy_sound gamma u ‹normalizedZeroEntropy gamma u = true›]
    simpa [interval] using Eval.fitsConstant p 0
  · exact (evaluateSampleEntropy_sound p terms gamma u (#v[] : Values ℚ 0) #v[]).1

structure NodalEntropyOperands where
  left : NativeState
  right : NativeState
  weight : Float
  coefficient : Float

structure NodalEntropyData where
  area : Area ℚ
  coefficient : ℚ
  weight : ℚ
  left : ExactState
  right : ExactState
  nativeOperands : Option NodalEntropyOperands

def NodalEntropyData.flux (node : NodalEntropyData) (p terms : Nat) (gamma : ℚ) : Eval p :=
  let ηL := stateEntropy p terms gamma node.left
  let ηR := stateEntropy p terms gamma node.right
  let vn (u : ExactState) := interval p (Mesh2D.Euler.normalMomentum u.get node.area / u[0])
  let flux := (vn node.left * ηL + vn node.right * ηR) / interval p 2 -
    interval p (node.coefficient/2) * (ηR - ηL)
  interval p node.weight * flux

noncomputable def NodalEntropyData.value (node : NodalEntropyData) (gamma : ℚ) : ℝ :=
  (node.weight : ℝ) * Multidimensional.rusanovEntropyFlux
    (Multidimensional.physicalEulerEntropy gamma)
    (Multidimensional.eulerEntropyFlux gamma (EulerFace.castArea node.area)) node.coefficient
    (EulerFace.castState node.left.get) (EulerFace.castState node.right.get)

theorem NodalEntropyData.flux_sound (node : NodalEntropyData) (p terms : Nat) (gamma : ℚ) :
    (node.flux p terms gamma).Fits (node.value gamma) := by
  unfold NodalEntropyData.value
  let velocity (u : ExactState) := Mesh2D.Euler.normalMomentum u.get node.area / u[0]
  have velocityCast (u : ExactState) : (velocity u : ℝ) =
      Mesh2D.Euler.normalMomentum (EulerFace.castState u.get) (EulerFace.castArea node.area) /
        EulerFace.castState u.get 0 := by
    simp [velocity, Mesh2D.Euler.normalMomentum, EulerFace.castArea, EulerFace.castState]
    rfl
  have two : (interval p 2).Fits (2 : ℝ) := by simpa [interval] using Eval.fitsConstant p 2
  have half : (interval p (node.coefficient / 2)).Fits ((node.coefficient : ℝ) / 2) := by
    simpa [interval] using Eval.fitsConstant p (node.coefficient / 2)
  have l := stateEntropy_sound p terms gamma node.left
  have r := stateEntropy_sound p terms gamma node.right
  have vl := Eval.fitsConstant p (velocity node.left)
  have vr := Eval.fitsConstant p (velocity node.right)
  rw [velocityCast] at vl vr
  rw [Multidimensional.rusanovEntropyFlux, Multidimensional.eulerEntropyFlux,
    Multidimensional.eulerEntropyFlux, mul_comm (Multidimensional.physicalEulerEntropy gamma _),
    mul_comm (Multidimensional.physicalEulerEntropy gamma _)]
  exact Eval.fitsMul (Eval.fitsConstant p node.weight)
    (Eval.fitsSub (Eval.fitsDiv (Eval.fitsAdd (Eval.fitsMul vl l) (Eval.fitsMul vr r)) two)
      (Eval.fitsMul half (Eval.fitsSub r l)))

def NodalEntropyData.constantMultiplier (node : NodalEntropyData) (mean : ExactState) : Option ℚ :=
  if node.left == mean && node.right == mean then
    some (node.weight * (Mesh2D.Euler.normalMomentum mean.get node.area / mean[0]))
  else none

theorem NodalEntropyData.constantMultiplier_sound (node : NodalEntropyData)
    (gamma : ℚ) (mean : ExactState) (coefficient : ℚ)
    (checked : node.constantMultiplier mean = some coefficient) :
    node.value gamma = (coefficient : ℝ) *
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState mean.get) := by
  simp only [NodalEntropyData.constantMultiplier] at checked
  split at checked
  · rename_i h
    obtain ⟨hl, hr⟩ : node.left = mean ∧ node.right = mean := by
      simpa [Bool.and_eq_true, beq_iff_eq] using h
    have coeff := Option.some.inj checked
    rw [← coeff]
    simp only [NodalEntropyData.value, hl, hr, Multidimensional.rusanovEntropyFlux,
      Multidimensional.eulerEntropyFlux, sub_self, mul_zero, sub_zero, Rat.cast_mul, Rat.cast_div]
    have normal : ((Mesh2D.Euler.normalMomentum mean.get node.area : ℚ) : ℝ) =
        Mesh2D.Euler.normalMomentum (EulerFace.castState mean.get) (EulerFace.castArea node.area) := by
      simp [Mesh2D.Euler.normalMomentum, EulerFace.castArea, EulerFace.castState]
    rw [normal]
    have density : ((mean[0] : ℚ) : ℝ) = EulerFace.castState mean.get 0 := rfl
    rw [density]
    ring
  · cases checked

def entropyMultiplierSum {α : Type} (multiplier : α → Option ℚ) :
    List α → Option ℚ
  | [] => some 0
  | hd :: tail => do
    return (← multiplier hd) + (← entropyMultiplierSum multiplier tail)

theorem entropyMultiplierSum_sound {α : Type} (multiplier : α → Option ℚ)
    (value : α → ℝ) (eta : ℝ)
    (sound : ∀ x a, multiplier x = some a → value x = (a : ℝ) * eta)
    (items : List α) (coefficient : ℚ)
    (checked : entropyMultiplierSum multiplier items = some coefficient) :
    items.foldl (fun s item => s + value item) 0 = (coefficient : ℝ) * eta := by
  induction items generalizing coefficient with
  | nil => simp_all [entropyMultiplierSum]
  | cons hd tail ih =>
    cases ha : multiplier hd with
    | none => simp [entropyMultiplierSum, ha] at checked
    | some a =>
      cases hb : entropyMultiplierSum multiplier tail with
      | none => simp [entropyMultiplierSum, ha, hb] at checked
      | some b =>
        have h : a + b = coefficient := by simpa [entropyMultiplierSum, ha, hb] using checked
        have fold (nodes : List α) (v : ℝ) :
            nodes.foldl (fun s item => s + value item) v =
              v + nodes.foldl (fun s item => s + value item) 0 := by
          induction nodes generalizing v with
          | nil => simp
          | cons step rest inductionHyp =>
            simp only [List.foldl_cons, zero_add]
            rw [inductionHyp (v + value step), inductionHyp (value step)]
            exact add_assoc _ _ _
        simp only [List.foldl_cons, zero_add]
        rw [fold, sound hd a ha, ih b hb, ← h, Rat.cast_add]
        ring

private def faceFlux {q : Nat} (nodes : Values NodalEntropyData q) (p terms : Nat) (gamma : ℚ) :
    Eval p :=
  nodes.toArray.foldl (fun total node => total + node.flux p terms gamma) 0

def decodeNode (area : Area ℚ) (weight rate : Float) (left right : NativeState)
    (record : Bool := false) : Except FaceFailure NodalEntropyData := do
  let coefficient ← exactWord rate
  let multiplier ← exactWord weight
  unless 0 < coefficient && 0 < multiplier do throw { reason := "invalid-epo-occurrence-rate" }
  return ⟨area, coefficient, multiplier, CartesianEuler.pack (← exactState left),
    CartesianEuler.pack (← exactState right), if record then some ⟨left, right, weight, rate⟩ else none⟩

def interiorData {n q : Nat} {E : Type} (face : IntegratedFace n q (InteriorNode E))
    (record : Bool := false) :
    Except FaceFailure (Values NodalEntropyData q) := do
  let area ← exactArea face.geometry.area
  Vector.ofFnM fun j : Fin q =>
    let node := face.nodes[j]
    decodeNode area face.geometry.weights[j] node.realized.rate node.left node.right record

private def exteriorData {n q : Nat} {E : Type} (gamma : Float)
    (face : IntegratedFace n q (BoundaryNode E)) (record : Bool) :
    Except FaceFailure (Option (Values NodalEntropyData q)) := do
  let area ← exactArea face.geometry.area
  let states ← Vector.ofFnM fun j : Fin q => do
    let node := face.nodes[j]
    match boundaryTransfer gamma face.geometry.area node.owner node.realized.coefficient node.realized.resolved with
    | .prescribed _ => return none
    | .exterior exterior =>
      some <$> decodeNode area face.geometry.weights[j] node.realized.coefficient node.owner exterior record
  if states.toArray.all Option.isNone then return none
  let decoded ← states.mapM fun node =>
    node.elim (.error { reason := "mixed-epo-boundary-realization" }) Except.ok
  return some decoded

def zeroDirect (gamma : ℚ) (area : Area ℚ) (owner transfer : ExactState) : Bool :=
  normalizedZeroEntropy gamma owner &&
    transfer == CartesianEuler.pack (Mesh2D.Euler.physical gamma area owner.get)

theorem zeroDirect_sound (gamma : ℚ) (area : Area ℚ) (owner transfer : ExactState)
    (test : zeroDirect gamma area owner transfer = true) :
    boundaryEntropy gamma (EulerFace.castArea area) (EulerFace.castState owner.get)
      (EulerFace.castState transfer.get) = 0 := by
  obtain ⟨zero, same⟩ : normalizedZeroEntropy gamma owner = true ∧
      transfer = CartesianEuler.pack (Mesh2D.Euler.physical gamma area owner.get) := by
    simpa [zeroDirect] using test
  let real := EulerFace.castState owner.get
  let normal := EulerFace.castArea area
  have cast : EulerFace.castState (Mesh2D.Euler.physical gamma area owner.get) =
      Mesh2D.Euler.physical (gamma : ℝ) normal real := by
    funext k
    exact EulerFace.physical_cast gamma area owner.get k
  rw [same, CartesianEuler.unpack_pack, cast]
  simp [boundaryEntropy, entropyPotential, Multidimensional.eulerEntropyFlux, real, normal,
    normalizedZeroEntropy_sound gamma owner zero]

structure WeakBudgetData (c : PhysicalConfig) (q : Nat) where
  input : Cells ℚ c.mesh.cells
  output : Cells ℚ c.mesh.cells
  samples : Values (Array ExactState) c.mesh.cells
  interior : Values (Values NodalEntropyData q) c.mesh.inside
  exterior : Values (Option (Values NodalEntropyData q)) c.mesh.outside
  insideTransfer : Cells ℚ c.mesh.inside
  outsideTransfer : Cells ℚ c.mesh.outside

def prepareWeakBudget {q : Nat} {E : Type} (c : PhysicalConfig)
    (before after : Cells Float c.mesh.cells)
    (inside : Values (IntegratedFace c.mesh.cells q (InteriorNode E)) c.mesh.inside)
    (outside : Values (IntegratedFace c.mesh.cells q (BoundaryNode E)) c.mesh.outside)
    (samples : PhysicalSamples NativeState q) (record : Bool := false) :
    Except FaceFailure (WeakBudgetData c q) := do
  let input ← decodedCells before
  let output ← decodedCells after
  let sampled ← Vector.ofFnM fun i : Fin c.mesh.cells => do
    let some x := samples.columns[i.val]? | throw { reason := "missing-sample-column" }
    let y := samples.rows[i.val]?.map (·.toArray) |>.getD #[]
    (recordedSampleValues (x.toArray ++ y)).mapM fun state => CartesianEuler.pack <$> exactState state
  return ⟨input, output, sampled, ← inside.mapM (interiorData · record),
    ← outside.mapM (exteriorData c.gamma · record),
    ← decodedCells (inside.map (·.transfer)), ← decodedCells (outside.map (·.transfer))⟩

private def sampleTerms (weights : Array ℚ) (samples : Array ExactState) := weights.zip samples

private def sampleAverage (p terms : Nat) (gamma : ℚ) (weights : Array ℚ) (samples : Array ExactState) :
    Eval p :=
  (sampleTerms weights samples).foldl (fun total (weight, u) =>
    total + interval p weight * stateEntropy p terms gamma u) 0

private def weakDirectIsZero {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (f : Fin c.mesh.outside) : Bool :=
  let (owner, area) := c.mesh.exact.boundary[f]
  zeroDirect c.gammaExact area data.input[owner] data.outsideTransfer[f]

private def weakOutside {q p : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (direct : Values (Eval p) c.mesh.outside) (terms : Nat) (f : Fin c.mesh.outside) : Eval p :=
  match data.exterior[f] with
  | none => if weakDirectIsZero data f then interval p 0 else direct[f]
  | some nodes => faceFlux nodes p terms c.gammaExact

/-- This budget is fixed by the input states and performed transfers.
The decoded candidate enters only the comparator. -/
def weakBudgetAt {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q) (dt : ℚ)
    (weights : Array ℚ) (p : Nat) : Except FaceFailure (Values (Eval p) c.mesh.cells) :=
  if !(weights.all (fun w => 0 ≤ w) && weights.foldl (· + ·) 0 == 1) then
    .error { reason := "invalid-entropy-sample-weights" }
  else if !data.samples.toArray.all (fun samples => samples.size == weights.size) then
    .error { reason := "entropy-sample-count-mismatch" }
  else
  let terms := epoLogTerms p
  let inside := data.interior.map fun nodes => faceFlux nodes p terms c.gammaExact
  let direct := evaluateMeanStageEntropy p terms c dt data.input data.output
    data.insideTransfer data.outsideTransfer
  let outside := Vector.ofFn (weakOutside data direct.boundary terms)
  let outgoing := Mesh2D.scatter c.mesh.exact inside outside
  .ok <| Vector.ofFn fun i : Fin c.mesh.cells =>
    sampleAverage p terms c.gammaExact weights data.samples[i] -
      interval p (dt / c.mesh.exact.volume[i]) * outgoing[i]

private noncomputable def nodeSum {q : Nat} (gamma : ℚ) (nodes : Values NodalEntropyData q) : ℝ :=
  nodes.toArray.foldl (fun total node => total + node.value gamma) 0

private noncomputable def realOutside {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (f : Fin c.mesh.outside) : ℝ :=
  match data.exterior[f] with
  | some nodes => nodeSum c.gammaExact nodes
  | none =>
    let (owner, area) := c.mesh.exact.boundary[f]
    boundaryEntropy c.gammaExact (EulerFace.castArea area) (EulerFace.castState data.input[owner].get)
      (EulerFace.castState data.outsideTransfer[f].get)

private noncomputable def realSampleAverage (gamma : ℚ) (weights : Array ℚ) (samples : Array ExactState) : ℝ :=
  (sampleTerms weights samples).foldl (fun total (weight, u) => total + (weight : ℝ) *
    Multidimensional.physicalEulerEntropy gamma (EulerFace.castState u.get)) 0

/-- The weak target on the exact decoded data, with each signed transfer scattered once. -/
noncomputable def weakBudgetValue {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells) : ℝ :=
  let interior := data.interior.map (nodeSum c.gammaExact)
  let outside := Vector.ofFn (realOutside data)
  let outgoing := Mesh2D.scatter c.mesh.exact interior outside
  realSampleAverage c.gammaExact weights data.samples[i] -
    ((dt / c.mesh.exact.volume[i] : ℚ) : ℝ) * outgoing[i]

section ExactWeakEquality

local instance : Zero (Option ℚ) := ⟨some 0⟩
local instance : Add (Option ℚ) := ⟨fun a b => do return (← a) + (← b)⟩
local instance : Sub (Option ℚ) := ⟨fun a b => do return (← a) - (← b)⟩

private def weakOutsideMultiplier {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (mean : ExactState) (f : Fin c.mesh.outside) : Option ℚ :=
  match data.exterior[f] with
  | some nodes => entropyMultiplierSum (·.constantMultiplier mean) nodes.toArray.toList
  | none => if weakDirectIsZero data f then some 0 else none

private def weakFluxMultiplier {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (mean : ExactState) (i : Fin c.mesh.cells) : Option ℚ :=
  let interior := data.interior.map fun nodes =>
    entropyMultiplierSum (·.constantMultiplier mean) nodes.toArray.toList
  let exterior := Vector.ofFn (weakOutsideMultiplier data mean)
  (Mesh2D.scatter c.mesh.exact interior exterior)[i]

private def weakSampleMultiplier (mean : ExactState) (item : ℚ × ExactState) : Option ℚ :=
  if item.2 == mean then some item.1 else none

private def weakSampleFactor {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (weights : Array ℚ) (i : Fin c.mesh.cells) : Option ℚ :=
  entropyMultiplierSum (weakSampleMultiplier data.input[i]) (sampleTerms weights data.samples[i]).toList

/-- Decide equality on the recorded weak endpoint without subtracting independent enclosures. -/
def WeakBudgetData.exactMeanEquality {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (weights : Array ℚ) (i : Fin c.mesh.cells) : Bool :=
  let mean := data.input[i]
  data.output[i] == mean && weights.size == data.samples[i].size &&
    weakSampleFactor data weights i == some 1 && weakFluxMultiplier data mean i == some 0

set_option maxHeartbeats 600000 in
theorem WeakBudgetData.exactMeanEquality_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells) (checked : data.exactMeanEquality weights i = true) :
    Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState data.output[i].get) =
      weakBudgetValue data dt weights i := by
  let mean := data.input[i]
  let eta := Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState mean.get)
  let rel (coefficient : Option ℚ) (value : ℝ) :=
    ∀ a : ℚ, coefficient = some a → value = (a : ℝ) * eta
  have paired (nodes : Values NodalEntropyData q) :
      rel (entropyMultiplierSum (·.constantMultiplier mean) nodes.toArray.toList)
        (nodeSum c.gammaExact nodes) := by
    intro a success
    unfold nodeSum
    rw [← Array.foldl_toList]
    exact entropyMultiplierSum_sound (α := NodalEntropyData) (·.constantMultiplier mean)
      (·.value c.gammaExact) eta (fun node weight h => node.constantMultiplier_sound c.gammaExact mean weight h)
      nodes.toArray.toList a success
  have boundary (f : Fin c.mesh.outside) :
      rel (weakOutsideMultiplier data mean f) (realOutside data f) := by
    unfold weakOutsideMultiplier weakDirectIsZero realOutside
    cases data.exterior[f] with
    | some nodes => exact paired nodes
    | none =>
      dsimp only
      split
      · intro a ha
        rw [← Option.some.inj ha, zeroDirect_sound _ _ _ _ ‹_›]
        simp
      · intro a ha
        cases ha
  have add {a b : Option ℚ} {x y : ℝ} (ha : rel a x) (hb : rel b y) : rel (a+b) (x+y) := by
    intro k h
    cases a with
    | none => cases h
    | some a =>
      cases b with
      | none => cases h
      | some b =>
        change some (a+b) = some k at h
        rw [ha a rfl, hb b rfl, ← Option.some.inj h, Rat.cast_add, add_mul]
  have sub {a b : Option ℚ} {x y : ℝ} (ha : rel a x) (hb : rel b y) : rel (a-b) (x-y) := by
    intro k h
    cases a with
    | none => cases h
    | some a =>
      cases b with
      | none => cases h
      | some b =>
        change some (a-b) = some k at h
        rw [ha a rfl, hb b rfl, ← Option.some.inj h, Rat.cast_sub, sub_mul]
  have zero : rel 0 0 := by
    intro a ha
    change some 0 = some a at ha
    simp [← Option.some.inj ha]
  simp only [WeakBudgetData.exactMeanEquality, weakSampleFactor, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨states, _⟩, samples⟩, flux⟩ := checked
  let inside : Values (Option ℚ) c.mesh.inside := data.interior.map fun nodes =>
    entropyMultiplierSum (·.constantMultiplier mean) nodes.toArray.toList
  let outside : Values (Option ℚ) c.mesh.outside := Vector.ofFn (weakOutsideMultiplier data mean)
  let insideReal : Values ℝ c.mesh.inside := data.interior.map (nodeSum c.gammaExact)
  let outsideReal : Values ℝ c.mesh.outside := Vector.ofFn (realOutside data)
  have fluxFits : rel (Mesh2D.scatter c.mesh.exact inside outside)[i]
      (Mesh2D.scatter c.mesh.exact insideReal outsideReal)[i] :=
    scatterRelated c.mesh.exact rel zero @add @sub inside outside insideReal outsideReal
      (fun j => by
        simp only [inside, insideReal, Fin.getElem_fin, Vector.getElem_map]
        exact paired data.interior[j.val])
      (fun j => by simpa only [outside, outsideReal, Fin.getElem_fin, Vector.getElem_ofFn] using boundary j) i
  have signed : (Mesh2D.scatter c.mesh.exact insideReal outsideReal)[i] = 0 := by
    have result := fluxFits 0 (show (Mesh2D.scatter c.mesh.exact inside outside)[i] = some 0 from flux)
    simpa using result
  have averaged : realSampleAverage c.gammaExact weights data.samples[i] = eta := by
    unfold realSampleAverage
    rw [← Array.foldl_toList]
    have result := entropyMultiplierSum_sound (weakSampleMultiplier mean)
      (fun (item : ℚ × ExactState) => (item.1 : ℝ) *
        Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState item.2.get))
      eta (fun item a ok => by
        unfold weakSampleMultiplier at ok
        split at ok
        · rename_i same
          have sameState : item.2 = mean := by simpa using same
          rw [← Option.some.inj ok, sameState]
        · cases ok) _ 1 samples
    simpa using result
  unfold weakBudgetValue
  dsimp only
  change _ = _ - _ * (Mesh2D.scatter c.mesh.exact insideReal outsideReal)[i]
  rw [signed, averaged, states, mul_zero, sub_zero]

end ExactWeakEquality

private theorem faceFlux_sound {q : Nat} (gamma : ℚ) (nodes : Values NodalEntropyData q) (p terms : Nat) :
    (faceFlux nodes p terms gamma).Fits (nodeSum gamma nodes) :=
  foldSumFits nodes.toArray (fun node => node.flux p terms gamma) (·.value gamma)
    (fun node => node.flux_sound p terms gamma)

private theorem weakOutside_sound {q p : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q) (dt : ℚ)
    (terms : Nat) (f : Fin c.mesh.outside)
    (valid : ∀ i : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[i].get = true) :
    (weakOutside data
      (evaluateMeanStageEntropy p terms c dt data.input data.output data.insideTransfer
        data.outsideTransfer).boundary terms f).Fits (realOutside data f) := by
  unfold weakOutside weakDirectIsZero realOutside
  cases h : data.exterior[f] with
  | some nodes => exact faceFlux_sound c.gammaExact nodes p terms
  | none =>
    dsimp only
    split
    · rw [zeroDirect_sound _ _ _ _ ‹zeroDirect _ _ _ _ = true›]
      exact budgetZeroFits p
    · exact evaluateMeanStageEntropy_boundary_sound p terms c dt data.input data.output
        data.insideTransfer data.outsideTransfer f (valid _)

theorem weakBudgetAt_sound {q p : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q) (dt : ℚ)
    (weights : Array ℚ) (boxes : Values (Eval p) c.mesh.cells)
    (valid : ∀ i : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[i].get = true)
    (success : weakBudgetAt data dt weights p = .ok boxes) (i : Fin c.mesh.cells) :
    boxes[i].Fits (weakBudgetValue data dt weights i) := by
  unfold weakBudgetAt at success
  split at success
  · cases success
  · split at success
    · cases success
    · injection success with same
      rw [← same]
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, weakBudgetValue]
      apply Eval.fitsSub
      · exact foldSumFits (sampleTerms weights data.samples[i])
          (fun (w, u) => interval p w * stateEntropy p (epoLogTerms p) c.gammaExact u)
          (fun (w, u) => (w : ℝ) * Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState u.get))
          (fun (w, u) => Eval.fitsMul (Eval.fitsConstant p w) (stateEntropy_sound p (epoLogTerms p) c.gammaExact u))
      · apply Eval.fitsMul (Eval.fitsConstant p (dt / c.mesh.exact.volume[i]))
        refine scatterFits c.mesh.exact _ _ _ _ ?_ ?_ i
        · intro f
          simp only [Fin.getElem_fin, Vector.getElem_map]
          exact faceFlux_sound c.gammaExact data.interior[f.val] p (epoLogTerms p)
        · intro f
          simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using weakOutside_sound data dt (epoLogTerms p) f valid

/-- Direct-law allowances are fixed at zero. Changing the candidate output
does not change any original mean or applied boundary transfer in the target. -/
theorem weakBudgetAt_output_irrelevant {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (precision : Nat) (other : Cells ℚ c.mesh.cells) :
    weakBudgetAt { data with output := other } dt weights precision =
      weakBudgetAt data dt weights precision := rfl

private def budgetCell {p n : Nat} (get : Thunk (Except FaceFailure (Values (Eval p) n)))
    (i : Fin n) : Eval p :=
  match get.get with
  | .ok row => row[i]
  | .error _ => ⟨.error .shape⟩

structure WeakBudgetCache (n : Nat) where
  at160 : Thunk (Except FaceFailure (Values (Eval 160) n))
  at320 : Thunk (Except FaceFailure (Values (Eval 320) n))
  at640 : Thunk (Except FaceFailure (Values (Eval 640) n))
  at1024 : Thunk (Except FaceFailure (Values (Eval 1024) n))

/-- Keep the thunks in a stage value. Returning a curried cell function lets
native arity raising recreate the thunks at each cell lookup. -/
@[noinline] def weakBudgetCache {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) : WeakBudgetCache c.mesh.cells :=
  ⟨Thunk.mk (fun _ => weakBudgetAt data dt weights 160),
    Thunk.mk (fun _ => weakBudgetAt data dt weights 320),
    Thunk.mk (fun _ => weakBudgetAt data dt weights 640),
    Thunk.mk (fun _ => weakBudgetAt data dt weights 1024)⟩

def WeakBudgetCache.ceiling {n : Nat} (cache : WeakBudgetCache n) (i : Fin n) : EntropyCeiling :=
  ⟨fun p =>
    if h : 160 = p then h ▸ budgetCell cache.at160 i
    else if h : 320 = p then h ▸ budgetCell cache.at320 i
    else if h : 640 = p then h ▸ budgetCell cache.at640 i
    else if h : 1024 = p then h ▸ budgetCell cache.at1024 i
    else ⟨.error .invalidParameters⟩⟩

private def cachedBudgetError {p n : Nat}
    (get : Thunk (Except FaceFailure (Values (Eval p) n))) : Option String :=
  match get.get with
  | .error problem => some problem.reason
  | .ok _ => none

def WeakBudgetCache.retainConstructionErrors {n : Nat} (cache : WeakBudgetCache n)
    (problem : FaceFailure) : FaceFailure :=
  let errors := problem.evidence.budgetRungs.filterMap fun (p, result) =>
    match result with
    | .ok _ => none
    | .error _ =>
      let reason := match p with
        | 160 => cachedBudgetError cache.at160
        | 320 => cachedBudgetError cache.at320
        | 640 => cachedBudgetError cache.at640
        | 1024 => cachedBudgetError cache.at1024
        | _ => none
      reason.map (p, ·)
  { problem with evidence := { problem.evidence with budgetConstructionErrors := errors } }

private theorem cachedBudget_sound {q p : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells)
    (valid : ∀ j : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[j].get = true) :
    (budgetCell (Thunk.mk fun _ => weakBudgetAt data dt weights p) i).Fits
      (weakBudgetValue data dt weights i) := by
  unfold budgetCell Thunk.get
  dsimp only
  split
  · exact weakBudgetAt_sound data dt weights _ valid ‹_ = _› i
  · trivial

theorem weakBudgetCeilings_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells)
    (valid : ∀ j : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[j].get = true) (p : Nat) :
    (((weakBudgetCache data dt weights).ceiling i).evaluate p).Fits (weakBudgetValue data dt weights i) := by
  unfold WeakBudgetCache.ceiling weakBudgetCache
  dsimp only
  split
  · subst p
    exact cachedBudget_sound data dt weights i valid
  · split
    · subst p
      exact cachedBudget_sound data dt weights i valid
    · split
      · subst p
        exact cachedBudget_sound data dt weights i valid
      · split
        · subst p
          exact cachedBudget_sound data dt weights i valid
        · trivial

def weakMeanResidual (gamma : ℚ) (mean : ExactState) (ceiling : EntropyCeiling) : EntropyCeiling :=
  ⟨fun p => stateEntropy p (epoLogTerms p) gamma mean - ceiling.evaluate p⟩

theorem checkedWeakMean_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells)
    (valid : ∀ j : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[j].get = true)
    (checked : Nonpositive (weakMeanResidual c.gammaExact data.output[i] ((weakBudgetCache data dt weights).ceiling i))) :
    Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState data.output[i].get) ≤
      weakBudgetValue data dt weights i := by
  apply sub_nonpos.mp
  exact checked.sound fun p => Eval.fitsSub (stateEntropy_sound p (epoLogTerms p) c.gammaExact data.output[i])
    (weakBudgetCeilings_sound data dt weights i valid p)

private def weakMeanBranch {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (weights : Option (Array ℚ)) (i : Fin c.mesh.cells) (budget : EntropyCeiling) :
    Bool × EntropyCeiling :=
  entropyIdentityBranch (weights.any (fun w => data.exactMeanEquality w i))
    (weakMeanResidual c.gammaExact data.output[i] budget)

def weakMeanResidualWithEquality {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (weights : Array ℚ) (i : Fin c.mesh.cells) (budget : EntropyCeiling) : EntropyCeiling :=
  (weakMeanBranch data (some weights) i budget).2

theorem weakMeanResidualWithEquality_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells)
    (valid : ∀ j : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[j].get = true) (p : Nat) :
    ((weakMeanResidualWithEquality data weights i ((weakBudgetCache data dt weights).ceiling i)).evaluate p).Fits
      (Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState data.output[i].get) -
        weakBudgetValue data dt weights i) := by
  simp only [weakMeanResidualWithEquality, weakMeanBranch, entropyIdentityBranch, Option.any_some]
  split
  · rw [data.exactMeanEquality_sound dt weights i ‹_›, sub_self]
    exact budgetZeroFits p
  · exact Eval.fitsSub (stateEntropy_sound p (epoLogTerms p) c.gammaExact data.output[i])
      (weakBudgetCeilings_sound data dt weights i valid p)

structure WeakMeanEvidence where
  precision : Nat
  box : E1.Interval.Dyadic
  exactIdentity : Bool

def weakMeanResidualJson (row : WeakMeanEvidence) : Json :=
  blendIntervalJson (some row.precision) (some row.box)
    (if row.exactIdentity then some "same-entropy-record" else none)

private def checkWeakMeanEvidence {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (budget : EntropyCeiling) (i : Fin c.mesh.cells) (exactWeights : Option (Array ℚ)) (record : Bool) :
    Except FaceFailure WeakMeanEvidence := do
  unless admissibleQ c.gammaExact data.output[i].get do throw { reason := "infeasible-epo-mean" }
  let (identity, residual) := weakMeanBranch data exactWeights i budget
  let checked ← checkNonpositive residual record
  return ⟨checked.precision, checked.box, identity⟩

private theorem checkWeakMeanEvidence_sound {record : Bool} {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (i : Fin c.mesh.cells)
    (valid : ∀ j : Fin c.mesh.cells, admissibleQ c.gammaExact data.input[j].get = true)
    (row : WeakMeanEvidence)
    (checked : checkWeakMeanEvidence data ((weakBudgetCache data dt weights).ceiling i) i (some weights) record =
      .ok row) :
    let residual := Multidimensional.physicalEulerEntropy c.gammaExact
      (EulerFace.castState data.output[i].get) - weakBudgetValue data dt weights i
    admissibleQ c.gammaExact data.output[i].get = true ∧ row.box.hi ≤ 0 ∧ row.box.Contains residual ∧
      (row.exactIdentity = true → data.exactMeanEquality weights i = true ∧ residual = 0) := by
  dsimp only
  unfold checkWeakMeanEvidence at checked
  simp only [Bind.bind, Except.bind] at checked
  split at checked
  · rename_i admitted
    let branch := weakMeanBranch data (some weights) i ((weakBudgetCache data dt weights).ceiling i)
    cases h : checkNonpositive branch.2 record with
    | error problem =>
      have : checkNonpositive (weakMeanBranch data (some weights) i
        ((weakBudgetCache data dt weights).ceiling i)).2 record = .error problem := h
      rw [this] at checked
      cases checked
    | ok witness =>
      have : checkNonpositive (weakMeanBranch data (some weights) i
        ((weakBudgetCache data dt weights).ceiling i)).2 record = .ok witness := h
      rw [this] at checked
      cases checked
      have contained := weakMeanResidualWithEquality_sound data dt weights i valid witness.precision
      change ((branch.2.evaluate witness.precision).Fits _) at contained
      rw [Eval.Fits, witness.binding] at contained
      refine ⟨admitted, witness.nonpositive, contained, ?_⟩
      intro exact
      have equal : data.exactMeanEquality weights i = true := by
        change branch.1 = true at exact
        simp only [branch, weakMeanBranch, entropyIdentityBranch, Option.any_some] at exact
        split at exact
        · assumption
        · cases exact
      refine ⟨equal, ?_⟩
      rw [data.exactMeanEquality_sound dt weights i equal, sub_self]
  · cases checked

def checkWeakMean {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (budget : EntropyCeiling) (i : Fin c.mesh.cells) (exactWeights : Option (Array ℚ) := none) :
    Except FaceFailure (Nat × E1.Interval.Dyadic) := do
  let evidence ← checkWeakMeanEvidence data budget i exactWeights false
  return (evidence.precision, evidence.box)

/-- Check admissibility and the weak mean inequality before re-reconstructing. -/
def checkWeakMeans {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (budget : Fin c.mesh.cells → EntropyCeiling) (exactWeights : Option (Array ℚ) := none) :
    Except (Fin c.mesh.cells × FaceFailure) (Values (Nat × E1.Interval.Dyadic) c.mesh.cells) :=
  Vector.ofFnM fun i => (checkWeakMean data (budget i) i exactWeights).mapError (i, ·)

def checkWeakMeansRecorded {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (budget : Fin c.mesh.cells → EntropyCeiling) :
    Except (Fin c.mesh.cells × FaceFailure) (Values (Nat × E1.Interval.Dyadic) c.mesh.cells) :=
  Vector.ofFnM fun i => ((checkWeakMeanEvidence data (budget i) i none true).map
    (fun evidence => (evidence.precision, evidence.box))).mapError (i, ·)

private theorem ofFnM_accepted {ε α : Type} {n : Nat}
    (f : Fin n → Except ε α) (rows : Values α n)
    (accepted : Vector.ofFnM f = .ok rows) (i : Fin n) : f i = .ok rows[i] := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ] at accepted
    cases previous : Vector.ofFnM (fun j : Fin n => f j.castSucc) with
    | error problem => simp [previous, bind, Except.bind] at accepted
    | ok preceding =>
      cases last : f (Fin.last n) with
      | error problem => simp [previous, last, bind, Except.bind] at accepted
      | ok final =>
        simp only [previous, last, bind, Except.bind, pure, Except.pure] at accepted
        cases accepted
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using last
        · simpa using ih (fun j : Fin n => f j.castSucc) preceding previous j

private def weakSeedRow {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (weights : Array ℚ) (cache : WeakBudgetCache c.mesh.cells) (record : Bool)
    (i : Fin c.mesh.cells) : Except (Fin c.mesh.cells × FaceFailure) WeakMeanEvidence :=
  (checkWeakMeanEvidence data (cache.ceiling i) i (some weights) record).mapError fun problem =>
    (i, if record then cache.retainConstructionErrors problem else problem)

private def checkWeakSeedEvidenceWithCacheUsing {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (record : Bool) :
    Except (Fin c.mesh.cells × FaceFailure) (WeakBudgetCache c.mesh.cells × Values WeakMeanEvidence c.mesh.cells) :=
  match (List.finRange c.mesh.cells).find? fun i => !(admissibleQ c.gammaExact data.input[i].get) with
  | some i => .error (i, { reason := "infeasible-epo-input-mean" })
  | none =>
    let cache := weakBudgetCache data dt weights
    (Vector.ofFnM (weakSeedRow data weights cache record)).map (cache, ·)

private def checkWeakSeedEvidenceUsing {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (record : Bool) :
    Except (Fin c.mesh.cells × FaceFailure) (Values WeakMeanEvidence c.mesh.cells) :=
  (checkWeakSeedEvidenceWithCacheUsing data dt weights record).map Prod.snd

private theorem checkWeakSeedEvidenceUsing_sound {record : Bool} {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (rows : Values WeakMeanEvidence c.mesh.cells)
    (accepted : checkWeakSeedEvidenceUsing data dt weights record = .ok rows) (i : Fin c.mesh.cells) :
    let row := rows[i]
    let residual := Multidimensional.physicalEulerEntropy c.gammaExact
      (EulerFace.castState data.output[i].get) - weakBudgetValue data dt weights i
    admissibleQ c.gammaExact data.output[i].get = true ∧ row.box.hi ≤ 0 ∧ row.box.Contains residual ∧
      (row.exactIdentity = true → data.exactMeanEquality weights i = true ∧ residual = 0) := by
  unfold checkWeakSeedEvidenceUsing checkWeakSeedEvidenceWithCacheUsing at accepted
  split at accepted
  · cases accepted
  · rename_i valid
    simp only [List.find?_eq_none, List.mem_finRange, forall_const] at valid
    have admitted (j : Fin c.mesh.cells) : admissibleQ c.gammaExact data.input[j].get = true := by
      cases h : admissibleQ c.gammaExact data.input[j].get
      · exact False.elim (valid j (congrArg Bool.not h))
      · rfl
    let compare := weakSeedRow data weights (weakBudgetCache data dt weights) record
    have checked : Vector.ofFnM compare = .ok rows := by
      change ((Vector.ofFnM compare).map (weakBudgetCache data dt weights, ·)).map Prod.snd = .ok rows at accepted
      cases h : Vector.ofFnM compare with
      | error _ => simp [h, Except.map] at accepted
      | ok _ =>
        simp [h, Except.map] at accepted ⊢
        exact accepted
    have result := ofFnM_accepted _ rows checked i
    dsimp only [compare, weakSeedRow] at result
    cases h : checkWeakMeanEvidence data ((weakBudgetCache data dt weights).ceiling i) i (some weights) record with
    | error cause => simp [h, Except.mapError] at result
    | ok evidence =>
      simp [h, Except.mapError] at result
      exact checkWeakMeanEvidence_sound data dt weights i admitted rows[i] (h.trans (congrArg Except.ok result))

private theorem checkedWeakCacheUsing_sound {record : Bool} {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (cache : WeakBudgetCache c.mesh.cells)
    (rows : Values WeakMeanEvidence c.mesh.cells)
    (checked : checkWeakSeedEvidenceWithCacheUsing data dt weights record = .ok (cache, rows))
    (i : Fin c.mesh.cells) :
    (⟨cache.ceiling i, if rows[i].exactIdentity then some data.output[i] else none⟩ :
      InheritedEntropyBudget).Sound c.gammaExact (weakBudgetValue data dt weights i) := by
  have mapped : checkWeakSeedEvidenceUsing data dt weights record = .ok rows := by
    simp [checkWeakSeedEvidenceUsing, checked, Except.map]
  have equality := (checkWeakSeedEvidenceUsing_sound data dt weights rows mapped i).2.2.2
  have admitted (j : Fin c.mesh.cells) : admissibleQ c.gammaExact data.input[j].get = true := by
    unfold checkWeakSeedEvidenceWithCacheUsing at checked
    split at checked
    · contradiction
    · rename_i valid
      simp only [List.find?_eq_none, List.mem_finRange, forall_const] at valid
      cases h : admissibleQ c.gammaExact data.input[j].get
      · exact False.elim (valid j (congrArg Bool.not h))
      · rfl
  have cache_eq : cache = weakBudgetCache data dt weights := by
    unfold checkWeakSeedEvidenceWithCacheUsing at checked
    split at checked
    · contradiction
    · cases h : Vector.ofFnM (weakSeedRow data weights (weakBudgetCache data dt weights) record) with
      | error _ => simp [h, Except.map] at checked
      | ok _ =>
        simp [h, Except.map] at checked
        exact checked.1.symm
  refine ⟨fun p => cache_eq ▸ weakBudgetCeilings_sound data dt weights i admitted p, ?_⟩
  intro state same
  split at same
  · rename_i identity
    have result := (equality identity).2
    cases same
    exact (sub_eq_zero.mp result).symm
  · contradiction

def meanEntropyNodeJson (node : NodalEntropyData) : Json :=
  Json.mkObj [
    ("left", exactValues node.left), ("right", exactValues node.right),
    ("area", toJson #[toString node.area.1, toString node.area.2]),
    ("coefficient", toJson (toString node.coefficient)), ("weight", toJson (toString node.weight)),
    ("native", (node.nativeOperands.map fun raw => Json.mkObj [
      ("left_words", toJson (nativeWords raw.left)), ("right_words", toJson (nativeWords raw.right)),
      ("coefficient_word", toJson (CaseFile.word raw.coefficient)),
      ("weight_word", toJson (CaseFile.word raw.weight))]).getD .null)]

private def budgetRungJson (construction : Array (Nat × String)) (rung : Nat × Result) : Json :=
  let (p, value) := rung
  let fields := [("precision_bits", toJson p)]
  match value with
  | .error problem => Json.mkObj (fields ++ [
    ("decision", toJson "evaluation-error"), ("interval_error", toJson (reprStr problem)),
    ("budget_error", toJson ((construction.find? (fun row => row.1 == p)).map Prod.snd))])
  | .ok box => Json.mkObj (fields ++ [
    ("decision", toJson (if box.hi ≤ 0 then "nonpositive" else if 0 < box.lo then "positive" else "touches-zero")),
    ("residual", boundsJson box)])

private def weakIdentityJson {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (site : MeanBudgetSite) (weights : Array ℚ) (cell : Fin c.mesh.cells) : Json :=
  match site with
  | .epoForward | .reconstructionLowWeak =>
    let mean := data.input[cell]
    let same := data.output[cell] == mean
    let count := weights.size == data.samples[cell].size
    let sampled := weakSampleFactor data weights cell
    let flux := weakFluxMultiplier data mean cell
    let first := if !same then some "output-equals-mean"
      else if !count then some "sample-count"
      else if sampled != some 1 then some "sample-multiplier"
      else if flux != some 0 then some "flux-multiplier" else none
    Json.mkObj [
      ("status", toJson (if first.isNone then "true" else "false")),
      ("first_failed", toJson first), ("same_mean", toJson same), ("matching_sample_count", toJson count),
      ("sample_multiplier", toJson (sampled.map toString)), ("flux_multiplier", toJson (flux.map toString))]
  | _ => Json.mkObj [("status", "not-tested")]

def weakMeanDecisionRecorded (problem : FaceFailure) (outputAdmissible : Bool) : Bool :=
  if outputAdmissible then !problem.evidence.budgetRungs.isEmpty
  else problem.reason == "infeasible-epo-mean"

/-- Capture the two weak-mean refusal sites from the same prepared data
and ordered faces that produced the failed update. -/
def withWeakMeanRefusal {q : Nat} {c : PhysicalConfig} {E : Type}
    (data : WeakBudgetData c q) (site : MeanBudgetSite) (dt time : Float) (weights : Array ℚ)
    (before after : Cells Float c.mesh.cells)
    (inside : Values (IntegratedFace c.mesh.cells q (InteriorNode E)) c.mesh.inside)
    (outside : Values (IntegratedFace c.mesh.cells q (BoundaryNode E)) c.mesh.outside)
    (samples : PhysicalSamples NativeState q) (cell : Fin c.mesh.cells) (problem : FaceFailure) : FaceFailure := Id.run do
  let admissible := admissibleQ c.gammaExact data.output[cell].get
  unless weakMeanDecisionRecorded problem admissible do return problem
  let fields := [("cell", toJson cell.val), ("dimension", toJson c.dimension),
    ("all_input_means_admissible", toJson (data.input.toArray.all fun state => admissibleQ c.gammaExact state.get)),
    ("output_admissible", toJson admissible)]
  let payload ← if !admissible then pure (Json.mkObj fields) else do
    let mut incidences := #[]
    let native := Indexed2D.mesh c.mesh.native c.mesh.nativeTopology
    let areaWords (area : Area Float) := toJson #[CaseFile.word area.1, CaseFile.word area.2]
    for face in native.orderedFaces do
      match face with
      | .inl f =>
        let geometry := c.mesh.exact.interior[f]
        let included := fun incoming => if incoming then geometry.neighbor == cell else geometry.owner == cell
        for incoming in [false, true] do
          if included incoming then
            incidences := incidences.push (Json.mkObj [
              ("kind", "interior"), ("face", toJson f.val), ("incoming", toJson incoming),
              ("owner", toJson geometry.owner.val), ("neighbor", toJson geometry.neighbor.val),
              ("area_words", areaWords inside[f].geometry.area),
              ("state_transfer_words", toJson (nativeWords inside[f].transfer)),
              ("entropy_kind", "nodes"), ("entropy_nodes", .arr (data.interior[f].toArray.map meanEntropyNodeJson))])
      | .inr f =>
        let (owner, area) := c.mesh.exact.boundary[f]
        if owner == cell then
          let nodes := data.exterior[f]
          let law := if nodes.isSome then "nodes" else if weakDirectIsZero data f then "zero-direct" else "direct"
          incidences := incidences.push (Json.mkObj [
            ("kind", "boundary"), ("face", toJson f.val), ("incoming", toJson false),
            ("owner", toJson owner.val), ("patch", toJson (c.patch f).name),
            ("regimes", toJson (outside[f].nodes.toArray.map fun node => node.realized.resolved.name)),
            ("area", toJson #[toString area.1, toString area.2]), ("area_words", areaWords outside[f].geometry.area),
            ("state_transfer_words", toJson (nativeWords outside[f].transfer)),
            ("entropy_kind", toJson law), ("entropy_nodes", .arr ((nodes.map (·.toArray)).getD #[] |>.map meanEntropyNodeJson))])
    let columns := (samples.columns[cell.val]?.map (·.toArray)).getD #[]
    let rows := (samples.rows[cell.val]?.map (·.toArray)).getD #[]
    let pointWords := (recordedSampleValues (columns ++ rows)).map nativeWords
    pure (Json.mkObj (fields ++ [
      ("gamma", toJson (toString c.gammaExact)), ("dt_word", toJson (CaseFile.word dt)),
      ("native_volume_word", toJson (CaseFile.word c.mesh.native.volume[cell])),
      ("exact_volume", toJson (toString c.mesh.exact.volume[cell])),
      ("input_words", .arr (before.toArray.map fun state => toJson (nativeWords state))),
      ("output_words", toJson (nativeWords after[cell])),
      ("sample_words", toJson pointWords), ("sample_weights", toJson (weights.map toString)),
      ("identity", weakIdentityJson data site weights cell),
      ("incidences", .arr incidences),
      ("rungs", .arr (problem.evidence.budgetRungs.map (budgetRungJson problem.evidence.budgetConstructionErrors)))]))
  let timed := problem.atTime time
  return { timed with evidence := { timed.evidence with meanBudget := some ⟨site, payload⟩ } }

def checkWeakSeedEvidenceWithCache {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) :
    Except (Fin c.mesh.cells × FaceFailure) (WeakBudgetCache c.mesh.cells × Values WeakMeanEvidence c.mesh.cells) :=
  checkWeakSeedEvidenceWithCacheUsing data dt weights false

def checkWeakSeedEvidence {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) :
    Except (Fin c.mesh.cells × FaceFailure) (Values WeakMeanEvidence c.mesh.cells) :=
  checkWeakSeedEvidenceUsing data dt weights false

theorem checkWeakSeedEvidence_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (rows : Values WeakMeanEvidence c.mesh.cells)
    (accepted : checkWeakSeedEvidence data dt weights = .ok rows) (i : Fin c.mesh.cells) :
    let row := rows[i]
    let residual := Multidimensional.physicalEulerEntropy c.gammaExact
      (EulerFace.castState data.output[i].get) - weakBudgetValue data dt weights i
    admissibleQ c.gammaExact data.output[i].get = true ∧ row.box.hi ≤ 0 ∧ row.box.Contains residual ∧
      (row.exactIdentity = true → data.exactMeanEquality weights i = true ∧ residual = 0) :=
  checkWeakSeedEvidenceUsing_sound data dt weights rows accepted i

theorem checkedWeakCache_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (cache : WeakBudgetCache c.mesh.cells)
    (rows : Values WeakMeanEvidence c.mesh.cells)
    (checked : checkWeakSeedEvidenceWithCache data dt weights = .ok (cache, rows))
    (i : Fin c.mesh.cells) :
    (⟨cache.ceiling i, if rows[i].exactIdentity then some data.output[i] else none⟩ :
      InheritedEntropyBudget).Sound c.gammaExact (weakBudgetValue data dt weights i) :=
  checkedWeakCacheUsing_sound data dt weights cache rows checked i

def checkWeakSeedEvidenceWithCacheRecorded {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) :
    Except (Fin c.mesh.cells × FaceFailure) (WeakBudgetCache c.mesh.cells × Values WeakMeanEvidence c.mesh.cells) :=
  checkWeakSeedEvidenceWithCacheUsing data dt weights true

private theorem ofFnM_eraseError {ε δ α : Type} {n : Nat}
    (f g : Fin n → Except ε α) (erase : ε → δ)
    (same : ∀ i, (f i).mapError erase = (g i).mapError erase) :
    (Vector.ofFnM f).mapError erase = (Vector.ofFnM g).mapError erase := by
  induction n with
  | zero => simp [Vector.ofFnM_zero]
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ]
    have previous := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => same i.castSucc)
    have last := same (Fin.last n)
    cases a : Vector.ofFnM (fun i : Fin n => f i.castSucc) <;>
      cases b : Vector.ofFnM (fun i : Fin n => g i.castSucc) <;>
      cases x : f (Fin.last n) <;> cases y : g (Fin.last n) <;>
      simp_all [bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Recording the ladder preserves the weak decision, including the first refusing cell and reason. -/
theorem checkWeakSeedEvidenceWithCacheRecorded_erases {q : Nat} {c : PhysicalConfig}
    (data : WeakBudgetData c q) (dt : ℚ) (weights : Array ℚ) :
    (checkWeakSeedEvidenceWithCacheRecorded data dt weights).mapError (fun p => (p.1, p.2.reason)) =
      (checkWeakSeedEvidenceWithCache data dt weights).mapError (fun p => (p.1, p.2.reason)) := by
  unfold checkWeakSeedEvidenceWithCacheRecorded checkWeakSeedEvidenceWithCache
    checkWeakSeedEvidenceWithCacheUsing
  split
  · rfl
  · let cache := weakBudgetCache data dt weights
    let erase := fun p : Fin c.mesh.cells × FaceFailure => (p.1, p.2.reason)
    have same := ofFnM_eraseError (weakSeedRow data weights cache true) (weakSeedRow data weights cache false)
      erase (fun i => by
        let branch := weakMeanBranch data (some weights) i (cache.ceiling i)
        have equal := checkNonpositive_recorded_erases branch.2
        by_cases admitted : admissibleQ c.gammaExact data.output[i].get = true
        · cases a : checkNonpositive branch.2 true <;> cases b : checkNonpositive branch.2 false <;>
            simp_all [weakSeedRow, checkWeakMeanEvidence, Except.mapError, erase,
              WeakBudgetCache.retainConstructionErrors, bind, Except.bind, pure, Except.pure, branch]
        · simp only [weakSeedRow, checkWeakMeanEvidence, bind, Except.bind, admitted]
          rfl)
    change (Except.map (cache, ·) (Vector.ofFnM (weakSeedRow data weights cache true))).mapError erase =
      (Except.map (cache, ·) (Vector.ofFnM (weakSeedRow data weights cache false))).mapError erase
    cases a : Vector.ofFnM (weakSeedRow data weights cache true) <;>
      cases b : Vector.ofFnM (weakSeedRow data weights cache false) <;>
      simp_all [Except.map, Except.mapError]

theorem checkedWeakCacheRecorded_sound {q : Nat} {c : PhysicalConfig} (data : WeakBudgetData c q)
    (dt : ℚ) (weights : Array ℚ) (cache : WeakBudgetCache c.mesh.cells)
    (rows : Values WeakMeanEvidence c.mesh.cells)
    (checked : checkWeakSeedEvidenceWithCacheRecorded data dt weights = .ok (cache, rows))
    (i : Fin c.mesh.cells) :
    (⟨cache.ceiling i, if rows[i].exactIdentity then some data.output[i] else none⟩ :
      InheritedEntropyBudget).Sound c.gammaExact (weakBudgetValue data dt weights i) :=
  checkedWeakCacheUsing_sound data dt weights cache rows checked i

end CFDLean.Exec.FV.Contracts.EulerHO

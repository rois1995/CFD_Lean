import CFDLean.Exec.FV.Contracts.EulerBoundary.StageExecution
import CFDLean.Exec.FV.Contracts.EulerBoundary.ReferenceSemantics
import CFDLean.Exec.FV.Contracts.EulerFace.Driver

/-! Conservative and outward logarithmic ledgers evaluated on the saved stage data. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Lean
open Mesh2D (Values Area)
open E1.Interval
open scoped BigOperators

def nativeWords (q : CartesianEuler.State Float) : Array String := q.toArray.map CaseFile.word

def statesJson {n : Nat} (u : Cells Float n) : Json := toJson (u.toArray.map nativeWords)

def exactDigest {n : Nat} (u : Cells ℚ n) : String :=
  F7Driver.exactStateDigest u.toArray

def exactValues (q : CartesianEuler.State ℚ) : Json := toJson (q.toArray.map toString)

def boundsJson (q : E1.Interval.Dyadic) : Json :=
  Json.mkObj [("lower", toJson (toString q.lo)), ("upper", toJson (toString q.hi))]

private def C (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

private structure EntropyEval (p : Nat) where
  eta : Eval p
  gradient : CartesianEuler.State (Eval p)

private def entropyEval (p terms : Nat) (g : ℚ) (u : CartesianEuler.State ℚ) : EntropyEval p :=
  let rho := u[0]
  let pr := Mesh2D.Euler.pressure g u.get
  let s := evalLog terms (C p pr) - C p g * evalLog terms (C p rho)
  let c := (g-1)/pr
  let kinetic := (u[1]*u[1] + u[2]*u[2])/(2*rho)
  ⟨C p (-rho) * s, #v[C p (g-c*kinetic) - s, C p (c*u[1]), C p (c*u[2]), C p (-(c*rho))]⟩

theorem entropyEval_sound (p terms : Nat) (g : ℚ) (u : CartesianEuler.State ℚ) :
    let real := EulerFace.castState u.get
    (entropyEval p terms g u).eta.Fits (Multidimensional.physicalEulerEntropy g real) ∧
      ∀ k : Fin 4, ((entropyEval p terms g u).gradient.get k).Fits (entropyVariables g real k) := by
  let rho : ℚ := u[0]
  let pr := Mesh2D.Euler.pressure g u.get
  let c := (g-1)/pr
  let kinetic := (u[1]*u[1] + u[2]*u[2])/(2*rho)
  let real := EulerFace.castState u.get
  have pressureCast : (pr : ℝ) = Mesh2D.Euler.pressure (g : ℝ) real := by
    simp [pr, real, Mesh2D.Euler.pressure, EulerFace.castState]
  let entropy := evalLog terms (C p pr) - C p g * evalLog terms (C p rho)
  have sF := Eval.fitsSub (evalLog_fits (n := terms) (Eval.fitsConstant p pr))
    (Eval.fitsMul (Eval.fitsConstant p g) (evalLog_fits (n := terms) (Eval.fitsConstant p rho)))
  change entropy.Fits (Real.log (pr : ℝ) - (g : ℝ) * Real.log (rho : ℝ)) at sF
  constructor
  · change (C p (-rho) * entropy).Fits
      (-(rho : ℝ) * (Real.log (Mesh2D.Euler.pressure (g : ℝ) real) - (g : ℝ)*Real.log (rho : ℝ)))
    rw [← pressureCast, ← Rat.cast_neg]
    exact Eval.fitsMul (Eval.fitsConstant p (-rho)) sF
  · intro k
    let pressure := Mesh2D.Euler.pressure (g : ℝ) real
    let specific := Real.log pressure - (g : ℝ) * Real.log (rho : ℝ)
    have slope : (c : ℝ) = ((g : ℝ)-(1 : ℝ))/pressure := by
      change _ = _ / Mesh2D.Euler.pressure _ real
      push_cast [c]
      rw [pressureCast]
    have kin : (kinetic : ℝ) = (real 1*real 1 + real 2*real 2)/(2*real 0) := by
      simp [kinetic, rho, real, EulerFace.castState]
      rfl
    fin_cases k
    · change (C p (g-c*kinetic) - entropy).Fits
        ((g : ℝ) - specific - ((g : ℝ)-(1 : ℝ))/pressure * ((real 1*real 1 + real 2*real 2)/(2*real 0)))
      rw [← slope, ← kin]
      have h : (g : ℝ) - specific - (c : ℝ) * (kinetic : ℝ) =
          ((g-c*kinetic : ℚ) : ℝ) - (Real.log (pr : ℝ) - (g : ℝ) * Real.log (rho : ℝ)) := by
        dsimp only [specific, pressure]
        rw [← pressureCast]
        push_cast
        ring
      rw [h]
      exact Eval.fitsSub (Eval.fitsConstant p (g-c*kinetic)) sF
    · change (C p (c*u[1])).Fits (((g : ℝ)-(1 : ℝ))/pressure * (u[1] : ℝ))
      rw [← slope, ← Rat.cast_mul]
      exact Eval.fitsConstant p (c*u[1])
    · change (C p (c*u[2])).Fits (((g : ℝ)-(1 : ℝ))/pressure * (u[2] : ℝ))
      rw [← slope, ← Rat.cast_mul]
      exact Eval.fitsConstant p (c*u[2])
    · change (C p (-(c*rho))).Fits (-(((g : ℝ)-(1 : ℝ))/pressure * (rho : ℝ)))
      rw [← slope, ← Rat.cast_mul, ← Rat.cast_neg]
      exact Eval.fitsConstant p (-(c*rho))

private def pairing {p : Nat} (w : CartesianEuler.State (Eval p)) (q : CartesianEuler.State ℚ) : Eval p :=
  w[0]*C p q[0] + w[1]*C p q[1] + w[2]*C p q[2] + w[3]*C p q[3]

private theorem pairing_fits {p : Nat} {w : CartesianEuler.State (Eval p)}
    {values : Mesh2D.Euler.State ℝ} (q : CartesianEuler.State ℚ)
    (fit : ∀ i : Fin 4, (w.get i).Fits (values i)) :
    (pairing w q).Fits (statePairing values (EulerFace.castState q.get)) := by
  exact Eval.fitsAdd (Eval.fitsAdd (Eval.fitsAdd
    (Eval.fitsMul (fit 0) (Eval.fitsConstant p q[0]))
    (Eval.fitsMul (fit 1) (Eval.fitsConstant p q[1])))
    (Eval.fitsMul (fit 2) (Eval.fitsConstant p q[2])))
    (Eval.fitsMul (fit 3) (Eval.fitsConstant p q[3]))

/-- Enclose the entropy-variable pairing used by the mean transfer and tangent checks. -/
def evaluateEntropyPair (p terms : Nat) (gamma : ℚ) (mean delta : CartesianEuler.State ℚ) : Eval p :=
  pairing (entropyEval p terms gamma mean).gradient delta

theorem evaluateEntropyPair_sound (p terms : Nat) (gamma : ℚ) (mean delta : CartesianEuler.State ℚ) :
    (evaluateEntropyPair p terms gamma mean delta).Fits
      (statePairing (entropyVariables gamma (EulerFace.castState mean.get)) (EulerFace.castState delta.get)) :=
  pairing_fits delta (entropyEval_sound p terms gamma mean).2

private def remainderEval {p : Nat} (before after : EntropyEval p) (u v : CartesianEuler.State ℚ) : Eval p :=
  let delta := Vector.zipWith (· - ·) v u
  after.eta - before.eta - pairing before.gradient delta

private theorem remainderEval_fits (p terms : Nat) (g : ℚ) (u v : CartesianEuler.State ℚ) :
    let l := EulerFace.castState u.get
    let r := EulerFace.castState v.get
    (remainderEval (entropyEval p terms g u) (entropyEval p terms g v) u v).Fits
      (Multidimensional.physicalEulerEntropy g r - Multidimensional.physicalEulerEntropy g l -
        statePairing (entropyVariables g l) (r-l)) := by
  have lu := entropyEval_sound p terms g u
  have rv := entropyEval_sound p terms g v
  have delta : EulerFace.castState (Vector.zipWith (· - ·) v u).get =
      EulerFace.castState v.get - EulerFace.castState u.get := by
    funext k
    change (((_root_.Vector.zipWith (· - ·) v u)[k.val] : ℚ) : ℝ) = _
    rw [_root_.Vector.getElem_zipWith, Rat.cast_sub]
    rfl
  have fit := pairing_fits (Vector.zipWith (· - ·) v u) lu.2
  rw [delta] at fit
  exact Eval.fitsSub (Eval.fitsSub rv.1 lu.1) fit

private def potential (g : ℚ) (area : Area ℚ) (u : CartesianEuler.State ℚ) : ℚ :=
  (g-1) * Mesh2D.Euler.normalMomentum u.get area

private theorem sumEval_fits_aux {I : Type} {p : Nat} (xs : List I) (f : I → Eval p)
    (value : I → ℝ) (fit : ∀ i, (f i).Fits (value i))
    {z : Eval p} {a : ℝ} (acc : z.Fits a) :
    (xs.foldl (fun x i => x+f i) z).Fits (a+(xs.map value).sum) := by
  induction xs generalizing z a with
  | nil => simpa using acc
  | cons i xs ih =>
    simpa [add_assoc] using ih (Eval.fitsAdd acc (fit i))

private theorem sumEval_fits {n p : Nat} (f : Fin n → Eval p) (value : Fin n → ℝ)
    (fit : ∀ i, (f i).Fits (value i)) :
    ((List.finRange n).foldl (fun x i => x+f i) 0).Fits (∑ i, value i) := by
  have zero : (0 : Eval p).Fits (0 : ℝ) := by
    change (C p 0).Fits (0 : ℝ)
    simpa only [C, Rat.cast_zero] using Eval.fitsConstant p 0
  simpa [← List.ofFn_eq_map, List.sum_ofFn] using sumEval_fits_aux (List.finRange n) f value fit zero

private def integrate {p : Nat} {n : Nat} (mesh : Values ℚ n) (values : Values (Eval p) n) : Eval p :=
  (List.finRange n).foldl (fun acc i => acc + C p mesh[i] * values[i]) 0

private theorem integrate_fits {p n : Nat} (mesh : Values ℚ n) (values : Values (Eval p) n)
    (value : Fin n → ℝ) (fit : ∀ i : Fin n, values.get i |>.Fits (value i)) :
    (integrate mesh values).Fits (∑ i : Fin n, (mesh[i.val] : ℝ) * value i) :=
  sumEval_fits _ _ (fun i => Eval.fitsMul (Eval.fitsConstant p mesh[i]) (fit i))

/-- Entropy observations for one decoded cell and its weighted reconstruction samples. -/
structure SampleEntropyEvaluation (p : Nat) where
  meanEntropy : Eval p
  averagedEntropy : Eval p
  deficit : Eval p

/-- Use the same outward logarithm and accumulation as the boundary ledger.
This evaluates the supplied weights; mean reproduction is a separate reconstruction obligation. -/
def evaluateSampleEntropy (p terms : Nat) (g : ℚ) {n : Nat}
    (mean : CartesianEuler.State ℚ) (weights : Values ℚ n)
    (samples : Values (CartesianEuler.State ℚ) n) : SampleEntropyEvaluation p :=
  let center := (entropyEval p terms g mean).eta
  let average := integrate weights (samples.map fun u => (entropyEval p terms g u).eta)
  ⟨center, average, average - center⟩

theorem evaluateSampleEntropy_sound (p terms : Nat) (g : ℚ) {n : Nat}
    (mean : CartesianEuler.State ℚ) (weights : Values ℚ n)
    (samples : Values (CartesianEuler.State ℚ) n) :
    let observed := evaluateSampleEntropy p terms g mean weights samples
    let entropy := fun u : CartesianEuler.State ℚ =>
      Multidimensional.physicalEulerEntropy (g : ℝ) (EulerFace.castState u.get)
    let average := ∑ i : Fin n, (weights[i.val] : ℝ) * entropy samples[i]
    observed.meanEntropy.Fits (entropy mean) ∧ observed.averagedEntropy.Fits average ∧
      observed.deficit.Fits (average - entropy mean) := by
  dsimp only [evaluateSampleEntropy]
  have center := (entropyEval_sound p terms g mean).1
  have average := integrate_fits weights (samples.map fun q => (entropyEval p terms g q).eta)
    (fun i => Multidimensional.physicalEulerEntropy (g : ℝ) (EulerFace.castState samples[i].get))
    (fun i => by
      change ((samples.map fun q => (entropyEval p terms g q).eta)[i.val]).Fits _
      rw [Vector.getElem_map]
      exact (entropyEval_sound p terms g samples[i]).1)
  exact ⟨center, average, Eval.fitsSub average center⟩

/-- Enclose the entropy observations of the supplied binary64 samples.
The verifier decodes the words; it never replaces inadmissible samples with the mean. -/
def nativeSampleEntropy (p terms : Nat) (gamma : Float) {n : Nat}
    (mean : CartesianEuler.State Float) (weights : Values ℚ n)
    (samples : Values (CartesianEuler.State Float) n) :
    Except FaceFailure (SampleEntropyEvaluation p) := do
  let g ← exactWord gamma
  let center ← exactState mean
  let points ← samples.mapM exactState
  unless admissibleQ g center && points.toArray.all (admissibleQ g) do
    throw { reason := "inadmissible-entropy-sample" }
  unless weights.toArray.all (fun value => 0 ≤ value) &&
      weights.toArray.foldl (· + ·) 0 == 1 do
    throw { reason := "invalid-entropy-sample-weights" }
  return evaluateSampleEntropy p terms g (CartesianEuler.pack center) weights (points.map CartesianEuler.pack)

/-- State order used by the recorded quadrature weights and the entropy evaluator. -/
def recordedSampleValues {S : Type} (lines : Array (HighOrderNative.Samples S)) : Array S :=
  lines.flatMap fun line =>
    match line.middle with
    | none => #[line.left, line.right]
    | some middle => #[line.left, middle, line.right]

/-- Enclose the entropy of one recorded sample group in layout order. -/
def recordedSampleEntropy (p terms : Nat) (gamma : Float)
    (mean : CartesianEuler.State Float) (weights : Array ℚ)
    (lines : Array (HighOrderNative.Samples (CartesianEuler.State Float))) :
    Except FaceFailure (SampleEntropyEvaluation p) := do
  let values := recordedSampleValues lines
  if count : values.size = weights.size then
    nativeSampleEntropy p terms gamma mean weights.toVector ⟨values, count⟩
  else
    throw {reason := "entropy-sample-count-mismatch"}

def patchTransfersFor {α : Type} [Zero α] [Add α] (c : PhysicalConfig)
    (faces : Values (CartesianEuler.State α) c.mesh.outside) : Array (CartesianEuler.State α) :=
  c.patches.mapIdx fun p _ =>
    (List.finRange c.mesh.outside).foldl (fun acc f =>
      if c.patchIndex[f].val == p then Vector.zipWith (· + ·) acc faces[f] else acc)
      (Vector.replicate 4 0)

def patchTransfers {α : Type} [Zero α] [Add α] (c : PhysicalCase)
    (faces : Values (CartesianEuler.State α) c.mesh.outside) : Array (CartesianEuler.State α) :=
  patchTransfersFor c.config faces

def amounts {n : Nat} (volume : Values ℚ n) (u : Cells ℚ n) : CartesianEuler.State ℚ :=
  Vector.ofFn fun k => (List.finRange n).foldl (fun acc i => acc + volume[i]*u[i][k]) 0

def decodedCells {n : Nat} (u : Cells Float n) : Except FaceFailure (Cells ℚ n) :=
  u.mapM fun x => CartesianEuler.pack <$> exactState x

structure EntropyEnclosure (value : ℝ) where
  box : E1.Interval.Dyadic
  contains : box.Contains value


noncomputable def patchEntropyValue (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (k : Fin c.patches.size) : ℝ :=
  ∑ f : Fin c.mesh.outside, if c.patchIndex.get f = k then
    let record := (castMesh c.mesh.exact).boundary[f]
    boundaryEntropy stage.gamma record.2 (castCells stage.input)[record.1]
      (castCells (stage.outside.map (·.transfer)))[f]
  else 0

theorem patchEntropy_total (c : PhysicalCase) (stage : ReferenceForward c.mesh) :
    (∑ k : Fin c.patches.size, patchEntropyValue c stage k) = stage.boundaryEntropyTotal := by
  let mesh := castMesh c.mesh.exact
  let u := castCells stage.input
  let outside := castCells (stage.outside.map (·.transfer))
  let b (f : Fin c.mesh.outside) :=
    boundaryEntropy stage.gamma mesh.boundary[f].2 u[mesh.boundary[f].1] outside[f]
  change (∑ k : Fin c.patches.size, ∑ f : Fin c.mesh.outside, if c.patchIndex.get f = k then b f else 0) = ∑ f, b f
  simpa [Finset.sum_filter] using patchPartition_sound c.patchIndex.get b

structure StageEntropies (c : PhysicalCase) (stage : ReferenceForward c.mesh) where
  before : EntropyEnclosure (totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.input))
  after : EntropyEnclosure (totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.output))
  boundary : Array (Σ k : Fin c.patches.size, EntropyEnclosure (patchEntropyValue c stage k))
  remainder : EntropyEnclosure
    (timeRemainder (castMesh c.mesh.exact) stage.gamma (castCells stage.input) (castCells stage.output))
  interior : EntropyEnclosure (interiorDissipation (castMesh c.mesh.exact) stage.gamma (castCells stage.input)
    (castCells (stage.inside.map (·.transfer))))
  precision : Nat

private theorem etaIntegral_fits (p terms : Nat) (mesh : PhysicalMesh) (g : ℚ) (u : Cells ℚ mesh.cells) :
    (integrate mesh.exact.volume ((u.map (entropyEval p terms g)).map EntropyEval.eta)).Fits
      (totalEntropy (castMesh mesh.exact) g (castCells u)) := by
  have fit (i : Fin mesh.cells) :
      (((u.map (entropyEval p terms g)).map EntropyEval.eta).get i).Fits
        (Multidimensional.physicalEulerEntropy (g : ℝ) (EulerFace.castState u[i.val].get)) := by
    change ((u.map (entropyEval p terms g)).map EntropyEval.eta)[i.val].Fits _
    simp only [_root_.Vector.getElem_map]
    exact (entropyEval_sound p terms g (u.get i)).1
  simpa [totalEntropy, castMesh, castCells] using
    integrate_fits mesh.exact.volume _ _ fit

private def etaEnclosure (p terms : Nat) (c : PhysicalCase) (g : ℚ) (u : Cells ℚ c.mesh.cells)
    (evals : Values (EntropyEval p) c.mesh.cells) (same : evals = u.map (entropyEval p terms g)) :
    Except Failure (EntropyEnclosure (totalEntropy (castMesh c.mesh.exact) g (castCells u))) := do
  let eval := integrate c.mesh.exact.volume (evals.map EntropyEval.eta)
  have fitted : eval.Fits (totalEntropy (castMesh c.mesh.exact) g (castCells u)) := by
    simpa [eval,same] using etaIntegral_fits p terms c.mesh g u
  match found : eval.result with
  | .error problem => throw problem
  | .ok bound => return ⟨bound, by simpa only [Eval.Fits, found, Encloses] using fitted⟩

private theorem potential_cast (g : ℚ) (area : Area ℚ) (u : CartesianEuler.State ℚ)
    (valid : admissibleQ g u.get = true) :
    (potential g area u : ℝ) = entropyPotential g (EulerFace.castArea area) (EulerFace.castState u.get) := by
  have admissible := admissibleQ_real valid
  rw [entropyPotential_eq _ _ _ admissible.1.ne' admissible.2.ne']
  simp [potential, Mesh2D.Euler.normalMomentum, EulerFace.castArea, EulerFace.castState]

private theorem boundaryPoint_fits (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (f : Fin c.mesh.outside) :
    let geometry := c.mesh.exact.boundary[f]
    let owner := geometry.1
    let area := geometry.2
    let face := stage.outside[f]
    let before := entropyEval p terms stage.gamma stage.input[owner]
    let estimate := if face.resolved.name == "slip-wall-pressure" then C p 0
      else pairing before.gradient face.transfer - C p (potential stage.gamma area stage.input[owner])
    estimate.Fits (boundaryEntropy stage.gamma (EulerFace.castArea area)
      (EulerFace.castState stage.input[owner].get) (EulerFace.castState face.transfer.get)) := by
  dsimp only
  let record := c.mesh.exact.boundary[f]
  let face := stage.outside[f]
  let input := stage.input[record.1]
  let area := record.2
  have valid : admissibleQ stage.gamma input.get = true := stage.inputSound record.1
  have fit := (entropyEval_sound p terms stage.gamma input).2
  have castPot := potential_cast stage.gamma area input valid
  change (if face.resolved.name == "slip-wall-pressure" then C p 0
    else pairing (entropyEval p terms stage.gamma input).gradient face.transfer -
      C p (potential stage.gamma area input)).Fits
    (boundaryEntropy stage.gamma (EulerFace.castArea area) (EulerFace.castState input.get)
      (EulerFace.castState face.transfer.get))
  by_cases direct : face.resolved.name = "slip-wall-pressure"
  · have wall := stage.wallSound f
    change face.resolved.name = "slip-wall-pressure" →
      face.transfer = CartesianEuler.pack (pressureWall (Mesh2D.Euler.pressure stage.gamma input.get) area) at wall
    have hc : EulerFace.castState face.transfer.get =
      pressureWall (Mesh2D.Euler.pressure (stage.gamma : ℝ) (EulerFace.castState input.get))
        (EulerFace.castArea area) := by
      rw [wall direct, CartesianEuler.unpack_pack]
      have hp : ((Mesh2D.Euler.pressure stage.gamma input.get : ℚ) : ℝ) =
          Mesh2D.Euler.pressure (stage.gamma : ℝ) (EulerFace.castState input.get) := by
        simp [Mesh2D.Euler.pressure, EulerFace.castState]
      funext k
      fin_cases k
      · change ((0 : ℚ) : ℝ) = 0
        norm_num
      · change (((Mesh2D.Euler.pressure stage.gamma input.get * area.1) : ℚ) : ℝ) =
          Mesh2D.Euler.pressure (stage.gamma : ℝ) (EulerFace.castState input.get) * (area.1 : ℝ)
        rw [Rat.cast_mul, hp]
      · change (((Mesh2D.Euler.pressure stage.gamma input.get * area.2) : ℚ) : ℝ) =
          Mesh2D.Euler.pressure (stage.gamma : ℝ) (EulerFace.castState input.get) * (area.2 : ℝ)
        rw [Rat.cast_mul, hp]
      · change ((0 : ℚ) : ℝ) = 0
        norm_num

    have adm := admissibleQ_real valid
    simp only [direct, beq_self_eq_true, ↓reduceIte, boundaryEntropy]
    rw [hc, wall_entropyPotential _ _ _ _ adm.1.ne' adm.2.ne', div_self adm.2.ne', sub_self, mul_zero]
    simpa only [C, Rat.cast_zero] using Eval.fitsConstant p 0
  · have enclosed := Eval.fitsSub (pairing_fits face.transfer fit)
      (Eval.fitsConstant p (potential stage.gamma area input))
    rw [castPot] at enclosed
    simpa [C, direct, boundaryEntropy] using enclosed

private theorem interiorPoint_fits (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (f : Fin c.mesh.inside) :
    let record := c.mesh.exact.interior[f]
    let l := stage.input[record.owner]
    let r := stage.input[record.neighbor]
    let w := fun q => (entropyEval p terms stage.gamma q).gradient
    let transfer := stage.inside[f].transfer
    (C p (potential stage.gamma record.area r - potential stage.gamma record.area l)).Fits
      (entropyPotential stage.gamma (EulerFace.castArea record.area) (EulerFace.castState r.get) -
       entropyPotential stage.gamma (EulerFace.castArea record.area) (EulerFace.castState l.get)) ∧
    (pairing (Vector.zipWith (· - ·) (w r) (w l)) transfer).Fits
      (statePairing (entropyVariables stage.gamma (EulerFace.castState r.get) -
        entropyVariables stage.gamma (EulerFace.castState l.get)) (EulerFace.castState transfer.get)) := by
  dsimp only
  let record := c.mesh.exact.interior[f]
  let l := stage.input[record.owner]
  let r := stage.input[record.neighbor]
  have lr := potential_cast stage.gamma record.area l (stage.inputSound record.owner)
  have rr := potential_cast stage.gamma record.area r (stage.inputSound record.neighbor)
  constructor
  · have fit := Eval.fitsConstant p (potential stage.gamma record.area r - potential stage.gamma record.area l)
    rw [Rat.cast_sub, rr, lr] at fit
    exact fit
  · apply pairing_fits
    intro k
    change ((_root_.Vector.zipWith (· - ·) (entropyEval p terms stage.gamma r).gradient
      (entropyEval p terms stage.gamma l).gradient)[k.val]).Fits _
    rw [_root_.Vector.getElem_zipWith]
    exact Eval.fitsSub ((entropyEval_sound p terms stage.gamma r).2 k)
      ((entropyEval_sound p terms stage.gamma l).2 k)

private theorem sumEvalDifference_fits_aux {I : Type} {p : Nat} (xs : List I) (f g : I → Eval p)
    (a b : I → ℝ) (hf : ∀ i, (f i).Fits (a i)) (hg : ∀ i, (g i).Fits (b i))
    {z : Eval p} {v : ℝ} (initial : z.Fits v) :
    (xs.foldl (fun x i => x+f i-g i) z).Fits (v+(xs.map fun i => a i-b i).sum) := by
  induction xs generalizing z v with
  | nil => simpa using initial
  | cons i xs ih =>
    simpa [sub_eq_add_neg, add_assoc] using ih (Eval.fitsSub (Eval.fitsAdd initial (hf i)) (hg i))

private theorem patchSum_fits_aux {I : Type} {p : Nat} (xs : List I) (picked : I → Bool)
    (f : I → Eval p) (a : I → ℝ) (fit : ∀ i, (f i).Fits (a i))
    {z : Eval p} {v : ℝ} (initial : z.Fits v) :
    (xs.foldl (fun x i => if picked i then x+f i else x) z).Fits
      (v+(xs.map fun i => if picked i then a i else 0).sum) := by
  induction xs generalizing z v with
  | nil => simpa using initial
  | cons i xs ih =>
    cases h : picked i
    · simpa [h] using ih initial
    · simpa [h, add_assoc] using ih (Eval.fitsAdd initial (fit i))

private theorem zeroEval_fits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change (C p 0).Fits (0 : ℝ)
  simpa only [C, Rat.cast_zero] using Eval.fitsConstant p 0

/-- The entropy observation on decoded means and the applied component
transfers. The mean flux and the nodal two-state entropy flux remain distinct. -/
structure MeanStageEntropy (p ni nb : Nat) where
  before : Eval p
  after : Eval p
  boundary : Values (Eval p) nb
  interior : Values (Eval p) ni
  dissipation : Eval p
  remainder : Eval p
  residual : Eval p

def evaluateMeanStageEntropy (p terms : Nat) (c : PhysicalConfig) (dt : Rat)
    (u v : Cells ℚ c.mesh.cells)
    (inside : Cells ℚ c.mesh.inside) (outside : Cells ℚ c.mesh.outside) :
    MeanStageEntropy p c.mesh.inside c.mesh.outside :=
  let g := c.gammaExact
  let mesh := c.mesh.exact
  let old := u.map (entropyEval p terms g)
  let new := v.map (entropyEval p terms g)
  let before := integrate mesh.volume (old.map (·.eta))
  let after := integrate mesh.volume (new.map (·.eta))
  let boundary := Vector.ofFn fun f : Fin c.mesh.outside =>
    let (owner, area) := mesh.boundary[f]
    pairing old[owner].gradient outside[f] - C p (potential g area u[owner])
  let interior := Vector.ofFn fun f : Fin c.mesh.inside =>
    let record := mesh.interior[f]
    let w := Vector.zipWith (fun a b => C p (1/2) * (a+b)) old[record.owner].gradient old[record.neighbor].gradient
    let ψ := (potential g record.area u[record.owner] + potential g record.area u[record.neighbor])/2
    pairing w inside[f] - C p ψ
  let dissipation := (List.finRange c.mesh.inside).foldl (fun acc f =>
    let record := mesh.interior[f]
    let w := Vector.zipWith (· - ·) old[record.neighbor].gradient old[record.owner].gradient
    let ψ := potential g record.area u[record.neighbor] - potential g record.area u[record.owner]
    acc + C p ψ - pairing w inside[f]) 0
  let remainder := integrate mesh.volume (Vector.ofFn fun i : Fin c.mesh.cells =>
    remainderEval old[i] new[i] u[i] v[i])
  let outward := (List.finRange c.mesh.outside).foldl (fun acc i => acc + boundary[i]) 0
  ⟨before, after, boundary, interior, dissipation, remainder, after - before + C p dt * outward⟩

/-- Enclose one direct boundary charge for the actual decoded transfer and owner mean. -/
theorem evaluateMeanStageEntropy_boundary_sound (p terms : Nat) (c : PhysicalConfig)
    (dt : Rat) (u v : Cells ℚ c.mesh.cells) (inside : Cells ℚ c.mesh.inside)
    (outside : Cells ℚ c.mesh.outside) (f : Fin c.mesh.outside)
    (valid : admissibleQ c.gammaExact u[c.mesh.exact.boundary[f].1].get = true) :
    let (owner, area) := c.mesh.exact.boundary[f]
    ((evaluateMeanStageEntropy p terms c dt u v inside outside).boundary[f]).Fits
      (boundaryEntropy c.gammaExact (EulerFace.castArea area) (EulerFace.castState u[owner].get)
        (EulerFace.castState outside[f].get)) := by
  let cell := c.mesh.exact.boundary[f].1
  let area := c.mesh.exact.boundary[f].2
  have pairingFit := pairing_fits outside[f] (entropyEval_sound p terms c.gammaExact u[cell]).2
  have pot := Eval.fitsConstant p (potential c.gammaExact area u[cell])
  rw [potential_cast _ _ _ valid] at pot
  simpa [evaluateMeanStageEntropy, cell, area, boundaryEntropy, C] using Eval.fitsSub pairingFit pot

/-- The measured stage entropy residual encloses the same expression on the
decoded binary64 stage words. It has no assumed entropy sign. -/
theorem evaluateMeanStageEntropy_residual_sound (p terms : Nat) (c : PhysicalConfig) (dt : Rat)
    (u v : Cells ℚ c.mesh.cells) (inside : Cells ℚ c.mesh.inside) (outside : Cells ℚ c.mesh.outside)
    (valid : ∀ i : Fin c.mesh.cells, admissibleQ c.gammaExact u[i].get = true) :
    (evaluateMeanStageEntropy p terms c dt u v inside outside).residual.Fits
      (totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells v) -
        totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells u) +
        (dt : ℝ) * entropyBoundarySum (castMesh c.mesh.exact) c.gammaExact (castCells u)
          (castCells outside)) := by
  let totals := etaIntegral_fits p terms c.mesh c.gammaExact
  let boundary (f : Fin c.mesh.outside) :=
    let cell := c.mesh.exact.boundary[f].1
    let area := c.mesh.exact.boundary[f].2
    pairing (entropyEval p terms c.gammaExact u[cell]).gradient outside[f] -
      C p (potential c.gammaExact area u[cell])
  have fits (f : Fin c.mesh.outside) :
      (boundary f).Fits (boundaryEntropy c.gammaExact (castMesh c.mesh.exact).boundary[f].2
        (castCells u)[(castMesh c.mesh.exact).boundary[f].1] (castCells outside)[f]) := by
    simpa [evaluateMeanStageEntropy, boundary, castMesh, castCells] using
      evaluateMeanStageEntropy_boundary_sound p terms c dt u v inside outside f (valid _)
  have outward := sumEval_fits boundary _ fits
  simpa only [evaluateMeanStageEntropy, boundary, entropyBoundarySum, C,
    Fin.getElem_fin, _root_.Vector.getElem_ofFn, _root_.Vector.getElem_map] using
    Eval.fitsAdd (Eval.fitsSub (totals v) (totals u))
      (Eval.fitsMul (Eval.fitsConstant p dt) outward)

set_option maxHeartbeats 650000 in
private def patchEnclosures (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (before : Values (EntropyEval p) c.mesh.cells)
    (before_eq : before = stage.input.map (entropyEval p terms stage.gamma)) :
    Except Failure (Array (Σ k : Fin c.patches.size, EntropyEnclosure (patchEntropyValue c stage k))) := do
  let g := stage.gamma
  let boundary (f : Fin c.mesh.outside) : Eval p :=
    let geometry := c.mesh.exact.boundary[f]
    let owner := geometry.1
    let area := geometry.2
    let face := stage.outside[f]
    if face.resolved.name == "slip-wall-pressure" then C p 0
    else pairing before[owner].gradient face.transfer - C p (potential g area stage.input[owner])
  Array.ofFnM fun k : Fin c.patches.size => do
    let picked (f : Fin c.mesh.outside) := c.patchIndex.get f == k
    let evaluate := (List.finRange c.mesh.outside).foldl
      (fun acc f => if picked f then acc + boundary f else acc) (0 : Eval p)
    have fitted : evaluate.Fits (patchEntropyValue c stage k) := by
      let realBoundary (f : Fin c.mesh.outside) :=
        let record := c.mesh.exact.boundary[f]
        boundaryEntropy g (EulerFace.castArea record.2) (EulerFace.castState stage.input[record.1].get)
          (EulerFace.castState stage.outside[f].transfer.get)
      have bound (f : Fin c.mesh.outside) : (boundary f).Fits (realBoundary f) := by
        simpa [boundary, realBoundary, before_eq, g] using boundaryPoint_fits p terms c stage f
      have aggregate := patchSum_fits_aux (List.finRange c.mesh.outside) picked
        boundary realBoundary bound (zeroEval_fits p)
      simpa [evaluate, picked, patchEntropyValue, realBoundary, castCells, castMesh,
        ← List.ofFn_eq_map, List.sum_ofFn] using aggregate
    match found : evaluate.result with
    | .error problem => throw problem
    | .ok box => return ⟨k, ⟨box, by simpa only [Eval.Fits, found, Encloses] using fitted⟩⟩

set_option maxHeartbeats 650000 in
private def remainderEnclosure (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (before after : Values (EntropyEval p) c.mesh.cells)
    (before_eq : before = stage.input.map (entropyEval p terms stage.gamma))
    (after_eq : after = stage.output.map (entropyEval p terms stage.gamma)) :
    Except Failure (EntropyEnclosure
      (timeRemainder (castMesh c.mesh.exact) stage.gamma (castCells stage.input) (castCells stage.output))) := do
  let g := stage.gamma
  let remainder := Vector.ofFn fun i : Fin c.mesh.cells =>
    remainderEval before[i] after[i] stage.input[i] stage.output[i]
  let evaluate := integrate c.mesh.exact.volume remainder
  have fitted : evaluate.Fits
      (timeRemainder (castMesh c.mesh.exact) stage.gamma (castCells stage.input) (castCells stage.output)) := by
    let value (i : Fin c.mesh.cells) :=
      let l := EulerFace.castState stage.input[i].get
      let r := EulerFace.castState stage.output[i].get
      Multidimensional.physicalEulerEntropy g r - Multidimensional.physicalEulerEntropy g l -
        statePairing (entropyVariables g l) (r-l)
    have fit (i : Fin c.mesh.cells) : (remainder.get i).Fits (value i) := by
      change remainder[i.val].Fits _
      simpa [remainder, before_eq, after_eq, value] using
        remainderEval_fits p terms g stage.input[i.val] stage.output[i.val]
    simpa [evaluate, value, timeRemainder, castMesh, castCells] using integrate_fits c.mesh.exact.volume remainder value fit
  match found : evaluate.result with
  | .error problem => throw problem
  | .ok box => return ⟨box, by simpa only [Eval.Fits, found, Encloses] using fitted⟩

set_option maxHeartbeats 650000 in
private def dissipationEnclosure (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (before : Values (EntropyEval p) c.mesh.cells)
    (before_eq : before = stage.input.map (entropyEval p terms stage.gamma)) :
    Except Failure (EntropyEnclosure (interiorDissipation (castMesh c.mesh.exact) stage.gamma
      (castCells stage.input) (castCells (stage.inside.map (·.transfer))))) := do
  let g := stage.gamma
  let potentialDiff (f : Fin c.mesh.inside) :=
    let record := c.mesh.exact.interior[f]
    C p (potential g record.area stage.input[record.neighbor] -
      potential g record.area stage.input[record.owner])
  let pairingDiff (f : Fin c.mesh.inside) :=
    let record := c.mesh.exact.interior[f]
    let wl := before[record.owner].gradient
    let wr := before[record.neighbor].gradient
    pairing (Vector.zipWith (· - ·) wr wl) stage.inside[f].transfer
  let dissipation := (List.finRange c.mesh.inside).foldl
    (fun acc f => acc + potentialDiff f - pairingDiff f) (0 : Eval p)
  have fitted : dissipation.Fits (interiorDissipation (castMesh c.mesh.exact) stage.gamma
      (castCells stage.input) (castCells (stage.inside.map (·.transfer)))) := by
    let realPot (f : Fin c.mesh.inside) :=
      let record := c.mesh.exact.interior[f]
      entropyPotential g (EulerFace.castArea record.area) (EulerFace.castState stage.input[record.neighbor].get) -
        entropyPotential g (EulerFace.castArea record.area) (EulerFace.castState stage.input[record.owner].get)
    let realPair (f : Fin c.mesh.inside) :=
      let record := c.mesh.exact.interior[f]
      let wl := entropyVariables g (EulerFace.castState stage.input[record.owner].get)
      let wr := entropyVariables g (EulerFace.castState stage.input[record.neighbor].get)
      statePairing (wr-wl) (EulerFace.castState stage.inside[f].transfer.get)
    have hPot (i : Fin c.mesh.inside) : (potentialDiff i).Fits (realPot i) :=
      (interiorPoint_fits p terms c stage i).1
    have hPair (i : Fin c.mesh.inside) : (pairingDiff i).Fits (realPair i) := by
      simpa [pairingDiff, before_eq, realPair] using (interiorPoint_fits p terms c stage i).2
    have aggregate := sumEvalDifference_fits_aux (List.finRange c.mesh.inside)
      potentialDiff pairingDiff realPot realPair hPot hPair (zeroEval_fits p)
    simpa [dissipation, interiorDissipation, realPot, realPair, castCells, castMesh,
      ← List.ofFn_eq_map, List.sum_ofFn] using aggregate
  match found : dissipation.result with
  | .error problem => throw problem
  | .ok box => return ⟨box, by simpa only [Eval.Fits, found, Encloses] using fitted⟩

private def referenceEntropyAt (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh) :
    Except Failure (StageEntropies c stage) := do
  let g := stage.gamma
  let before := stage.input.map (entropyEval p terms g)
  let after := stage.output.map (entropyEval p terms g)
  let patchEta ← patchEnclosures p terms c stage before rfl
  let first ← etaEnclosure p terms c g stage.input before rfl
  let last ← etaEnclosure p terms c g stage.output after rfl
  let rest ← remainderEnclosure p terms c stage before after rfl rfl
  let inside ← dissipationEnclosure p terms c stage before rfl
  return StageEntropies.mk first last patchEta rest inside p

def referenceEntropies (c : PhysicalCase) (stage : ReferenceForward c.mesh) :
    Except StageFailure (StageEntropies c stage) :=
  let result : Except Failure (StageEntropies c stage) := match referenceEntropyAt 160 64 c stage with
    | .ok bound => .ok bound
    | .error _ => referenceEntropyAt 320 128 c stage
  result.mapError fun reason => ⟨{ reason := s!"interval-inconclusive-{reprStr reason}" }, stage.label, none, false⟩
def exactEntropy (p terms : Nat) (c : PhysicalCase) (u : Cells ℚ c.mesh.cells) :
    Result :=
  (integrate c.mesh.exact.volume (u.map fun q => (entropyEval p terms c.gammaExact q).eta)).result

theorem exactEntropy_sound (p terms : Nat) (c : PhysicalCase) (u : Cells ℚ c.mesh.cells) :
    Encloses (exactEntropy p terms c u)
      (∑ i : Fin c.mesh.cells, (c.mesh.exact.volume[i.val] : ℝ) *
        Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState (u.get i).get)) := by
  apply integrate_fits
  intro i
  change (u.map fun q => (entropyEval p terms c.gammaExact q).eta)[i.val].Fits _
  rw [_root_.Vector.getElem_map]
  exact (entropyEval_sound p terms c.gammaExact (u.get i)).1

structure EntropyBudgetUpper (dt : ℚ) (balance : ℝ) where
  remainder : ℚ
  dissipation : ℚ
  sound : balance ≤ ((remainder - dt*dissipation : ℚ) : ℝ)

private theorem checkedDissipationLower (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (bounds : StageEntropies c stage)
    (view : Indexed2D.Topology ℝ c.mesh.cells c.mesh.inside c.mesh.outside) :
    ((max 0 bounds.interior.box.lo : ℚ) : ℝ) ≤ stage.dissipationTotal := by
  rw [Rat.cast_max, Rat.cast_zero, max_le_iff]
  exact ⟨(referenceForward_entropy c.mesh view stage).2.1, bounds.interior.contains.1⟩

def referenceFE_budgetUpper (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (bounds : StageEntropies c stage) :
    EntropyBudgetUpper stage.dt
      (totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.output) -
        totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.input) +
        (stage.dt : ℝ)*stage.boundaryEntropyTotal) := by
  refine ⟨bounds.remainder.box.hi, max 0 bounds.interior.box.lo, ?_⟩
  let view := c.mesh.realTopology
  have dt : (0 : ℝ) ≤ (stage.dt : ℝ) := by exact_mod_cast stage.dtSound.le
  have balance :
      totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.output) -
        totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.input) +
        (stage.dt : ℝ)*stage.boundaryEntropyTotal =
      stage.timeRemainderTotal - (stage.dt : ℝ)*stage.dissipationTotal :=
    (referenceForward_entropy c.mesh view stage).2.2
  rw [balance, Rat.cast_sub, Rat.cast_mul]
  exact sub_le_sub bounds.remainder.contains.2
    (mul_le_mul_of_nonneg_left (checkedDissipationLower c stage bounds view) dt)

def referenceSSP_budgetUpper (c : PhysicalCase)
    {first second third : ReferenceForward c.mesh} {final : Cells ℚ c.mesh.cells}
    (chain : SSPStageChain c.mesh c.gammaExact c.dtExact first second third final)
    (b₀ : StageEntropies c first) (b₁ : StageEntropies c second) (b₃ : StageEntropies c third) :
    EntropyBudgetUpper c.dtExact
      (totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells final) -
        totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells first.input) +
        (c.dtExact : ℝ)*((first.boundaryEntropyTotal+second.boundaryEntropyTotal)/6 +
          (2/3)*third.boundaryEntropyTotal)) := by
  refine ⟨(b₀.remainder.box.hi + b₁.remainder.box.hi)/6 + (2/3)*b₃.remainder.box.hi,
    (max 0 b₀.interior.box.lo + max 0 b₁.interior.box.lo)/6 + (2/3)*max 0 b₃.interior.box.lo, ?_⟩
  let view := c.mesh.realTopology
  have dt : (0 : ℝ) ≤ c.dtExact := by
    rw [← chain.timestep.1]
    exact_mod_cast first.dtSound.le
  have mode := referenceSSP_entropy view chain
  have r₀ : first.timeRemainderTotal ≤ (b₀.remainder.box.hi : ℝ) := b₀.remainder.contains.2
  have r₁ : second.timeRemainderTotal ≤ (b₁.remainder.box.hi : ℝ) := b₁.remainder.contains.2
  have r₃ : third.timeRemainderTotal ≤ (b₃.remainder.box.hi : ℝ) := b₃.remainder.contains.2
  have d₀ := checkedDissipationLower c first b₀ view
  have d₁ := checkedDissipationLower c second b₁ view
  have d₃ := checkedDissipationLower c third b₃ view
  have r :
      (first.timeRemainderTotal + second.timeRemainderTotal)/6 + (2/3)*third.timeRemainderTotal ≤
      (((b₀.remainder.box.hi + b₁.remainder.box.hi)/6 + (2/3)*b₃.remainder.box.hi : ℚ) : ℝ) := by
    push_cast
    linarith only [r₀,r₁,r₃]
  have d : ((((max 0 b₀.interior.box.lo + max 0 b₁.interior.box.lo)/6 +
       (2/3)*max 0 b₃.interior.box.lo) : ℚ) : ℝ) ≤
      (first.dissipationTotal+second.dissipationTotal)/6 + (2/3)*third.dissipationTotal := by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
    linarith only [d₀,d₁,d₃]
  exact mode.trans (by
    simp only [Rat.cast_sub, Rat.cast_mul]
    exact sub_le_sub r (mul_le_mul_of_nonneg_left d dt))


theorem referenceFE_budgetUpper_sound (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (bounds : StageEntropies c stage) :
    let budget := referenceFE_budgetUpper c stage bounds
    totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.output) -
      totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.input) +
      (stage.dt : ℝ)*(∑ k : Fin c.patches.size, patchEntropyValue c stage k) ≤
      ((budget.remainder - stage.dt*budget.dissipation : ℚ) : ℝ) := by
  dsimp only
  rw [patchEntropy_total]
  exact (referenceFE_budgetUpper c stage bounds).sound

theorem referenceSSP_budgetUpper_sound (c : PhysicalCase)
    {first second third : ReferenceForward c.mesh} {final : Cells ℚ c.mesh.cells}
    (chain : SSPStageChain c.mesh c.gammaExact c.dtExact first second third final)
    (b₀ : StageEntropies c first) (b₁ : StageEntropies c second) (b₃ : StageEntropies c third) :
    let budget := referenceSSP_budgetUpper c chain b₀ b₁ b₃
    totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells final) -
      totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells first.input) +
      (c.dtExact : ℝ)*(((∑ k : Fin c.patches.size, patchEntropyValue c first k) +
        (∑ k : Fin c.patches.size, patchEntropyValue c second k))/6 +
        (2/3)*(∑ k : Fin c.patches.size, patchEntropyValue c third k)) ≤
      ((budget.remainder - c.dtExact*budget.dissipation : ℚ) : ℝ) := by
  dsimp only
  rw [patchEntropy_total c first, patchEntropy_total c second, patchEntropy_total c third]
  exact (referenceSSP_budgetUpper c chain b₀ b₁ b₃).sound

def referenceStageJson (c : PhysicalCase) (stage : ReferenceForward c.mesh) (entropy : StageEntropies c stage) :
    Except StageFailure Json := do
  let before := amounts c.mesh.exact.volume stage.input
  let after := amounts c.mesh.exact.volume stage.output
  let patches := patchTransfers c (stage.outside.map (·.transfer))
  let boundaryTotal := patches.foldl (Vector.zipWith (· + ·)) (Vector.replicate 4 0)
  for k in List.finRange 4 do
    unless after[k]-before[k] == -(c.dtExact * boundaryTotal[k]) do
      throw ⟨{ reason := "exact-component-balance-mismatch" }, stage.label, none, false⟩
  return Json.mkObj [
    ("label", toJson stage.label), ("time", toJson (toString stage.time)),
    ("input_sha256", toJson (exactDigest stage.input)), ("output_sha256", toJson (exactDigest stage.output)),
    ("local_rate", toJson (stage.rates.toArray.map toString)),
    ("patch_transfers", .arr (patches.map exactValues)),
    ("amount_before", exactValues before), ("amount_after", exactValues after),
    ("entropy_before", boundsJson entropy.before.box), ("entropy_after", boundsJson entropy.after.box),
    ("patch_entropy", .arr (entropy.boundary.map (fun entry => boundsJson entry.2.box))),
    ("time_remainder", boundsJson entropy.remainder.box), ("interior_dissipation", boundsJson entropy.interior.box),
    ("precision_bits", toJson entropy.precision),
    ("interior_precision_bits", toJson (stage.inside.toArray.map (·.precision))),
    ("reference_boundary_transfers", .arr (stage.outside.toArray.map (exactValues ∘ ReferenceBoundary.transfer)))]

def nativeBoundaryJson (face : NativeBoundary) : Json :=
  Json.mkObj [
    ("branch", toJson face.resolved.name), ("coefficient_word", toJson (CaseFile.word face.coefficient)),
    ("effective_pressure_word", toJson (face.effectivePressure.map CaseFile.word)),
    ("transfer_words", toJson (nativeWords face.transfer)),
    ("samples", .arr (face.resolved.samples.map fun (field, word) =>
      Json.mkObj [("field", toJson field.name), ("word", toJson (CaseFile.word word))]))]

def nativeForwardJson (c : PhysicalCase) (stage : NativeForward c.mesh) : Json :=
  let patches := patchTransfers c (stage.outside.map (·.transfer))
  Json.mkObj ([
    ("label", toJson stage.label), ("time_word", toJson (CaseFile.word stage.time)),
    ("boundary", .arr (stage.outside.toArray.map nativeBoundaryJson)),
    ("local_rate_words", toJson (stage.rates.toArray.map CaseFile.word)),
    ("patch_transfer_words", toJson (patches.map nativeWords))] ++
    if c.empirical then [] else [
      ("input_words", statesJson stage.input), ("output_words", statesJson stage.output),
      ("interior", .arr (stage.inside.toArray.map fun face => Json.mkObj [
        ("coefficient_word", toJson (CaseFile.word face.rate)), ("transfer_words", toJson (nativeWords face.transfer))]))])

end CFDLean.Exec.FV.Contracts.EulerBoundary

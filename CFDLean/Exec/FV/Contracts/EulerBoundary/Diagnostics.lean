import CFDLean.Exec.FV.Contracts.EulerBoundary.StageExecution
import CFDLean.Exec.FV.Contracts.EulerFace.Driver

/-! Conservative and outward logarithmic ledgers evaluated on the saved stage data. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Lean
open Mesh2D (Values Area)
open E1.Interval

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

private def potential (g : ℚ) (area : Area ℚ) (u : CartesianEuler.State ℚ) : ℚ :=
  (g-1) * Mesh2D.Euler.normalMomentum u.get area

private def integrate {p : Nat} {n : Nat} (mesh : Values ℚ n) (values : Values (Eval p) n) : Eval p :=
  (List.finRange n).foldl (fun acc i => acc + C p mesh[i] * values[i]) 0

def patchTransfers {α : Type} [Zero α] [Add α] (c : PhysicalCase)
    (faces : Values (CartesianEuler.State α) c.mesh.outside) : Array (CartesianEuler.State α) :=
  c.patches.mapIdx fun p _ =>
    (List.finRange c.mesh.outside).foldl (fun acc f =>
      if c.patchIndex[f].val == p then Vector.zipWith (· + ·) acc faces[f] else acc)
      (Vector.replicate 4 0)

def amounts {n : Nat} (volume : Values ℚ n) (u : Cells ℚ n) : CartesianEuler.State ℚ :=
  Vector.ofFn fun k => (List.finRange n).foldl (fun acc i => acc + volume[i]*u[i][k]) 0

def decodedCells {n : Nat} (u : Cells Float n) : Except FaceFailure (Cells ℚ n) :=
  u.mapM fun x => CartesianEuler.pack <$> exactState x

structure StageEntropies where
  before : E1.Interval.Dyadic
  after : E1.Interval.Dyadic
  boundary : Array E1.Interval.Dyadic
  remainder : E1.Interval.Dyadic
  interior : E1.Interval.Dyadic
  precision : Nat

private def referenceEntropyAt (p terms : Nat) (c : PhysicalCase) (stage : ReferenceForward c.mesh) :
    Except Failure StageEntropies := do
  let volume := c.mesh.exact.volume
  let g := c.gammaExact
  let before := stage.input.map (entropyEval p terms g)
  let after := stage.output.map (entropyEval p terms g)
  let remainder := Vector.ofFn fun i : Fin c.mesh.cells =>
    let delta := Vector.zipWith (· - ·) stage.output[i] stage.input[i]
    after[i].eta - before[i].eta - pairing before[i].gradient delta
  let b := Vector.ofFn fun f : Fin c.mesh.outside =>
    let (owner, area) := c.mesh.exact.boundary[f]
    let face := stage.outside[f]
    if face.resolved.name == "slip-wall-pressure" then C p 0
    else pairing before[owner].gradient face.transfer - C p (potential g area stage.input[owner])
  let dissipation := (List.finRange c.mesh.inside).foldl (fun acc f =>
    let record := c.mesh.exact.interior[f]
    let wl := before[record.owner].gradient
    let wr := before[record.neighbor].gradient
    let delta := Vector.zipWith (· - ·) wr wl
    acc + C p (potential g record.area stage.input[record.neighbor] -
      potential g record.area stage.input[record.owner]) - pairing delta stage.inside[f].transfer) 0
  let patchEta ← c.patches.mapIdxM fun k _ =>
    ((List.finRange c.mesh.outside).foldl (fun acc f =>
      if (c.patchIndex.get f).val == k then acc+b[f] else acc) (0 : Eval p)).result
  return ⟨← (integrate volume (before.map (·.eta))).result,
    ← (integrate volume (after.map (·.eta))).result, patchEta, ← (integrate volume remainder).result,
    ← dissipation.result, p⟩

def referenceEntropies (c : PhysicalCase) (stage : ReferenceForward c.mesh) :
    Except StageFailure StageEntropies :=
  let result : Except Failure StageEntropies := match referenceEntropyAt 160 64 c stage with
    | .ok bound => .ok bound
    | .error _ => referenceEntropyAt 320 128 c stage
  result.mapError fun reason => ⟨{ reason := s!"interval-inconclusive-{reprStr reason}" }, stage.label, none, false⟩

def exactEntropy (p terms : Nat) (c : PhysicalCase) (u : Cells ℚ c.mesh.cells) :
    Result :=
  (integrate c.mesh.exact.volume (u.map fun q => (entropyEval p terms c.gammaExact q).eta)).result

def referenceStageJson (c : PhysicalCase) (stage : ReferenceForward c.mesh) (entropy : StageEntropies) :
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
    ("entropy_before", boundsJson entropy.before), ("entropy_after", boundsJson entropy.after),
    ("patch_entropy", .arr (entropy.boundary.map boundsJson)),
    ("time_remainder", boundsJson entropy.remainder), ("interior_dissipation", boundsJson entropy.interior),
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

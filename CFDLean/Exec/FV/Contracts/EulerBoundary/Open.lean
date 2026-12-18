import CFDLean.Exec.FV.Contracts.EulerBoundary.Wall

/-! SV25 open-boundary branches and their demand-driven primitive samples. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Mesh2D (Area)
open Mesh2D.Euler (State state normalMomentum pressure physical)

structure BoundaryPrimitive (α : Type) where
  density : α
  pressure : α
  velocity : Area α

inductive OpenData (α : Type) where
  | subsonicInflow (w : BoundaryPrimitive α)
  | supersonicInflow (w : BoundaryPrimitive α)
  | subsonicOutflow (externalPressure : α)
  | supersonicOutflow

def OpenData.name {α : Type} : OpenData α → String
  | .subsonicInflow _ => "subsonic-inflow"
  | .supersonicInflow _ => "supersonic-inflow"
  | .subsonicOutflow _ => "subsonic-outflow"
  | .supersonicOutflow => "supersonic-outflow"

def dotArea {α : Type} [Mul α] [Add α] (v a : Area α) : α :=
  v.1*a.1 + v.2*a.2

section Transfer
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]

def BoundaryPrimitive.conserved (w : BoundaryPrimitive α) (gamma : α) : State α :=
  let mx := w.density * w.velocity.1
  let my := w.density * w.velocity.2
  state w.density mx my (w.pressure / (gamma - 1) + (mx*w.velocity.1 + my*w.velocity.2) / 2)

def incomingVelocity (area : Area α) (normal : α) (exterior : Area α) : Area α :=
  let correction := (normal - dotArea exterior area) / areaSquare area
  (exterior.1 + correction * area.1, exterior.2 + correction * area.2)

def subsonicOutflow (gamma : α) (area : Area α) (u : State α) (externalPressure : α) :
    State α :=
  let m := normalMomentum u area
  let q := m / u 0
  state m (u 1 * q + externalPressure * area.1) (u 2 * q + externalPressure * area.2)
    ((u 3 + pressure gamma u) * q)

def openTransfer (gamma : α) (area : Area α) (u : State α) : OpenData α → State α
  | .subsonicInflow w =>
    let v := incomingVelocity area (normalMomentum u area / u 0) w.velocity
    physical gamma area ({ w with velocity := v }.conserved gamma)
  | .supersonicInflow w => physical gamma area (w.conserved gamma)
  | .subsonicOutflow p => subsonicOutflow gamma area u p
  | .supersonicOutflow => physical gamma area u

end Transfer

inductive MachRegime where
  | subsonic | sonic | supersonic
  deriving DecidableEq, Repr

def classifyMagnitude {α : Type} [Mul α] [LT α] [DecidableLT α]
    (normal soundSquared : α) : MachRegime :=
  if normal * normal < soundSquared then .subsonic
  else if soundSquared < normal * normal then .supersonic
  else .sonic

theorem classification_sound {α : Type} [LinearOrder α] [Mul α] {q c : α} :
    (classifyMagnitude q c = .subsonic ↔ q*q < c) ∧
    (classifyMagnitude q c = .sonic ↔ q*q = c) ∧
    (classifyMagnitude q c = .supersonic ↔ c < q*q) := by
  rcases lt_trichotomy (q*q) c with h | h | h
  · simp [classifyMagnitude, h, h.ne, not_lt_of_gt h]
  · simp [classifyMagnitude, h]
  · simp [classifyMagnitude, h, h.ne.symm, not_lt_of_gt h]

theorem classification_area_sound (q d soundSquared : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ soundSquared) :
    let a := Real.sqrt d * Real.sqrt soundSquared
    (classifyMagnitude q (d * soundSquared) = .subsonic ↔ |q| < a) ∧
    (classifyMagnitude q (d * soundSquared) = .sonic ↔ |q| = a) ∧
    (classifyMagnitude q (d * soundSquared) = .supersonic ↔ a < |q|) := by
  let a := Real.sqrt d * Real.sqrt soundSquared
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : a^2 = d * soundSquared := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hc]
  rw [← hs]
  have classified := classification_sound (q := q) (c := a^2)
  rw [← pow_two q] at classified
  simpa only [sq_lt_sq, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg ha] using classified

theorem classification_area_cast (q c : ℚ) :
    classifyMagnitude (q : ℝ) (c : ℝ) = classifyMagnitude q c := by
  simp only [classifyMagnitude, ← Rat.cast_mul, Rat.cast_lt]

theorem subInflow_velocityProjections (area exterior : Area ℝ) (normal : ℝ)
    (hA : areaSquare area ≠ 0) :
    let mixed := incomingVelocity area normal exterior
    dotArea mixed area = normal ∧
      mixed.2 * area.1 - mixed.1 * area.2 = exterior.2 * area.1 - exterior.1 * area.2 := by
  let d := areaSquare area
  let c := (normal - dotArea exterior area) / d
  constructor
  · change dotArea (exterior.1 + c*area.1, exterior.2 + c*area.2) area = normal
    calc
      _ = dotArea exterior area + c*d := by dsimp [dotArea, d, areaSquare]; ring
      _ = normal := by rw [show c*d = normal - dotArea exterior area from div_mul_cancel₀ _ hA]; ring
  · change (exterior.2+c*area.2)*area.1 - (exterior.1+c*area.1)*area.2 = _
    ring

theorem subOutflow_pressureOnly (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (externalPressure : ℝ) :
    subsonicOutflow gamma area u externalPressure =
      physical gamma area u + pressureWall (externalPressure - pressure gamma u) area := by
  funext k
  fin_cases k
  · change normalMomentum u area = normalMomentum u area + 0
    rw [add_zero]
  · change u 1 * (normalMomentum u area/u 0) + externalPressure * area.1 =
      u 1 * (normalMomentum u area/u 0) + pressure gamma u * area.1 +
        (externalPressure - pressure gamma u)*area.1
    ring
  · change u 2 * (normalMomentum u area/u 0) + externalPressure * area.2 =
      u 2 * (normalMomentum u area/u 0) + pressure gamma u * area.2 +
        (externalPressure - pressure gamma u)*area.2
    ring
  · change (u 3 + pressure gamma u) * (normalMomentum u area/u 0) =
      (u 3 + pressure gamma u) * (normalMomentum u area/u 0) + 0
    rw [add_zero]

theorem conserved_ofOwner (gamma : ℝ) (u : State ℝ) (hγ : gamma ≠ 1) (hρ : u 0 ≠ 0) :
    BoundaryPrimitive.conserved ⟨u 0, pressure gamma u, (u 1/u 0, u 2/u 0)⟩ gamma = u := by
  have momentum (x : ℝ) : u 0*(x / u 0) = x := by rw [mul_comm, div_mul_cancel₀ _ hρ]
  funext i
  fin_cases i
  · rfl
  · exact momentum (u 1)
  · exact momentum (u 2)
  · change pressure gamma u / (gamma - 1) +
      (u 0*(u 1/u 0)*(u 1/u 0) + u 0*(u 2/u 0)*(u 2/u 0))/2 = u 3
    rw [momentum, momentum]
    unfold pressure
    field_simp [hρ, sub_ne_zero.mpr hγ]
    ring

noncomputable def ownerPrimitive (gamma : ℝ) (u : State ℝ) : BoundaryPrimitive ℝ :=
  ⟨u 0, pressure gamma u, (u 1 / u 0, u 2 / u 0)⟩

theorem uniformPhysical_consistent (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (hγ : gamma ≠ 1) (hρ : u 0 ≠ 0) :
    let w := ownerPrimitive gamma u
    openTransfer gamma area u (.subsonicInflow w) = physical gamma area u ∧
    openTransfer gamma area u (.supersonicInflow w) = physical gamma area u ∧
    openTransfer gamma area u (.subsonicOutflow w.pressure) = physical gamma area u ∧
    openTransfer gamma area u .supersonicOutflow = physical gamma area u := by
  have normal : normalMomentum u area/u 0 = dotArea (ownerPrimitive gamma u).velocity area := by
    unfold normalMomentum dotArea ownerPrimitive
    dsimp only
    ring
  have mixed : incomingVelocity area (normalMomentum u area/u 0) (ownerPrimitive gamma u).velocity =
      (ownerPrimitive gamma u).velocity := by
    rw [normal]
    simp [incomingVelocity]
  have restored : (ownerPrimitive gamma u).conserved gamma = u :=
    conserved_ofOwner _ _ hγ hρ
  constructor
  · simp only [openTransfer, mixed]
    change physical gamma area ((ownerPrimitive gamma u).conserved gamma) = _
    rw [restored]
  · refine ⟨?_, ?_, rfl⟩
    · simp only [openTransfer, restored]
    · simp only [openTransfer, ownerPrimitive, subsonicOutflow, physical]

inductive ExteriorField where
  | rho | p | vx | vy
  deriving BEq, DecidableEq, Repr

def ExteriorField.name : ExteriorField → String
  | .rho => "rho"
  | .p => "p"
  | .vx => "vx"
  | .vy => "vy"

inductive SampleRefusal where
  | missingInflow | missingOutflow | missingFarField
  | nonfinite | nonpositive | stagnant | sonic | incompatibleInflow
  deriving DecidableEq, Repr

structure BoundarySampleError where
  reason : SampleRefusal
  field : Option ExteriorField := none
  deriving DecidableEq, Repr

abbrev Sampling := ExceptT BoundarySampleError (StateM (Array ExteriorField))

variable {α : Type}

private def request (sample : ExteriorField → Option α) (decode : α → Option ℚ)
    (missing : SampleRefusal) (field : ExteriorField) (positive : Bool) : Sampling (α × ℚ) := do
  modify (·.push field)
  let some x := sample field | throw ⟨missing, some field⟩
  let some q := decode x | throw ⟨.nonfinite, some field⟩
  if positive && q ≤ 0 then throw ⟨.nonpositive, some field⟩
  return (x, q)

def prepareFarField (sample : ExteriorField → Option α) (decode : α → Option ℚ) :
    Sampling (BoundaryPrimitive α) := do
  let ask := request sample decode .missingFarField
  let (rho, _) ← ask .rho true
  let (p, _) ← ask .p true
  let (vx, _) ← ask .vx false
  let (vy, _) ← ask .vy false
  return ⟨rho, p, (vx, vy)⟩

def prepareOpen (gamma : ℚ) (area : Area ℚ) (owner : State ℚ)
    (sample : ExteriorField → Option α) (decode : α → Option ℚ) : Sampling (OpenData α) := do
  let q := normalMomentum owner area / owner 0
  let d := areaSquare area
  if q = 0 then throw ⟨.stagnant, none⟩
  if q < 0 then
    let ask := request sample decode .missingInflow
    let (rho, exactRho) ← ask .rho true
    let (p, exactP) ← ask .p true
    let soundSquared := d * (gamma * exactP / exactRho)
    let regime := classifyMagnitude q soundSquared
    if regime = .sonic then throw ⟨.sonic, none⟩
    let (vx, exactX) ← ask .vx false
    let (vy, exactY) ← ask .vy false
    let data := ⟨rho, p, (vx, vy)⟩
    if regime = .subsonic then return .subsonicInflow data
    let prescribedNormal := dotArea (exactX, exactY) area
    unless prescribedNormal < 0 && classifyMagnitude prescribedNormal soundSquared == .supersonic do
      throw ⟨.incompatibleInflow, none⟩
    return .supersonicInflow data
  match classifyMagnitude q (d * (gamma * pressure gamma owner / owner 0)) with
  | .sonic => throw ⟨.sonic, none⟩
  | .supersonic => return .supersonicOutflow
  | .subsonic =>
    let (p, _) ← request sample decode .missingOutflow .p true
    return .subsonicOutflow p

end CFDLean.Exec.FV.Contracts.EulerBoundary

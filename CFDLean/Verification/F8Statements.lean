import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver
import CFDLean.Exec.FV.Contracts.EulerBoundary.StageComposition

/-! Explicit statement targets for the F8 kernel comparison. -/

namespace CFDLean.Verification.F8Statements

open Lean
open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV.Contracts
open EulerBoundary Multidimensional F8Driver
open Mesh2D (Area Values)
open Mesh2D.Euler (State normalMomentum physical pressure)
open E1.Interval
open scoped BigOperators E1

def CheckedGeometry_incidentEdges : Prop :=
  ∀ {n ni nb : Nat} (mesh : Mesh2D.Mesh ℚ n ni nb) (quad : Fin n → Quad)
    (samples : Fin nb → Point) (checked : CheckedGeometry mesh quad samples) (f : Fin nb),
    let record := mesh.boundary[f]
    let edge := edgeOf (quad record.1) (checked.outsideSide f)
    edge.outward = record.2 ∧ edge.midpoint = samples f

def PatchPartition_sound : Prop :=
  ∀ {nb : Nat} {np : Nat} {S : Type} [AddCommMonoid S]
    (patch : Fin nb → Fin np) (transfer : Fin nb → S),
    (∑ p : Fin np, ∑ f ∈ Finset.univ.filter (fun f => patch f = p), transfer f) =
      ∑ f : Fin nb, transfer f

def LineEulerEmbedding_agrees : Prop :=
  ∀ (gamma area : ℝ) (u : FV1D.EulerState ℝ),
    Mesh2D.Euler.physical gamma (area, 0) (embedEulerLine u) =
      embedEulerLine ((Instances.euler gamma Real.sqrt).flux area u)

def LineEulerFE_agrees : Prop :=
  ∀ {n ni nb : Nat} (mesh : Mesh2D.Mesh ℝ n ni nb) (view : Indexed2D.Topology ℝ n ni nb)
    (gamma dt : ℝ) (u : Values (FV1D.EulerState ℝ) n)
    (inside : Values (FV1D.EulerState ℝ) ni) (outside : Values (FV1D.EulerState ℝ) nb),
    Fixed2D.advanceFromTransfers mesh view
      (Fixed2D.eulerModel gamma abs Real.sqrt max (fun _ => True) (fun _ => true))
      1 dt (u.map embedEulerLine) (inside.map embedEulerLine) (outside.map embedEulerLine) =
      (Mesh2D.advance mesh (· • ·) dt u (Mesh2D.scatter mesh inside outside)).map embedEulerLine

def LineEulerTableau_agrees : Prop :=
  ∀ {n : Nat} (tableau : ShuOsherTableau ℝ) (time dt : ℝ)
    (lineFE : FEAction Id (Fin tableau.count) ℝ (Values (FV1D.EulerState ℝ) n))
    (planarFE : FEAction Id (Fin tableau.count) ℝ (Values (Mesh2D.Euler.State ℝ) n))
    (_agrees : ∀ label t step u, (lineFE label t step u).map embedEulerLine =
      planarFE label t step (u.map embedEulerLine))
    (initial : Values (FV1D.EulerState ℝ) n),
    (runTableau (M := Id) tableau (fun a t step => t + a*step) lineFE (fun _ => blendValues)
      time dt initial).map embedEulerLine =
      runTableau (M := Id) tableau (fun a t step => t + a*step) planarFE (fun _ => blendValues)
        time dt (initial.map embedEulerLine)

def PressureWall_components : Prop :=
  ∀ {α : Type} [Zero α] [Mul α] (p : α) (area : Area α),
    pressureWall p area 0 = 0 ∧ pressureWall p area 1 = p * area.1 ∧
      pressureWall p area 2 = p * area.2 ∧ pressureWall p area 3 = 0

def ReflectedWall_eq_rusanov : Prop :=
  ∀ (gamma : ℝ) (area : Area ℝ) (coefficient : ℝ) (u : State ℝ)
    (_hA : areaSquare area ≠ 0) (_hρ : u 0 ≠ 0),
    reflectedWall gamma area coefficient u =
      rusanovTransfer (physical gamma area) coefficient u (reflectedState area u)

def Wall_entropyPotential : Prop :=
  ∀ (gamma : ℝ) (area : Area ℝ) (u : State ℝ) (wallPressure : ℝ)
    (_rho : u 0 ≠ 0) (_p : pressure gamma u ≠ 0),
    statePairing (entropyVariables gamma u) (pressureWall wallPressure area) -
      entropyPotential gamma area u =
      (gamma - 1) * normalMomentum u area * (wallPressure / pressure gamma u - 1)

def ReflectedWall_entropy_nonnegative : Prop :=
  ∀ (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (coefficient : ℝ) (_hg : 1 < gamma) (_hr : 0 < u 0) (_hp : 0 < pressure gamma u)
    (_ha : 0 < areaSquare area) (_hv : |normalMomentum u area / u 0| ≤ coefficient),
    0 ≤ statePairing (entropyVariables gamma u) (reflectedWall gamma area coefficient u) -
      entropyPotential gamma area u

def Classification_sound : Prop :=
  ∀ {α : Type} [LinearOrder α] [Mul α] {q c : α},
    (classifyMagnitude q c = .subsonic ↔ q*q < c) ∧
    (classifyMagnitude q c = .sonic ↔ q*q = c) ∧
    (classifyMagnitude q c = .supersonic ↔ c < q*q)

def Classification_area_sound : Prop :=
  ∀ (q d soundSquared : ℝ) (_hd : 0 ≤ d) (_hc : 0 ≤ soundSquared),
    let a := Real.sqrt d * Real.sqrt soundSquared
    (classifyMagnitude q (d * soundSquared) = .subsonic ↔ |q| < a) ∧
    (classifyMagnitude q (d * soundSquared) = .sonic ↔ |q| = a) ∧
    (classifyMagnitude q (d * soundSquared) = .supersonic ↔ a < |q|)

def SubInflow_velocityProjections : Prop :=
  ∀ (area exterior : Area ℝ) (normal : ℝ)
    (_hA : areaSquare area ≠ 0),
    let mixed := incomingVelocity area normal exterior
    dotArea mixed area = normal ∧
      mixed.2 * area.1 - mixed.1 * area.2 = exterior.2 * area.1 - exterior.1 * area.2

def SubOutflow_pressureOnly : Prop :=
  ∀ (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (externalPressure : ℝ),
    subsonicOutflow gamma area u externalPressure =
      physical gamma area u + pressureWall (externalPressure - pressure gamma u) area

def UniformPhysical_consistent : Prop :=
  ∀ (gamma : ℝ) (area : Area ℝ) (u : State ℝ)
    (_hγ : gamma ≠ 1) (_hρ : u 0 ≠ 0),
    let w := ownerPrimitive gamma u
    openTransfer gamma area u (.subsonicInflow w) = physical gamma area u ∧
    openTransfer gamma area u (.supersonicInflow w) = physical gamma area u ∧
    openTransfer gamma area u (.subsonicOutflow w.pressure) = physical gamma area u ∧
    openTransfer gamma area u .supersonicOutflow = physical gamma area u

def PhysicalFE_component_balance : Prop :=
  ∀ {n ni nb np : Nat} (mesh : Mesh2D.Mesh ℝ n ni nb)
    (view : Indexed2D.Topology ℝ n ni nb) (gamma dt : ℝ) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    (u : Values (State ℝ) n) (inside : Values (State ℝ) ni) (outside : Values (State ℝ) nb)
    (patch : Fin nb → Fin np),
    amount mesh (realFE mesh view gamma dt u inside outside) =
      amount mesh u - dt • ∑ p, patchAmount patch outside p

def PhysicalSSP_component_balance : Prop :=
  ∀ {n ni nb : Nat} (mesh : Mesh2D.Mesh ℝ n ni nb) (dt : ℝ)
    {u u₁ u₂ u₄ : Values (State ℝ) n} {b₀ b₁ b₃ : State ℝ}
    (_first : amount mesh u₁ = amount mesh u - dt • b₀)
    (_second : amount mesh u₂ = amount mesh u₁ - dt • b₁)
    (_third : amount mesh u₄ = amount mesh (blendStates (3/4) u (1/4) u₂) - dt • b₃),
    amount mesh (blendStates (1/3) u (2/3) u₄) =
      amount mesh u - dt • ((1/6 : ℝ) • (b₀ + b₁) + (2/3 : ℝ) • b₃)

def RusanovBar_implies_tadmor : Prop :=
  ∀ {gamma rate : ℝ} (area : Area ℝ) (_hg : 1 < gamma)
    (_ha : 0 < rate) {l r : State ℝ}
    (_hl : l ∈ Blocks.euler2DDomain gamma) (_hr : r ∈ Blocks.euler2DDomain gamma)
    (_face : RusanovFaceEntropy (Blocks.euler2DDomain gamma) (physicalEulerEntropy gamma)
      (physical gamma area) (eulerEntropyFlux gamma area) rate l r),
    statePairing (entropyVariables gamma r - entropyVariables gamma l)
      (rusanovTransfer (physical gamma area) rate l r) ≤
      entropyPotential gamma area r - entropyPotential gamma area l

def PhysicalFE_entropy_budget : Prop :=
  ∀ {n ni nb : Nat} {gamma dt : ℝ} (mesh : Mesh2D.Mesh ℝ n ni nb)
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
        entropyPotential gamma record.area u[record.owner]),
    let out := realFE mesh view gamma dt u inside outside
    let r := timeRemainder mesh gamma u out
    let d := interiorDissipation mesh gamma u inside
    let b := entropyBoundarySum mesh gamma u outside
    0 ≤ r ∧ 0 ≤ d ∧
      totalEntropy mesh gamma out - totalEntropy mesh gamma u + dt*b = r - dt*d ∧
      totalEntropy mesh gamma out - totalEntropy mesh gamma u + dt*b ≤ r

def PhysicalSSP_entropy_budget : Prop :=
  ∀ {n ni nb : Nat} (mesh : Mesh2D.Mesh ℝ n ni nb) {gamma dt : ℝ}
    (hg : 1 < gamma) (positive : ∀ i : Fin n, 0 < mesh.volume[i])
    {u u₁ u₂ u₄ : Values (State ℝ) n}
    (initial : ∀ i : Fin n, u[i] ∈ Blocks.euler2DDomain gamma)
    (second_ok : ∀ i : Fin n, u₂[i] ∈ Blocks.euler2DDomain gamma)
    (last_ok : ∀ i : Fin n, u₄[i] ∈ Blocks.euler2DDomain gamma)
    {b₀ b₁ b₃ r₀ r₁ r₃ d₀ d₁ d₃ : ℝ}
    (first : totalEntropy mesh gamma u₁ - totalEntropy mesh gamma u + dt*b₀ ≤ r₀ - dt*d₀)
    (second : totalEntropy mesh gamma u₂ - totalEntropy mesh gamma u₁ + dt*b₁ ≤ r₁ - dt*d₁)
    (third : totalEntropy mesh gamma u₄ - totalEntropy mesh gamma (blendStates (3/4) u (1/4) u₂) +
      dt*b₃ ≤ r₃ - dt*d₃),
    totalEntropy mesh gamma (blendStates (1/3) u (2/3) u₄) - totalEntropy mesh gamma u +
      dt*((b₀+b₁)/6 + (2/3)*b₃) ≤ (r₀+r₁)/6 + (2/3)*r₃ - dt*((d₀+d₁)/6 + (2/3)*d₃)

def VerifyBoundaryRun_sound : Prop :=
  ∀ (c : PhysicalCase) (caseSha binarySha : String)
    {candidate observed : Json} {bound : ReportMatch candidate observed}
    (_replayed : runReport c caseSha binarySha = .ok candidate)
    (_checked : verifyReport candidate observed = .ok bound),
    ∃ report, runReport c caseSha binarySha = .ok report ∧ observed.compress = report.compress ∧
      ∃ witness, verifyReport report observed = .ok witness

def UncontaminatedWindow_sound : Prop :=
  ∀ {S : Type} (cells first last : Nat)
    (u v : Nat → Nat → S)
    (_locality : ∀ t i, 0 < i → i+1 < cells →
      u t (i-1) = v t (i-1) → u t i = v t i → u t (i+1) = v t (i+1) →
      u (t+1) i = v (t+1) i)
    (visits : Nat) (_leftScope : visits ≤ first) (_rightScope : last+visits ≤ cells)
    (_initial : ∀ i, first-visits ≤ i → i < last+visits → u 0 i = v 0 i)
    (i : Nat) (_left : first ≤ i) (_right : i < last),
    u visits i = v visits i

def MeasurementTime_sound : Prop :=
  ∀ {lo hi horizon : ℚ} (_h : 0 ≤ horizon)
    (_left : lo < 0) (_right : horizon < hi),
    ∀ t : ℚ, 0 ≤ t → t ≤ horizon → lo < t ∧ t < hi

def ReplayBoundaryStep_sound : Prop :=
  ∀ {mesh : PhysicalMesh} (stage : ReferenceForward mesh),
    stage.output = referenceAdvance mesh stage.gamma stage.dt stage.input stage.inside stage.outside

def BoundedLine_FE_local : Prop :=
  ∀ {α S : Type} [Zero α] [OfNat α 1] [Neg α] [Div α]
    [Zero S] [Add S] [Sub S] {n : Nat} (dx dt : α) (scale : α → S → S)
    (flux : Area α → S → S → S) (u v : Values S (n+1)) (ba bb : Values S 2)
    (i : Fin (n+1)) (_left : 0 < i.val) (_right : i.val < n)
    (_same : ∀ j : Fin (n+1), (j.val+1 = i.val ∨ j.val = i.val ∨ j.val = i.val+1) → u[j] = v[j]),
    let mesh := lineRecords n dx
    let a := (Mesh2D.transfers mesh flux u ba).1
    let b := (Mesh2D.transfers mesh flux v bb).1
    (Mesh2D.advance mesh scale dt u (Mesh2D.scatter mesh a ba))[i] =
      (Mesh2D.advance mesh scale dt v (Mesh2D.scatter mesh b bb))[i]

def BoundedLine_window : Prop :=
  ∀ {α S : Type} [Zero α] [OfNat α 1] [Neg α] [Div α]
    [Zero S] [Add S] [Sub S] {n : Nat} (dx : α) (dt : Nat → α) (scale : α → S → S)
    (flux : Nat → Mesh2D.Area α → S → S → S)
    (u v : Nat → Mesh2D.Values S (n+1)) (bu bv : Nat → Mesh2D.Values S 2)
    (_stepU : ∀ t,
      let mesh := lineRecords n dx
      let inside := (Mesh2D.transfers mesh (flux t) (u t) (bu t)).1
      u (t+1) = Mesh2D.advance mesh scale (dt t) (u t) (Mesh2D.scatter mesh inside (bu t)))
    (_stepV : ∀ t,
      let mesh := lineRecords n dx
      let inside := (Mesh2D.transfers mesh (flux t) (v t) (bv t)).1
      v (t+1) = Mesh2D.advance mesh scale (dt t) (v t) (Mesh2D.scatter mesh inside (bv t)))
    (first last visits : Nat) (_leftScope : visits ≤ first) (_rightScope : last+visits ≤ n+1)
    (_initial : ∀ i : Fin (n+1), first-visits ≤ i.val → i.val < last+visits → (u 0)[i] = (v 0)[i])
    (i : Fin (n+1)) (_left : first ≤ i.val) (_right : i.val < last),
    (u visits)[i] = (v visits)[i]

def PhysicalLineTransfer_transverse : Prop :=
  ∀ (g a rate : ℚ) (u : CartesianEuler.State ℚ)
    (resolved : ResolvedBoundary ℚ) (_state : u.get 2 = 0) (_sample : LineBoundaryData resolved),
    (realizedTransfer (referenceModel g) g (a, 0) u rate resolved).get 2 = 0

def ReferenceAdvance_cast : Prop :=
  ∀ (mesh : PhysicalMesh)
    (view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    (stage : ReferenceForward mesh),
    castCells stage.output = realFE (castMesh mesh.exact) view stage.gamma stage.dt
      (castCells stage.input) (castCells (stage.inside.map (·.transfer)))
      (castCells (stage.outside.map (·.transfer)))

def ReferenceForward_entropy : Prop :=
  ∀ (mesh : PhysicalMesh)
    (_view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    (stage : ReferenceForward mesh),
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
        r - stage.dt*d

def ReferenceSSP_entropy : Prop :=
  ∀ {mesh : PhysicalMesh} {g dt : ℚ}
    (_view : Indexed2D.Topology ℝ mesh.cells mesh.inside mesh.outside)
    {first second third : ReferenceForward mesh} {out : Cells ℚ mesh.cells}
    (_chain : SSPStageChain mesh g dt first second third out),
    let geometry := castMesh mesh.exact
    totalEntropy geometry g (castCells out) - totalEntropy geometry g (castCells first.input) +
      (dt : ℝ) * ((first.boundaryEntropyTotal+second.boundaryEntropyTotal)/6 +
        (2/3)*third.boundaryEntropyTotal) ≤
      (first.timeRemainderTotal+second.timeRemainderTotal)/6 + (2/3)*third.timeRemainderTotal -
      (dt : ℝ)*((first.dissipationTotal+second.dissipationTotal)/6 + (2/3)*third.dissipationTotal)

def ExactEntropy_sound : Prop :=
  ∀ (p terms : Nat) (c : PhysicalCase) (u : Cells ℚ c.mesh.cells),
    Encloses (exactEntropy p terms c u)
      (∑ i : Fin c.mesh.cells, (c.mesh.exact.volume[i.val] : ℝ) *
        Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState (u.get i).get))

def ReferenceFE_budgetUpper_sound : Prop :=
  ∀ (c : PhysicalCase) (stage : ReferenceForward c.mesh)
    (bounds : StageEntropies c stage),
    let budget := referenceFE_budgetUpper c stage bounds
    totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.output) -
      totalEntropy (castMesh c.mesh.exact) stage.gamma (castCells stage.input) +
      (stage.dt : ℝ)*(∑ k : Fin c.patches.size, patchEntropyValue c stage k) ≤
      ((budget.remainder - stage.dt*budget.dissipation : ℚ) : ℝ)

def ReferenceSSP_budgetUpper_sound : Prop :=
  ∀ (c : PhysicalCase)
    {first second third : ReferenceForward c.mesh} {final : Cells ℚ c.mesh.cells}
    (chain : SSPStageChain c.mesh c.gammaExact c.dtExact first second third final)
    (b₀ : StageEntropies c first) (b₁ : StageEntropies c second) (b₃ : StageEntropies c third),
    let budget := referenceSSP_budgetUpper c chain b₀ b₁ b₃
    totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells final) -
      totalEntropy (castMesh c.mesh.exact) c.gammaExact (castCells first.input) +
      (c.dtExact : ℝ)*(((∑ k : Fin c.patches.size, patchEntropyValue c first k) +
        (∑ k : Fin c.patches.size, patchEntropyValue c second k))/6 +
        (2/3)*(∑ k : Fin c.patches.size, patchEntropyValue c third k)) ≤
      ((budget.remainder - c.dtExact*budget.dissipation : ℚ) : ℝ)

end CFDLean.Verification.F8Statements

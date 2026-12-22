import Driver
import FV1DDriverStages
import CaseFile.Schema
import CFDLean.Exec.FV.EulerCompatibility
import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.Instances.BurgersHLL
import CFDLean.Exec.FV.CellRates
import CFDLean.Exec.FV.HighOrderNative

/-! Unified native driver options, CFL and stage checks. -/

namespace FV1DDriver
open CFDLean.Exec CFDLean.Exec.FV1D

inductive Schedule where
  | fixedSteps (count : Nat)
  | fixedTime (target : Float)
  | adaptive (target : Float)

def Schedule.name : Schedule → String
  | .fixedSteps _ => "fixed-steps"
  | .fixedTime _ => "fixed-to-final-time"
  | .adaptive _ => "adaptive-clipped"

def Schedule.target : Schedule → Option Float
  | .fixedSteps _ => none
  | .fixedTime t | .adaptive t => some t

def Schedule.isFixed : Schedule → Bool
  | .adaptive _ => false
  | _ => true

structure NumericalOptions where
  cfl : Float
  cflMax : Float
  integrator : TimeIntegrator
  schedule : Schedule

def integratorName : TimeIntegrator → String
  | .forwardEuler => "forward-euler"
  | .ssprk2 => "ssprk2"
  | .ssprk3 => "ssprk3"

inductive Model where
  | burgers
  | euler
  | advection

/-- The frozen FV1D-U coverage table, grouped only where the result IDs coincide. -/
def refinementIds (model : Model) (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) : List String :=
  match model with
  | .advection => []
  | _ => legacyRefinementIds model r s mesh
where
 legacyRefinementIds model r s mesh :=
  let ids := match model, r, s, mesh with
    | .burgers, .firstOrder, .forwardEuler, .uniform _ => ["FVA-B", "E0-S"]
    | .burgers, .firstOrder, .forwardEuler, .explicit _ => ["FVNA-F"]
    | .burgers, .firstOrder, _, .uniform _ => ["E0-S"]
    | .burgers, .firstOrder, _, .explicit _ => ["U-B1"]
    | .burgers, .muscl _, _, .uniform _ => ["E0c-S"]
    | .burgers, .muscl _, _, .explicit _ => ["FVNA-M"]
    | .burgers, .wenoJS5 _, .forwardEuler, .uniform _ => ["B-F", "G-P"]
    | .burgers, .wenoJS5 _, .forwardEuler, .explicit _ => ["B-F"]
    | .burgers, .wenoJS5 _, .ssprk2, _ => ["U-B1"]
    | .burgers, .wenoJS5 _, .ssprk3, .uniform _ => ["B-3", "G-P"]
    | .burgers, .wenoJS5 _, .ssprk3, .explicit _ => ["B-3"]
    | .euler, .firstOrder, .forwardEuler, .uniform _ => ["FVA-E"]
    | .euler, .firstOrder, .forwardEuler, .explicit _ => ["FVNA-F"]
    | .euler, .muscl .minmod, .forwardEuler, _ => ["E-F"]
    | .euler, .muscl .minmod, _, _ => ["U-S1"]
    | .euler, .muscl _, .forwardEuler, _ => ["U-L2"]
    | .euler, .muscl _, _, _ => ["U-L2", "U-S1"]
    | .euler, .wenoJS5 _, .forwardEuler, .uniform _ => ["E-F", "G-P"]
    | .euler, .wenoJS5 _, .forwardEuler, .explicit _ => ["E-F"]
    | .euler, _, _, _ => ["U-S1"]
    | .advection, _, _, _ => []
  ids ++ ["U-I"]

/-- Speed and the left owner of its face, or the owner of an invalid speed. -/
abbrev Radius := Except Nat (Float × Nat)

structure Physics (S : Type) where
  valid : S → Bool
  invalid : String
  radius : Array S → Radius
  fe : Float → Array S → Array S
  blend : Float → Array S → Float → Array S → Array S
  invalidRate : String := "invalid Rusanov face speed"
  guarded : Option (Array S → Except String (FV.HighOrderNative.Prepared S)) := none

/-- Cache the rate and update for the same legacy stage input.
The two projections agree with the driver operations for every state and timestep. -/
structure LegacyPreparation {S : Type} (physics : Physics S) where
  evaluate : Array S → Radius × (Float → Array S)
  radius_eq : ∀ u, (evaluate u).1 = physics.radius u
  forward_eq : ∀ u dt, (evaluate u).2 dt = physics.fe dt u

open FV in
private def wenoJS5SelectedSide {α : Type} {n : Nat} [Scalar α]
    {width : Fin n → α} {unitArea : α} [∀ k, OfNat α k] (epsilon : α) :
    ScalarReconstruction (Periodic1D.mesh width unitArea) :=
  fun values cell incidence =>
    let edge (back ahead : Fin n → Fin n) :=
      CFDLean.GradedWeno.edge epsilon (CFDLean.GradedWeno.gather back ahead width cell)
        (CFDLean.GradedWeno.gather back ahead values cell)
    if incidence.2 then edge prevIdx nextIdx else edge nextIdx prevIdx

@[csimp] private theorem wenoJS5_compiled : @FV.Periodic1D.wenoJS5 = @wenoJS5SelectedSide := by
  funext α n scalar width unitArea numerals epsilon values cell incidence
  cases right : incidence.2 <;> simp [FV.Periodic1D.wenoJS5, wenoJS5SelectedSide, wenoCell, right]

open FV in
private def periodicReconstruction {n : Nat} (width : Fin n → Float)
    (r : ReconstructionOption Float) (profile : Internal.ArithmeticProfile) :
    ScalarReconstruction (Periodic1D.mesh width 1) :=
  match r with
  | .firstOrder => firstOrder
  | .muscl limiter => Internal.muscl1D profile (limiterSlope limiter)
  | .wenoJS5 epsilon => Periodic1D.wenoJS5 epsilon

open FV in
/-- Materialize conserved components before the next stage reads them, so indexed Euler
components do not repeat earlier flux and blend evaluations. -/
private def storeCells {S : Type} (coordinates : Components Float S) (cells : Array S) : Array S :=
  let packed := cells.map fun cell => Vector.ofFn (coordinates.unpack cell)
  packed.map fun cell => coordinates.pack cell.get

open FV in
private theorem storeCells_eq {S : Type} (coordinates : Components Float S)
    (roundTrip : ∀ cell, coordinates.pack (coordinates.unpack cell) = cell) (cells : Array S) :
    storeCells coordinates cells = cells := by
  have readBack (field : Fin coordinates.count → Float) : (Vector.ofFn field).get = field := by
    funext c
    change (Vector.ofFn field)[c.val] = field c
    rw [Vector.getElem_ofFn]
  simp [storeCells, Array.map_map, Function.comp_def, readBack, roundTrip]

open FV in
private def periodicPhysics {n : Nat} {S : Type} (width : Fin n → Float)
    (model : FV.Model Float Float S) (coordinates : Components Float S)
    (r : ReconstructionOption Float) (flux : NumericalTransfer Float S) (profile : Internal.ArithmeticProfile)
    (validMean : S → Bool) (invalid : String) : Physics S :=
  let mesh := Periodic1D.mesh width 1
  let indices := Periodic1D.cellIndex width 1
  let sides := Periodic1D.incidenceIndex width 1
  let reconstruct := periodicReconstruction width r profile
  let state (u : Array S) (i : Fin n) := u[i.val]?.getD model.zero
  let stencil (i : Fin n) := #[i]
  let radius (u : Array S) :=
    let traces := liftCells (m := mesh) model coordinates reconstruct stencil (state u)
    faceSpeedMaximum (m := mesh) model indices Float.isFinite
      (facePair (m := mesh) (fun (_ : Unit) _ tag _ => nomatch tag) () (traces.get indices sides))
  let fe dt u :=
    storeCells coordinates
      (Internal.advanceIndexedProfile profile width 1 model coordinates reconstruct stencil flux 0 dt (state u)).toArray
  let blendCells a u b v :=
    storeCells coordinates (Vector.ofFn (blend (m := mesh) model a (state u) b (state v))).toArray
  { valid := validMean, invalid, radius, fe, blend := blendCells }

open FV Instances.BurgersHLL in
/-- Validate the actual oriented Davis signals and the transfer that consumes them. -/
def checkedHLLRate {A : Type} (project : A → Float) : FaceRate A Float Float :=
  fun area left right => do
    let normal := project area
    if !(normal.isFinite && left.isFinite && right.isFinite) then none else
    let speeds := signals normal left right
    let (low, high) := speeds
    let gap := high - low
    if !(low.isFinite && high.isFinite && gap.isFinite) || high < low then none else
    if low < high && !(0 < gap) then none else
    if !(fromSignals normal left right speeds).isFinite then none else
    some (signalRate speeds)

def burgersHLLClaims : List String := ["BLK-HLLX-REFINE", "BLK-HLLX-PATH", "BLK-EXT"]

def burgersHLLCertificateReason : String := "requires-rusanov-flux"

open FV Instances.BurgersHLL in
def burgersHLLPhysics (mesh : MeshOption Float) (n : Nat) : Physics Float :=
  let widths := mesh.toWidths n
  let width (i : Fin n) := widths[i.val]!
  let model := Instances.burgers (α := Float)
  let base := periodicPhysics width model (scalarComponents Float) .firstOrder
    (transfer line) .canonical Float.isFinite "non-finite Burgers state"
  let geometry := Periodic1D.mesh width 1
  let indices := Periodic1D.cellIndex width 1
  let sides := Periodic1D.incidenceIndex width 1
  { base with
    radius := fun u =>
      let stored := liftCells (m := geometry) model (scalarComponents Float) firstOrder
        (fun i => #[i]) (fun i => u[i.val]?.getD model.zero)
      let pairs := facePair (m := geometry) (fun (_ : Unit) _ tag _ => nomatch tag) ()
        (stored.get indices sides)
      cellRateMaximum (m := geometry) indices 1 Float.isFinite (checkedHLLRate line) pairs
    invalidRate := "invalid Burgers HLL face signal, transfer or cell rate" }

open FV in
theorem periodicPhysics_fe_eq {n : Nat} {S : Type} (width : Fin n → Float)
    (model : FV.Model Float Float S) (coordinates : Components Float S)
    (r : ReconstructionOption Float) (flux : NumericalTransfer Float S)
    (profile : Internal.ArithmeticProfile) (valid : S → Bool) (invalid : String) (dt : Float) (u : Array S)
    (roundTrip : ∀ cell, coordinates.pack (coordinates.unpack cell) = cell) :
    let op := Internal.periodicOperator profile width 1 model coordinates
      (periodicReconstruction width r profile) (fun i => #[i]) flux
    (periodicPhysics width model coordinates r flux profile valid invalid).fe dt u =
      Array.ofFn (Internal.advanceProfile (m := Periodic1D.mesh width 1) profile
        model coordinates op 0 dt (fun i => u[i.val]?.getD model.zero)) := by
  let field := fun i : Fin n => u[i.val]?.getD model.zero
  let advance := Internal.advanceIndexedProfile profile width 1 model coordinates
    (periodicReconstruction width r profile) (fun i => #[i]) flux 0 dt field
  change storeCells coordinates advance.toArray = _
  rw [storeCells_eq coordinates roundTrip]
  have cells : advance.toArray = Array.ofFn advance.get := by
    apply Array.ext
    · simp
    · intro i first second
      rw [Array.getElem_ofFn]
      rfl
  rw [cells]
  exact congrArg Array.ofFn (Periodic1D.advanceIndexedProfile_get_with profile width 1 model coordinates
    (periodicReconstruction width r profile) (fun i => #[i]) flux 0 dt field)

/-- The frozen radius reduction, used as the specification for the driver bridge. -/
def legacyRadius {n : Nat} {S : Type} (pair : Fin n → S × S) (speed : S → Float) : Radius := do
  let endpoints := Vector.ofFn pair
  let mut result := (0.0, 0)
  for i in List.finRange n do
    let a := speed endpoints[i].2
    let b := speed endpoints[nextIdx i].1
    if !a.isFinite || !b.isFinite || a < 0 || b < 0 then throw i.val
    let radius := max a b
    if radius > result.1 then result := (radius, i.val)
  return result

open FV in
private theorem periodicPhysics_radius_eq {n : Nat} {S : Type} (width : Fin n → Float)
    (model : FV.Model Float Float S) (coordinates : Components Float S)
    (r : ReconstructionOption Float) (flux : NumericalTransfer Float S)
    (profile : Internal.ArithmeticProfile) (valid : S → Bool) (invalid : String) (u : Array S)
    (pair : Fin n → S × S) (speed : S → Float) (sameSpeed : ∀ q, model.speed 1 q q = speed q)
    (sameTraces : ∀ c side, lift (m := Periodic1D.mesh width 1) model coordinates
      (periodicReconstruction width r profile) (fun i => #[i]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (fun i => u[i.val]?.getD model.zero) (c, side) =
        if side then (pair c).2 else (pair c).1) :
    (periodicPhysics width model coordinates r flux profile valid invalid).radius u = legacyRadius pair speed := by
  have pairs : facePair (m := Periodic1D.mesh width 1) (fun (_ : Unit) _ tag _ => nomatch tag) ()
      (lift model coordinates (periodicReconstruction width r profile) (fun i => #[i])
        (Periodic1D.cellIndex width 1) (Periodic1D.incidenceIndex width 1) (fun i => u[i.val]?.getD model.zero)) =
      fun f => ((pair f).2, (pair (nextIdx f)).1) := by
    funext f
    simp [facePair, Periodic1D.mesh, sameTraces]
  have readPair (i : Fin n) : (Vector.ofFn pair)[i] = pair i := by
    change (Vector.ofFn pair)[i.val] = pair i
    rw [Vector.getElem_ofFn]
  unfold periodicPhysics legacyRadius
  change faceSpeedMaximum (m := Periodic1D.mesh width 1) model (Periodic1D.cellIndex width 1) Float.isFinite
    (facePair (fun (_ : Unit) _ tag _ => nomatch tag) ()
      (lift model coordinates (periodicReconstruction width r profile) (fun i => #[i])
        (Periodic1D.cellIndex width 1) (Periodic1D.incidenceIndex width 1)
        (fun i => u[i.val]?.getD model.zero))) = _
  rw [pairs]
  simp only [faceSpeedMaximum, Periodic1D.mesh, Periodic1D.cellIndex, ← Array.forIn_toList, Array.toList_ofFn,
    sameSpeed, readPair]
  rfl

private def stageWidths (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat) :
    Fin n → Float :=
  let widths := (stageMesh r mesh n).toWidths n
  fun i => widthAt widths i.val

private theorem stageWidths_eq (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat) :
    stageWidths r mesh n = fun i => widthAt (mesh.toWidths n) i.val := by
  cases r <;> rfl

-- Lean can enter a partially applied width function for every stencil read.
-- A uniform mesh needs only its scalar width at runtime.
private def stageWidthsNative (_ : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat) :
    Fin n → Float :=
  match mesh with
  | .uniform dx => fun _ => dx
  | .explicit widths => fun i => widthAt widths i.val

@[csimp] private theorem stageWidths_compiled : @stageWidths = @stageWidthsNative := by
  funext r mesh n i
  rw [stageWidths_eq]
  cases mesh with
  | uniform dx =>
    change widthAt (Array.replicate n dx) i.val = dx
    rw [widthAt_of_lt _ (by simp)]
    simp
  | explicit widths => rfl

open FV in
private def burgersProfile (r : ReconstructionOption Float) (mesh : MeshOption Float) :
    Internal.ArithmeticProfile :=
  match r, mesh with
  | .firstOrder, .uniform _ | .muscl _, .uniform _ => .uniformBurgers
  | .muscl _, .explicit _ => .gradedBurgersMUSCL
  | _, _ => .fv1d

open FV in
def burgersPhysics (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat) : Physics Float :=
  let width := stageWidths r mesh n
  let profile := burgersProfile r mesh
  let model := FV1D.Compatibility.legacyBurgers (α := Float)
  let coordinates := scalarComponents Float
  periodicPhysics width model coordinates r (Internal.rusanovProfile profile model coordinates Scalar.half)
    profile Float.isFinite "non-finite Burgers state"

open FV in
def eulerPhysics (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat)
    (gamma : Float) (valid : EulerState Float → Bool) : Physics (EulerState Float) :=
  let width := stageWidths r mesh n
  let fluxModel := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt valid
  let endpointModel := FV1D.euler (1 : Float) 2 gamma Float.abs Float.sqrt max
  let model := { fluxModel with speed := fun _ => endpointModel.speed }
  let coordinates := conservedComponents Float 3
  periodicPhysics width model coordinates r
    (Internal.rusanovProfile .fv1d fluxModel coordinates Scalar.half) .fv1d valid "inadmissible Euler state"

open FV in
def nativeHighOrderPhysics {S : Type} (policy : HighOrderNative.Policy S)
    (blend : Float → Array S → Float → Array S → Array S)
    (prepare : Array S → Except String (HighOrderNative.Prepared S)) : Physics S where
  valid := policy.valid
  invalid := "inadmissible reconstructed state"
  radius u := match prepare u with
    | .ok stage => .ok (stage.rate, stage.cell)
    | .error _ => .error 0
  fe dt u := match prepare u with
    | .ok stage => stage.forward dt
    | .error _ => u
  blend := blend
  guarded := some prepare

open FV in
private def uniformHoPhysics {S : Type} [Inhabited S] (r : ReconstructionOption Float)
    (dx : Float) (n : Nat) (model : FV.Model Float Float S) (coordinates : Components Float S)
    (flux : NumericalTransfer Float S) (rate : Float → S → S → Float)
    (policy : HighOrderNative.Policy S) : Physics S :=
  let width : Fin n → Float := fun _ => dx
  let mesh := Periodic1D.mesh width 1
  let idx := Periodic1D.cellIndex width 1
  let state (u : Array S) (i : Fin n) := u[i.val]?.getD model.zero
  let pairs (reconstruction : ReconstructionOption Float) (u : Array S) : Array (Array (S × S)) :=
    let raw := liftCells (m := mesh) { model with testAdmissible := fun _ => true, variableMap := none } coordinates
      (periodicReconstruction width reconstruction .uniformBurgers) (fun i => #[i]) (state u)
    Array.ofFn fun i : Fin n =>
      #[facePair (m := mesh) (fun (_ : Unit) _ tag _ => nomatch tag) ()
        (raw.get idx (Periodic1D.incidenceIndex width 1)) i]
  let layout : HighOrderNative.Layout Float :=
    { volume := fun _ => dx
      faces := Array.ofFn fun i : Fin n => ⟨i.val, (nextIdx i).val, 0, 1⟩
      lines := fun i => #[⟨(i + n - 1) % n, i, 0⟩]
      multipliers := #[1]
      lobatto := match r with | .wenoJS5 _ => true | _ => false }
  nativeHighOrderPhysics policy
    (fun a l b r => storeCells coordinates (Array.zipWith (fun x y =>
      model.add (model.scale a x) (model.scale b y)) l r))
    (fun u =>
      let advance dt (ts : Array S) :=
        let residual := scatter (m := mesh) model idx (fun f => ts[f.val]?.getD model.zero)
        let op := fvOperator (m := mesh) model 1 (fun _ _ => residual)
        storeCells coordinates (Array.ofFn (advanceFV (m := mesh) model op 0 dt (state u)))
      let integrate (a : Float) (pair : Nat → S × S) :=
        let states := pair 0
        flux a states.1 states.2
      let unlimited := match r with
        | .muscl .none => none
        | .muscl _ => some (pairs (.muscl .none) u)
        | _ => none
      HighOrderNative.prepare layout coordinates policy rate integrate u (pairs r u) unlimited
        (fun i _ _ => u[i]!) advance)

open FV in
def burgersInvariantPhysics (r : ReconstructionOption Float) (dx : Float) (n : Nat)
    (lo hi : Float) (scale : Bool) : Physics Float :=
  let model := FV1D.Compatibility.legacyBurgers (α := Float)
  let coordinates := scalarComponents Float
  uniformHoPhysics r dx n model coordinates
    (Internal.rusanovProfile .uniformBurgers model coordinates Scalar.half) model.speed
    (HighOrderNative.interval lo hi scale)

open FV in
def eulerInvariantPhysics (r : ReconstructionOption Float) (dx : Float) (n : Nat)
    (gamma : Float) (valid : EulerState Float → Bool) : Physics (EulerState Float) :=
  let model := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt valid
  let coordinates := conservedComponents Float 3
  uniformHoPhysics r dx n model coordinates (Internal.rusanovProfile .fv1d model coordinates Scalar.half)
    (fun a l r => model.speed a l r / 2) { finite := fun u => (List.finRange 3).all fun k => (u k).isFinite, valid }

open FV in
def advectionPhysics (r : ReconstructionOption Float) (mesh : MeshOption Float) (n : Nat)
    (velocity : Float) : Physics Float :=
  let width := stageWidths r mesh n
  periodicPhysics width (Instances.advection velocity) (scalarComponents Float) r
    (upwind fun area => velocity * area) .canonical Float.isFinite "non-finite advection state"

open FV in
private theorem periodicPhysics_fe_size {n : Nat} {S : Type} (width : Fin n → Float)
    (model : FV.Model Float Float S) (coordinates : Components Float S)
    (r : ReconstructionOption Float) (flux : NumericalTransfer Float S)
    (profile : Internal.ArithmeticProfile) (valid : S → Bool) (invalid : String) (dt : Float) (u : Array S) :
    ((periodicPhysics width model coordinates r flux profile valid invalid).fe dt u).size = n := by
  simp [periodicPhysics, storeCells]

open FV in
private theorem periodicPhysics_blend_eq {n : Nat} {S : Type} (width : Fin n → Float)
    (model : FV.Model Float Float S) (coordinates : Components Float S)
    (r : ReconstructionOption Float) (flux : NumericalTransfer Float S)
    (profile : Internal.ArithmeticProfile) (valid : S → Bool) (invalid : String)
    (roundTrip : ∀ cell, coordinates.pack (coordinates.unpack cell) = cell)
    (a b : Float) (u v : Array S) (hu : u.size = n) (hv : v.size = n) :
    (periodicPhysics width model coordinates r flux profile valid invalid).blend a u b v =
      Array.zipWith (fun p q => model.add (model.scale a p) (model.scale b q)) u v := by
  unfold periodicPhysics
  dsimp only
  rw [storeCells_eq coordinates roundTrip]
  apply Array.ext
  · simp [hu, hv]
  · intro i hi hj
    have iu : i < u.size := by simpa [hu] using (show i < n by simpa using hi)
    have iv : i < v.size := by simpa [hv] using (show i < n by simpa using hi)
    simp [blend, Array.getElem?_eq_getElem iu, Array.getElem?_eq_getElem iv]

private theorem uniformWidth (dx : Float) {n : Nat} :
    (fun i : Fin n => widthAt ((MeshOption.uniform dx).toWidths n) i.val) = fun _ => dx := by
  funext i
  change widthAt (Array.replicate n dx) i.val = dx
  rw [widthAt_of_lt _ (by simp)]
  simp

open FV FV1D.Compatibility in
theorem burgersPhysics_fe_eq_profile (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (dt : Float) (u : Array Float) :
    (burgersPhysics r mesh u.size).fe dt u =
      burgersProfileStep r .forwardEuler (stageMesh r mesh u.size) dt u := by
  unfold burgersPhysics
  rw [periodicPhysics_fe_eq _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)]
  have readState (j : Fin u.size) : u[j.val]?.getD (legacyBurgers (α := Float)).zero = u[j] := by
    rw [Array.getElem?_eq_getElem j.isLt]
    rfl
  simp only [readState]
  rw [stageWidths_eq]
  cases r <;> cases mesh <;>
    simp only [burgersProfileStep, stageMesh, burgersProfile, runLegacySchedule, runAutonomous_fe,
      periodicReconstruction]
  case wenoJS5.uniform =>
    simp only [burgersWenoProfile, Internal.periodicStep, MeshOption.toWidths]
  all_goals try rw [uniformWidth]
  all_goals
    simp only [uniformBurgersFirstOrder, uniformBurgersMUSCL, gradedBurgersMUSCL,
      burgersFirstOrderProfile, burgersWenoProfile, Internal.periodicStep]
  all_goals
    apply congrArg Array.ofFn
    funext i
    simp only [Internal.periodicOperator, Internal.advanceProfile, advanceFV, fvOperator,
      Internal.fvResidualProfile, Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
    repeat rw [lift_scalar _ _ _ _ _ _ _ rfl rfl]
    rfl

open FV FV1D.Compatibility in
theorem burgersPhysics_fe_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (dt : Float) (u : Array Float) :
    (burgersPhysics r mesh u.size).fe dt u =
      burgersStep r .forwardEuler (stageMesh r mesh u.size) dt u :=
  (burgersPhysics_fe_eq_profile r mesh dt u).trans
    (FV1D.Compatibility.burgersStep_eqGeneric r .forwardEuler (stageMesh r mesh u.size) dt u).symm

open FV FV1D.Compatibility in
theorem eulerPhysics_fe_eq_profile (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (gamma : Float) (valid : EulerState Float → Bool) (dt : Float) (u : Array (EulerState Float)) :
    (eulerPhysics r mesh u.size gamma valid).fe dt u =
      eulerProfileForward r mesh gamma Float.sqrt valid dt u := by
  unfold eulerPhysics
  rw [periodicPhysics_fe_eq _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)]
  have readState (j : Fin u.size) : u[j.val]?.getD (eulerProfileModel gamma Float.sqrt valid).zero = u[j] := by
    rw [Array.getElem?_eq_getElem j.isLt]
    rfl
  simp only [readState]
  rw [stageWidths_eq]
  cases r with
  | firstOrder =>
    cases mesh <;> simp only [eulerProfileForward, periodicReconstruction]
    all_goals try rw [uniformWidth]
    all_goals rfl
  | muscl limiter => cases limiter <;> rfl
  | wenoJS5 epsilon => rfl

theorem eulerPhysics_fe_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (gamma : Float) (valid : EulerState Float → Bool) (dt : Float) (u : Array (EulerState Float)) :
    (eulerPhysics r mesh u.size gamma valid).fe dt u =
      eulerForwardEuler r mesh gamma Float.sqrt valid dt u :=
  (eulerPhysics_fe_eq_profile r mesh gamma valid dt u).trans
    (FV1D.Compatibility.eulerForwardEuler_eqGeneric r mesh gamma Float.sqrt valid dt u).symm

open FV in
theorem burgersPhysics_blend_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (n : Nat) (a b : Float) (u v : Array Float) (hu : u.size = n) (hv : v.size = n) :
    (burgersPhysics r mesh n).blend a u b v = axpby a u b v := by
  unfold burgersPhysics
  exact periodicPhysics_blend_eq _ _ _ _ _ _ _ _ (fun _ => rfl) a b u v hu hv

open FV in
theorem eulerPhysics_blend_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (n : Nat) (gamma : Float) (valid : EulerState Float → Bool)
    (a b : Float) (u v : Array (EulerState Float)) (hu : u.size = n) (hv : v.size = n) :
    (eulerPhysics r mesh n gamma valid).blend a u b v = eulerBlend a u b v := by
  unfold eulerPhysics
  exact periodicPhysics_blend_eq _ _ _ _ _ _ _ _ (fun _ => rfl) a b u v hu hv

private theorem observedStep_eq_on_size {S : Type} {n : Nat}
    (s : TimeIntegrator) (step step' : Array S → Array S)
    (mix mix' : Float → Array S → Float → Array S → Array S)
    (stepEq : ∀ v, v.size = n → step v = step' v)
    (stepSize : ∀ v, (step v).size = n)
    (mixEq : ∀ a b v w, v.size = n → w.size = n → mix a v b w = mix' a v b w)
    (mixSize : ∀ a b v w, (mix a v b w).size = n)
    (u : Array S) (hu : u.size = n) :
    observedStep (M := Id) s (fun _ _ => ()) step mix u =
      observedStep (M := Id) s (fun _ _ => ()) step' mix' u := by
  open Scalar in
  cases s with
  | forwardEuler => exact stepEq u hu
  | ssprk2 =>
    change mix half u half (step (step u)) = mix' half u half (step' (step' u))
    rw [mixEq _ _ _ _ hu (stepSize _), stepEq _ (stepSize _), stepEq u hu]
  | ssprk3 =>
    change mix third u twoThirds (step (mix threeQuarters u quarter (step (step u)))) =
      mix' third u twoThirds (step' (mix' threeQuarters u quarter (step' (step' u))))
    rw [mixEq _ _ _ _ hu (stepSize _), stepEq _ (mixSize _ _ _ _),
      mixEq _ _ _ _ hu (stepSize _), stepEq _ (stepSize _), stepEq u hu]

open FV1D.Compatibility in
/-- Uniform first-order Burgers uses the shared FE operator at every observed stage. -/
theorem burgersPhysics_firstOrder_observed (s : TimeIntegrator) (dx dt : Float) (u : Array Float) :
    observedStep (M := Id) s (fun _ _ => ()) ((burgersPhysics .firstOrder (.uniform dx) u.size).fe dt)
      (burgersPhysics .firstOrder (.uniform dx) u.size).blend u =
      runLegacySchedule s (uniformBurgersFirstOrder dx dt) axpby u := by
  let p := burgersPhysics .firstOrder (.uniform dx) u.size
  have observed : observedStep (M := Id) s (fun _ _ => ()) (p.fe dt) p.blend u =
      observedStep (M := Id) s (fun _ _ => ()) (uniformBurgersFirstOrder dx dt) axpby u := by
    apply observedStep_eq_on_size (n := u.size)
    · intro v hv
      have step : (burgersPhysics .firstOrder (.uniform dx) v.size).fe dt v =
          uniformBurgersFirstOrder dx dt v :=
        burgersPhysics_fe_eq_profile .firstOrder (.uniform dx) dt v
      simpa only [p, hv] using step
    · intro v
      exact periodicPhysics_fe_size _ _ _ _ _ _ _ _ _ v
    · exact burgersPhysics_blend_eq_legacy .firstOrder (.uniform dx) u.size
    · intro a b v w
      simp [p, burgersPhysics, periodicPhysics, storeCells]
    · rfl
  exact observed.trans (by cases s <;> rfl)

theorem burgersPhysics_step_eq_legacy (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (dt : Float) (u : Array Float) :
    observedStep (M := Id) s (fun _ _ => ()) ((burgersPhysics r mesh u.size).fe dt)
      (burgersPhysics r mesh u.size).blend u = burgersStep r s mesh dt u := by
  rw [← burgersStages_eq r s mesh dt u]
  apply observedStep_eq_on_size (n := u.size)
  · intro v hv
    simpa only [hv] using burgersPhysics_fe_eq_legacy r mesh dt v
  · intro v
    exact periodicPhysics_fe_size _ _ _ _ _ _ _ _ _ v
  · exact burgersPhysics_blend_eq_legacy r mesh u.size
  · intro a b v w
    simp [burgersPhysics, periodicPhysics, storeCells]
  · rfl

open FV1D.Compatibility in
/-- Uniform first-order Euler uses the shared spatial profile at each observed stage. -/
theorem eulerPhysics_firstOrder_observed (s : TimeIntegrator) (dx gamma : Float)
    (valid : EulerState Float → Bool) (dt : Float) (u : Array (EulerState Float)) :
    observedStep (M := Id) s (fun _ _ => ()) ((eulerPhysics .firstOrder (.uniform dx) u.size gamma valid).fe dt)
      (eulerPhysics .firstOrder (.uniform dx) u.size gamma valid).blend u =
      runLegacySchedule s (eulerProfileForward .firstOrder (.uniform dx) gamma Float.sqrt valid dt)
        eulerBlend u := by
  let p := eulerPhysics .firstOrder (.uniform dx) u.size gamma valid
  let fe := eulerProfileForward .firstOrder (.uniform dx) gamma Float.sqrt valid dt
  have observed : observedStep (M := Id) s (fun _ _ => ()) (p.fe dt) p.blend u =
      observedStep (M := Id) s (fun _ _ => ()) fe eulerBlend u := by
    apply observedStep_eq_on_size (n := u.size)
    · intro v hv
      simpa only [p, fe, hv] using eulerPhysics_fe_eq_profile .firstOrder (.uniform dx) gamma valid dt v
    · intro v
      exact periodicPhysics_fe_size _ _ _ _ _ _ _ _ _ v
    · exact eulerPhysics_blend_eq_legacy .firstOrder (.uniform dx) u.size gamma valid
    · intro a b v w
      simp [p, eulerPhysics, periodicPhysics, storeCells]
    · rfl
  exact observed.trans (by cases s <;> rfl)

theorem eulerPhysics_step_eq_legacy (r : ReconstructionOption Float) (s : TimeIntegrator)
    (mesh : MeshOption Float) (gamma : Float) (valid : EulerState Float → Bool)
    (dt : Float) (u : Array (EulerState Float)) :
    observedStep (M := Id) s (fun _ _ => ()) ((eulerPhysics r mesh u.size gamma valid).fe dt)
      (eulerPhysics r mesh u.size gamma valid).blend u =
      eulerStep r s mesh gamma Float.sqrt valid dt u := by
  rw [← eulerStages_eq r s mesh gamma Float.sqrt valid dt u]
  apply observedStep_eq_on_size (n := u.size)
  · intro v hv
    simpa only [hv] using eulerPhysics_fe_eq_legacy r mesh gamma valid dt v
  · intro v
    exact periodicPhysics_fe_size _ _ _ _ _ _ _ _ _ v
  · exact eulerPhysics_blend_eq_legacy r mesh u.size gamma valid
  · intro a b v w
    simp [eulerPhysics, periodicPhysics, storeCells]
  · rfl

private def legacyBurgersPair (r : ReconstructionOption Float) (mesh : MeshOption Float)
    (u : Array Float) (i : Fin u.size) : Float × Float :=
  let w := mesh.toWidths u.size
  match r, mesh with
  | .firstOrder, _ => (u[i], u[i])
  | .muscl l, .uniform _ => (limFaceMinus l u i, limFacePlus l u i)
  | .muscl l, .explicit _ => (nuRightState l w u (prevIdx i), nuLeftState l w u i)
  | .wenoJS5 epsilon, _ => wenoCell epsilon (fun j => widthAt w j.val) (fun j => u[j]) i

open FV in
theorem burgersRadius_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float) (u : Array Float) :
    (burgersPhysics r mesh u.size).radius u = legacyRadius (legacyBurgersPair r mesh u) Float.abs := by
  unfold burgersPhysics
  apply periodicPhysics_radius_eq
  · intro q
    change (if Float.abs q ≤ Float.abs q then Float.abs q else Float.abs q) = _
    exact ite_self _
  · intro i side
    rw [lift_scalar _ _ _ _ _ _ _ rfl rfl]
    have readState (j : Fin u.size) : u[j.val]?.getD (FV1D.Compatibility.legacyBurgers (α := Float)).zero = u[j] := by
      rw [Array.getElem?_eq_getElem j.isLt]
      rfl
    simp only [readState]
    have neighbor : nextIdx (prevIdx i) = i := by
      apply Fin.ext
      have inRange := i.isLt
      simp only [nextIdx, prevIdx]
      rw [Nat.mod_add_mod, show i.val + u.size - 1 + 1 = i.val + u.size by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt inRange]
    cases r <;> cases mesh <;> cases side <;>
      simp [periodicReconstruction, legacyBurgersPair, burgersProfile, stageWidths, stageMesh,
        nuRightState, neighbor, limFaceMinus, limFacePlus, limSlopeAt, nuLeftState, nuSlopeAt,
        nuBackDiff, nuFwdDiff, Internal.muscl1D, Internal.ArithmeticProfile.unscaledDifferences,
        MeshOption.toWidths, Periodic1D.wenoJS5, firstOrder]

open FV in
theorem eulerRadius_eq_legacy (r : ReconstructionOption Float) (mesh : MeshOption Float) (gamma : Float)
    (valid : EulerState Float → Bool) (u : Array (EulerState Float)) :
    let source := FV1D.euler (1 : Float) 2 gamma Float.abs Float.sqrt max
    (eulerPhysics r mesh u.size gamma valid).radius u =
      legacyRadius (eulerSelectedPair r valid (mesh.toWidths u.size) u) (fun q => source.speed q q) := by
  dsimp only
  unfold eulerPhysics
  apply periodicPhysics_radius_eq
  · intro q
    rfl
  · intro i side
    rw [stageWidths_eq]
    let w := mesh.toWidths u.size
    let width (j : Fin u.size) := widthAt w j.val
    let model := FV1D.Compatibility.eulerProfileModel gamma Float.sqrt valid
    have readState (j : Fin u.size) : u[j.val]?.getD model.zero = u[j] := by
      rw [Array.getElem?_eq_getElem j.isLt]
      rfl
    change lift (m := Periodic1D.mesh width 1) model (conservedComponents Float 3) (periodicReconstruction width r .fv1d)
      (fun j => #[j]) (Periodic1D.cellIndex width 1) (Periodic1D.incidenceIndex width 1)
      (fun j => u[j.val]?.getD model.zero) (i, side) = _
    simp only [readState]
    cases r with
    | firstOrder =>
      rw [Periodic1D.lift_pair width 1 model (conservedComponents Float 3) _ _ _ i side rfl]
      simp [periodicReconstruction, firstOrder, conservedComponents, model, FV1D.Compatibility.eulerProfileModel,
        FV1D.Compatibility.unitModel, eulerSelectedPair]
    | muscl limiter =>
      cases limiter
      case minmod =>
        have slope : limiterSlope (α := Float) .minmod = Scalar.minmod := by rfl
        simpa [periodicReconstruction, eulerSelectedPair, width, model, w, slope] using
          FV1D.Compatibility.eulerCell_eqSelectedReconstruction (α := Float) .minmod 0 w u gamma Float.sqrt valid i side
      all_goals
        simp only [periodicReconstruction, eulerSelectedPair]
        exact FV1D.Compatibility.eulerMusclCell_eqLift (α := Float) _ w u gamma Float.sqrt valid i side
    | wenoJS5 epsilon =>
      simpa [periodicReconstruction, eulerSelectedPair, width, model, w] using
        FV1D.Compatibility.eulerCell_eqSelectedReconstruction (α := Float) .weno epsilon w u gamma Float.sqrt valid i side

private def checkState {S : Type} (physics : Physics S) (step : Nat) (stage : String)
    (u : Array S) : Except String Unit := do
  if let some cell := u.findIdx? (fun q => !physics.valid q) then
    throw s!"step {step} stage {stage} cell {cell}: {physics.invalid}"

private def checkedRadius {S : Type} (physics : Physics S) (step : Nat) (stage : String)
    (u : Array S) : Except String (Float × Nat) := do
  checkState physics step stage u
  if let some prepare := physics.guarded then
    let prepared ← (prepare u).mapError fun reason => s!"step {step} stage {stage} {reason}"
    return (prepared.rate, prepared.cell)
  (physics.radius u).mapError fun cell =>
    s!"step {step} stage {stage} cell {cell}: {physics.invalidRate}"

/-- Nat is unbounded. Decode an integral binary64 value without a saturating UInt64 conversion. -/
private def stepCount (ratio : Float) : Except String Nat := do
  if !ratio.isFinite then throw "fixed timestep count must be finite"
  let bits := (max 1 ratio.ceil).toBits.toNat
  let significand := bits % 2^52 + 2^52
  let exponent := bits / 2^52 % 2048
  return if exponent >= 1075 then significand * 2^(exponent - 1075)
    else significand / 2^(1075 - exponent)

/-- Largest number of time steps a run may plan or take. -/
def maxSteps : Nat := 10 ^ 9

private def stepCapMessage : String := s!"the run needs more than {maxSteps} time steps (step limit)"

structure Plan where
  count : Option Nat
  dt : Option Float

/-- Use a rate supplied by the actual first stage when planning a shared schedule. -/
def planFromRate (options : NumericalOptions) (h speed : Float) : Except String Plan := do
  let limit := options.cfl * h
  if !limit.isFinite || limit <= 0 then throw "CFL times minimum width must be finite and positive"
  let initialDt := limit / speed
  match options.schedule with
  | .adaptive _ => return ⟨none, none⟩
  | .fixedSteps n =>
    if speed == 0 then throw "zero initial speed requires --final-time"
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    if n > maxSteps then throw stepCapMessage
    return ⟨some n, some initialDt⟩
  | .fixedTime target =>
    if speed == 0 then return ⟨some 1, some target⟩
    if !initialDt.isFinite || initialDt <= 0 then throw "fixed timestep must be finite and positive"
    let n ← stepCount (target / initialDt)
    if n > maxSteps then throw stepCapMessage
    return ⟨some n, some (target / n.toFloat)⟩

def planRun {S : Type} (options : NumericalOptions) (h : Float) (physics : Physics S)
    (u : Array S) : Except String Plan := do
  if let .fixedSteps 0 := options.schedule then
    checkState physics 0 "initial" u
    return ⟨some 0, none⟩
  let (speed, _) ← checkedRadius physics 0 "initial" u
  planFromRate options h speed

structure StageCfl where
  maximum : Float := 0
  abovePlanned : Nat := 0
  scaledCells : Nat := 0
  limitedCells : Nat := 0

private def requirePrepared {S : Type} (physics : Physics S)
    (prepare : Array S → Except String (FV.HighOrderNative.Prepared S))
    (step stage : Nat) (u : Array S) : Except String (FV.HighOrderNative.Prepared S) := do
  checkState physics step (toString stage) u
  (prepare u).mapError fun reason => s!"step {step} stage {stage} {reason}"

private def observePrepared {S : Type} (prepared : FV.HighOrderNative.Prepared S)
    (options : NumericalOptions) (dt : Float) (step stage : Nat) : StateT StageCfl (Except String) Unit := do
  let used := dt * prepared.rate
  if !used.isFinite || (prepared.rate > 0 && dt > options.cflMax / prepared.rate) then
    throw s!"step {step} stage {stage} cell {prepared.cell} {prepared.sample}: sample CFL failure (nu_eff={sci used}, NUMAX={sci options.cflMax})"
  let excess := if used > options.cfl * (1 + 1e-12) then 1 else 0
  modify fun summary => ⟨max used summary.maximum, summary.abovePlanned + excess,
    summary.scaledCells + prepared.scaledCells, summary.limitedCells + prepared.limitedCells⟩

private def observeLegacyCfl (options : NumericalOptions) (h dt speed : Float)
    (step stage cell : Nat) : StateT StageCfl (Except String) Unit := do
  let used := dt * speed / h
  -- Allow roundoff from the separately rounded product and quotient at the CFL boundary.
  if !used.isFinite || dt * speed > options.cflMax * h * (1 + 1e-12) then
    throw s!"step {step} stage {stage} cell {cell}: CFL stop (nu_eff={sci used}, NU={sci options.cfl}, NUMAX={sci options.cflMax})"
  let excess := if used > options.cfl * (1 + 1e-12) && used <= options.cflMax then 1 else 0
  modify fun summary => ⟨max used summary.maximum, summary.abovePlanned + excess, summary.scaledCells, summary.limitedCells⟩

private def requireLegacyPrepared {S : Type} (physics : Physics S) (prepare : LegacyPreparation physics)
    (step stage : Nat) (u : Array S) : Except String ((Float × Nat) × (Float → Array S)) := do
  checkState physics step (toString stage) u
  let (radius, forward) := prepare.evaluate u
  let checked ← radius.mapError fun cell =>
    s!"step {step} stage {stage} cell {cell}: {physics.invalidRate}"
  return (checked, forward)

private def observeStage {S : Type} (physics : Physics S) (options : NumericalOptions)
    (h dt : Float) (step stage : Nat) (v : Array S) : StateT StageCfl (Except String) Unit := do
  if let some prepare := physics.guarded then
    let prepared ← requirePrepared physics prepare step stage v
    return ← observePrepared prepared options dt step stage
  let (speed, cell) ← checkedRadius physics step (toString stage) v
  observeLegacyCfl options h dt speed step stage cell

private def advance {S : Type} (physics : Physics S) (options : NumericalOptions) (h dt : Float)
    (step : Nat) (u : Array S) : Except String (Array S × StageCfl) := do
  let (next, summary) ← (observedStep options.integrator (observeStage physics options h dt step) (physics.fe dt) physics.blend u).run {}
  checkState physics step "final" next
  return (next, summary)

structure SavedStep (S : Type) where
  number : Nat
  time : Float
  dt : Float
  cfl : Float
  final : Bool
  input : Array S
  output : Array S

private def scheduledStep (options : NumericalOptions) (plan : Plan)
    (h t : Float) (i : Nat) (initialRate : Unit → Except String Float) : Except String (Float × Float × Bool) := do
  if i > maxSteps then throw stepCapMessage
  let target := options.schedule.target
  let remaining := target.getD 0 - t
  let dt ← match plan.dt with
    | some dt => pure dt
    | none =>
      let speed ← initialRate ()
      pure (if speed == 0 then remaining else min (options.cfl * h / speed) remaining)
  let time := match plan.count, target with
    | some k, some finish => if i == k then finish else i.toFloat * dt
    | some _, none => i.toFloat * dt
    | none, some finish => if dt == remaining then finish else min finish (t + dt)
    | none, none => t + dt
  if !dt.isFinite || dt <= 0 || !time.isFinite || time <= t || t + dt <= t then
    throw s!"step {i} stage 1: timestep cannot advance time"
  let final := plan.count.elim (target.any (time >= ·)) (i == ·)
  return (dt, time, final)

private def prepareSavedStep {S : Type} (physics : Physics S) (options : NumericalOptions)
    (plan : Plan) (h t : Float) (i : Nat) (u : Array S) :
    Except String {out : SavedStep S × StageCfl // out.1.number = i ∧ out.1.input = u ∧
      advance physics options h out.1.dt i u = .ok (out.1.output, out.2)} := do
  let (dt, time, final) ← scheduledStep options plan h t i
    (fun _ => (checkedRadius physics i "1" u).map Prod.fst)
  match accepted : advance physics options h dt i u with
  | .error msg => throw msg
  | .ok (next, stageCfl) =>
    return ⟨(⟨i, time, dt, stageCfl.maximum, final, u, next⟩, stageCfl), rfl, rfl, accepted⟩

/-- One scheduled step and the one callback fed from that same result. -/
def evolveStep {S : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (h t : Float) (i : Nat) (u : Array S) (save : SavedStep S → IO Unit) :
    IO (Except String (SavedStep S × StageCfl)) := do
  match prepareSavedStep physics options plan h t i u with
  | .error msg => return .error msg
  | .ok prepared =>
    save prepared.val.1
    return .ok prepared.val

private theorem next_of_observed {σ ε X : Type}
    {observe : StateT σ (Except ε) Unit} {action : StateT σ (Except ε) X}
    {s final : σ} {output : X}
    (accepted : ((do observe; action).run s) = .ok (output, final)) :
    ∃ state, action.run state = .ok (output, final) := by
  change (do
    let (_, state) ← observe.run s
    action.run state) = .ok (output, final) at accepted
  cases h : observe.run s with
  | error reason => simp [h, bind, Except.bind] at accepted
  | ok pair =>
    rcases pair with ⟨report, state⟩
    cases report
    exact ⟨state, by simpa [h, bind, Except.bind] using accepted⟩

private theorem output_of_pure {σ ε X : Type} {s final : σ} {output expected : X}
    (accepted : (pure expected : StateT σ (Except ε) X).run s = .ok (output, final)) :
    output = expected := by
  change Except.ok (expected, s) = Except.ok (output, final) at accepted
  exact (congrArg Prod.fst (Except.ok.inj accepted)).symm

/-- An accepted observer run has the same output as the pure tableau. -/
theorem observedStep_success_output {σ ε α X : Type} [Scalar α]
    (method : TimeIntegrator) (observe : Nat → X → StateT σ (Except ε) Unit)
    (fe : X → X) (blend : α → X → α → X → X) (u : X) (state final : σ)
    (output : X) (accepted : (observedStep method observe fe blend u).run state = .ok (output, final)) :
    output = observedStep (M := Id) method (fun _ _ => ()) fe blend u := by
  rw [observedStep_eq_legacy] at accepted ⊢
  cases method
  · obtain ⟨_, rest⟩ := next_of_observed accepted
    exact output_of_pure rest
  · obtain ⟨_, rest⟩ := next_of_observed accepted
    obtain ⟨_, rest⟩ := next_of_observed rest
    exact output_of_pure rest
  · obtain ⟨_, rest⟩ := next_of_observed accepted
    obtain ⟨_, rest⟩ := next_of_observed rest
    obtain ⟨_, rest⟩ := next_of_observed rest
    exact output_of_pure rest

private theorem advance_success_output {S : Type} (physics : Physics S) (options : NumericalOptions)
    (h dt : Float) (i : Nat) (u output : Array S) (summary : StageCfl)
    (accepted : advance physics options h dt i u = .ok (output, summary)) :
    ∃ observedState,
      (observedStep options.integrator (observeStage physics options h dt i)
        (physics.fe dt) physics.blend u).run {} = .ok (output, observedState) := by
  let run := (observedStep options.integrator (observeStage physics options h dt i)
    (physics.fe dt) physics.blend u).run {}
  change (do
    let (next, st) ← run
    checkState physics i "final" next
    pure (next, st)) = .ok (output, summary) at accepted
  cases result : run with
  | error msg => simp [result, bind, Except.bind] at accepted
  | ok pair =>
    rcases pair with ⟨next, nextSummary⟩
    cases checked : checkState physics i "final" next <;>
      simp [result, checked, bind, Except.bind, pure, Except.pure] at accepted
    exact ⟨nextSummary, by simpa only [accepted.1] using result⟩

/-- A successful step saves exactly the pure result and calls the observer once. -/
theorem evolveStep_pure_callback {S : Type} (physics : Physics S) (options : NumericalOptions)
    (plan : Plan) (h t : Float) (i : Nat) (u : Array S) (save : SavedStep S → IO Unit) :
    (∃ msg, evolveStep physics options plan h t i u save = pure (.error msg)) ∨
      ∃ (saved : SavedStep S) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        saved.output = observedStep (M := Id) options.integrator (fun _ _ => ())
          (physics.fe saved.dt) physics.blend u ∧
        evolveStep physics options plan h t i u save = (do
          save saved
          pure (.ok (saved, summary))) := by
  unfold evolveStep
  cases prepared : prepareSavedStep physics options plan h t i u with
  | error msg => exact .inl ⟨msg, rfl⟩
  | ok out =>
    obtain ⟨state, accepted⟩ := advance_success_output physics options h out.val.1.dt i u
      out.val.1.output out.val.2 out.property.2.2
    have bound := @observedStep_success_output StageCfl String Float (Array S) _ options.integrator
      (observeStage physics options h out.val.1.dt i) (physics.fe out.val.1.dt) physics.blend
      u {} state out.val.1.output accepted
    exact .inr ⟨out.val.1, out.val.2, out.property.1, out.property.2.1, bound, rfl⟩

/-- An accepted prepared FE row contains the pure FE output and is the value passed to the callback. -/
theorem evolveStep_fe_callback {S : Type} (physics : Physics S) (options : NumericalOptions)
    (plan : Plan) (h t : Float) (i : Nat) (u : Array S) (save : SavedStep S → IO Unit)
    (method : options.integrator = .forwardEuler) :
    (∃ msg, evolveStep physics options plan h t i u save = pure (.error msg)) ∨
      ∃ (saved : SavedStep S) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        saved.output = observedStep (M := Id) .forwardEuler (fun _ _ => ()) (physics.fe saved.dt) physics.blend u ∧
        evolveStep physics options plan h t i u save = (do
          save saved
          pure (.ok (saved, summary))) := by
  simpa only [method] using evolveStep_pure_callback physics options plan h t i u save

@[inline] private def preparedStage {S P : Type} (prepare : Nat → Nat → Array S → Except String P)
    (advanceStage : P → Float → Nat → Nat → StateT StageCfl (Except String) (Array S))
    (cached : Option P) (dt : Float) (step stage : Nat) (state : Array S) :
    StateT StageCfl (Except String) (Array S) := do
  let prepared ← match if stage == 1 then cached else none with
    | some prepared => pure prepared
    | none => prepare step stage state
  advanceStage prepared dt step stage

@[inline] private def preparedTableau {S P : Type} (physics : Physics S) (method : TimeIntegrator)
    (prepare : Nat → Nat → Array S → Except String P)
    (advanceStage : P → Float → Nat → Nat → StateT StageCfl (Except String) (Array S))
    (cached : Option P) (dt : Float) (step : Nat) (u : Array S) :
    StateT StageCfl (Except String) (Array S) :=
  let tableau := match method with
    | .forwardEuler => FV.feTableau (α := Float)
    | .ssprk2 => FV.ssprk2Tableau (0 : Float)
    | .ssprk3 => FV.ssprk3Tableau (0 : Float)
  FV.runTableau (M := StateT StageCfl (Except String)) tableau (T := Unit)
    (fun _ _ _ => ()) (fun label _ _ state =>
      let stage := match method with
        | .ssprk3 => if label.val == 3 then 3 else label.val + 1
        | _ => label.val + 1
      preparedStage prepare advanceStage cached dt step stage state)
    (fun _ a l b r => pure (physics.blend a l b r)) () () u

private theorem preparedTableau_ssprk3 {S P : Type} (physics : Physics S)
    (prepare : Nat → Nat → Array S → Except String P)
    (advanceStage : P → Float → Nat → Nat → StateT StageCfl (Except String) (Array S))
    (cached : Option P) (dt : Float) (step : Nat) (u : Array S) :
    preparedTableau physics .ssprk3 prepare advanceStage cached dt step u = (do
      let action := preparedStage prepare advanceStage cached dt step
      let first ← action 1 u
      let second ← action 2 first
      let third ← action 3 (physics.blend Scalar.threeQuarters u Scalar.quarter second)
      pure (physics.blend Scalar.third u Scalar.twoThirds third)) := by
  simp [preparedTableau, FV.runTableau, FV.runTableau.evaluate, FV.ssprk3Tableau,
    Fin.cases, Fin.induction, Fin.induction.go]
  rfl

/-- Use the checked stage object for the forward update and reuse the first adaptive stage for planning. -/
private def evolvePreparedStep {S P : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (prepare : Nat → Nat → Array S → Except String P) (rate : P → Float)
    (advanceStage : P → Float → Nat → Nat → StateT StageCfl (Except String) (Array S))
    (h t : Float) (step : Nat) (u : Array S) (save : SavedStep S → IO Unit) :
    IO (Except String (SavedStep S × StageCfl)) := do
  let evaluated := (do
    if step > maxSteps then throw stepCapMessage
    let cached ← if plan.dt.isNone then some <$> prepare step 1 u else pure none
    let (dt, time, final) ← scheduledStep options plan h t step
      (fun _ => pure (cached.elim 0 rate))
    let (next, summary) ← (preparedTableau physics options.integrator prepare advanceStage cached dt step u).run {}
    checkState physics step "final" next
    return (⟨step, time, dt, summary.maximum, final, u, next⟩, summary)
    : Except String (SavedStep S × StageCfl))
  match evaluated with
  | .error msg => return .error msg
  | .ok out =>
    save out.1
    return .ok out

private def advanceLegacyPrepared {S : Type} (options : NumericalOptions) (h : Float)
    (prepared : (Float × Nat) × (Float → Array S)) (dt : Float) (step stage : Nat) :
    StateT StageCfl (Except String) (Array S) := do
  let ((speed, cell), forward) := prepared
  observeLegacyCfl options h dt speed step stage cell
  pure (forward dt)

private theorem checkedLegacy_forward {S : Type} (physics : Physics S) (prepare : LegacyPreparation physics)
    {step stage : Nat} {u : Array S} {out : (Float × Nat) × (Float → Array S)}
    (success : requireLegacyPrepared physics prepare step stage u = .ok out) (dt : Float) :
    out.2 dt = physics.fe dt u := by
  unfold requireLegacyPrepared at success
  cases hState : checkState physics step (toString stage) u with
  | error msg => simp only [bind, Except.bind, hState] at success; cases success
  | ok checked =>
    cases evaluate : prepare.evaluate u with
    | mk radius forward =>
      cases radius with
      | error cell =>
        simp only [hState, evaluate, Except.mapError, bind, Except.bind] at success
        cases success
      | ok speed =>
        simp only [hState, evaluate, Except.mapError, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at success
        cases success
        simpa only [evaluate] using prepare.forward_eq u dt

private theorem legacyStage_output {S : Type} (physics : Physics S) (prepare : LegacyPreparation physics)
    (options : NumericalOptions) (h dt : Float) (step stage : Nat) (u : Array S)
    (cached : Option ((Float × Nat) × (Float → Array S)))
    (cacheSound : ∀ p, (if stage == 1 then cached else none) = some p →
      requireLegacyPrepared physics prepare step stage u = .ok p)
    {before after : StageCfl} {out : Array S}
    (accepted : (preparedStage (requireLegacyPrepared physics prepare) (advanceLegacyPrepared options h)
      cached dt step stage u).run before = .ok (out, after)) :
    out = physics.fe dt u := by
  have finish (p : (Float × Nat) × (Float → Array S))
      (certificate : requireLegacyPrepared physics prepare step stage u = .ok p)
      (result : (advanceLegacyPrepared options h p dt step stage).run before = .ok (out, after)) :
      out = physics.fe dt u := by
    rcases p with ⟨⟨speed, cell⟩, forward⟩
    change ((do observeLegacyCfl options h dt speed step stage cell; pure (forward dt)).run before) =
      .ok (out, after) at result
    obtain ⟨_, tail⟩ := next_of_observed result
    exact (output_of_pure tail).trans (checkedLegacy_forward physics prepare certificate dt)
  cases cachedStage : (if stage == 1 then cached else none) with
  | some p =>
    apply finish p (cacheSound p cachedStage)
    simpa only [preparedStage, cachedStage, pure_bind] using accepted
  | none =>
    simp only [preparedStage, cachedStage] at accepted
    cases loaded : requireLegacyPrepared physics prepare step stage u with
    | error msg => simp only [loaded] at accepted; cases accepted
    | ok p =>
      simp only [loaded] at accepted
      exact finish p loaded accepted


private theorem prepared_bind_success {σ ε X Y : Type}
    {first : StateT σ (Except ε) X} {rest : X → StateT σ (Except ε) Y}
    {before after : σ} {output : Y}
    (accepted : ((do let value ← first; rest value).run before) = .ok (output, after)) :
    ∃ value middle, first.run before = .ok (value, middle) ∧ (rest value).run middle = .ok (output, after) := by
  change (do
    let (value, next) ← first.run before
    (rest value).run next) = .ok (output, after) at accepted
  cases result : first.run before with
  | error msg => simp [result, bind, Except.bind] at accepted
  | ok pair =>
    obtain ⟨value, middle⟩ := pair
    exact ⟨value, middle, rfl, by simpa only [result, bind, Except.bind] using accepted⟩

/-- The legacy prepared SSPRK3 branch saves the pure tableau result after its native guards succeed. -/
theorem legacyPreparedSSPRK3_pure_output {S : Type} (physics : Physics S) (prepare : LegacyPreparation physics)
    (options : NumericalOptions) (h dt : Float) (step : Nat) (u : Array S)
    (cached : Option ((Float × Nat) × (Float → Array S)))
    (cacheSound : ∀ p, cached = some p → requireLegacyPrepared physics prepare step 1 u = .ok p)
    {summary : StageCfl} {out : Array S}
    (accepted : (preparedTableau physics .ssprk3 (requireLegacyPrepared physics prepare)
      (advanceLegacyPrepared options h) cached dt step u).run {} = .ok (out, summary)) :
    out = observedStep (M := Id) .ssprk3 (fun _ _ => ()) (physics.fe dt) physics.blend u := by
  rw [preparedTableau_ssprk3] at accepted
  obtain ⟨first, _, firstOk, afterFirst⟩ := prepared_bind_success accepted
  obtain ⟨second, _, secondOk, afterSecond⟩ := prepared_bind_success afterFirst
  obtain ⟨third, _, thirdOk, last⟩ := prepared_bind_success afterSecond
  have one := legacyStage_output physics prepare options h dt step 1 u cached
    (fun p hp => cacheSound p (by simpa using hp)) firstOk
  have two := legacyStage_output physics prepare options h dt step 2 first cached
    (fun _ hp => by simp at hp) secondOk
  have three := legacyStage_output physics prepare options h dt step 3
    (physics.blend Scalar.threeQuarters u Scalar.quarter second) cached (fun _ hp => by simp at hp) thirdOk
  rw [observedStep_eq_legacy]
  rw [output_of_pure last, three, two, one]
  rfl

/-- The cache built for a legacy native step is valid on its first SSPRK3 input. -/
theorem legacyPreparedSSPRK3_cached_pure_output {S : Type} (physics : Physics S) (prepare : LegacyPreparation physics)
    (options : NumericalOptions) (plan : Plan) (h dt : Float) (step : Nat) (u : Array S)
    (cached : Option ((Float × Nat) × (Float → Array S)))
    (cache : (if plan.dt.isNone then some <$> requireLegacyPrepared physics prepare step 1 u else pure none) = .ok cached)
    {summary : StageCfl} {out : Array S}
    (accepted : (preparedTableau physics .ssprk3 (requireLegacyPrepared physics prepare)
      (advanceLegacyPrepared options h) cached dt step u).run {} = .ok (out, summary)) :
    out = observedStep (M := Id) .ssprk3 (fun _ _ => ()) (physics.fe dt) physics.blend u := by
  apply legacyPreparedSSPRK3_pure_output physics prepare options h dt step u cached _ accepted
  intro p found
  rw [found] at cache
  split at cache
  · cases loaded : requireLegacyPrepared physics prepare step 1 u with
    | error msg => simp [loaded, Functor.map, Except.map] at cache
    | ok prepared =>
      simp only [loaded, Functor.map, Except.map, Except.ok.injEq, Option.some.injEq] at cache
      exact congrArg Except.ok cache
  · simp [pure, Except.pure] at cache

def evolveWithLegacyPreparation {S : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (h : Float) (initial : Array S) (save : SavedStep S → IO Unit)
    (legacyPrepare : Option (LegacyPreparation physics)) :
    IO (Except String (Nat × Float × Array S × StageCfl)) := do
  if plan.count == some 0 then return .ok (0, 0, initial, {})
  let mut t := 0.0
  let mut u := initial
  let mut steps := 0
  let mut summary : StageCfl := {}
  let advanceStep := match physics.guarded, legacyPrepare with
    | some prepare, _ => evolvePreparedStep physics options plan (requirePrepared physics prepare) (·.rate)
        (fun prepared dt step stage => do
          observePrepared prepared options dt step stage
          pure (prepared.forward dt)) h
    | none, some prepare => evolvePreparedStep physics options plan (requireLegacyPrepared physics prepare) (·.1.1)
        (advanceLegacyPrepared options h) h
    | none, none => evolveStep physics options plan h
  repeat
    let i := steps + 1
    match ← advanceStep t i u save with
    | .error msg => return .error msg
    | .ok (saved, stageCfl) =>
      summary := ⟨max summary.maximum stageCfl.maximum, summary.abovePlanned + stageCfl.abovePlanned,
        summary.scaledCells + stageCfl.scaledCells, summary.limitedCells + stageCfl.limitedCells⟩
      if saved.final then return .ok (saved.number, saved.time, saved.output, summary)
      steps := saved.number
      t := saved.time
      u := saved.output

def evolve {S : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (h : Float) (initial : Array S) (save : SavedStep S → IO Unit) :
    IO (Except String (Nat × Float × Array S × StageCfl)) :=
  evolveWithLegacyPreparation physics options plan h initial save none

/-- State at a complete native fixed-step boundary. -/
structure FixedCursor (S : Type) where
  number : Nat
  time : Float
  state : Array S
  summary : StageCfl := {}

structure FixedObservation (S : Type) where
  saved : SavedStep S
  slots : Vector (Array S) 6

/-- Iterate the very same scheduled action before and after a checkpoint. -/
def evolveFixedFrom {M : Type → Type} [Monad M] {S : Type}
    (advance : FixedCursor S → M (FixedCursor S)) : Nat → FixedCursor S → M (FixedCursor S)
  | 0, cursor => pure cursor
  | k + 1, cursor => do
    let next ← advance cursor
    evolveFixedFrom advance k next

theorem evolveFixedFrom_append {M : Type → Type} [Monad M] [LawfulMonad M] {S : Type}
    (advance : FixedCursor S → M (FixedCursor S)) (first remaining : Nat) (cursor : FixedCursor S) :
    evolveFixedFrom advance (first + remaining) cursor =
      (evolveFixedFrom advance first cursor >>= evolveFixedFrom advance remaining) := by
  induction first generalizing cursor with
  | zero => simp [evolveFixedFrom]
  | succ first ih =>
    simp [Nat.succ_add, evolveFixedFrom, ih, bind_assoc]

private def fixedFrame {M : Type → Type} [Monad M] {S : Type}
    (action : Nat → Array S → M (Array S))
    (blend : Float → Array S → Float → Array S → Array S) (initial : Array S) :
    M (Vector (Array S) 6) :=
  FV.runTableau.evaluate (FV.ssprk3Tableau (0 : Float)) (T := Unit)
    (fun _ _ _ => ()) (fun label _ _ state => action (if label.val = 3 then 3 else label.val + 1) state)
    (fun _ a l b r => pure (blend a l b r)) () () initial 5 (Nat.le_refl 5)

theorem fixedFrame_observedStep {M : Type → Type} [Monad M] {S : Type}
    (observe : Nat → Array S → M Unit) (forward : Array S → Array S)
    (blend : Float → Array S → Float → Array S → Array S) (initial : Array S) :
    (do
      let slots ← fixedFrame (fun i state => do observe i state; pure (forward state)) blend initial
      pure slots[5]) = observedStep .ssprk3 observe forward blend initial := by
  rfl

private def capturedStage {S : Type} (physics : Physics S) (options : NumericalOptions)
    (legacyPrepare : Option (LegacyPreparation physics)) (h dt : Float) (step : Nat)
    (stage : Nat) (state : Array S) : StateT StageCfl (Except String) (Array S) :=
  match legacyPrepare with
  | none => do
    observeStage physics options h dt step stage state
    pure (physics.fe dt state)
  | some prepare =>
    preparedStage (requireLegacyPrepared physics prepare) (advanceLegacyPrepared options h)
      none dt step stage state

private theorem fixedFrame_legacyPrepared {S : Type} (physics : Physics S)
    (options : NumericalOptions) (prepare : LegacyPreparation physics)
    (h dt : Float) (step : Nat) (state : Array S) :
    (do
      let slots ← fixedFrame (capturedStage physics options (some prepare) h dt step) physics.blend state
      pure slots[5]) =
    preparedTableau physics .ssprk3 (requireLegacyPrepared physics prepare)
      (advanceLegacyPrepared options h) none dt step state := by
  simp [fixedFrame, capturedStage, preparedTableau, FV.runTableau, FV.runTableau.evaluate,
    FV.ssprk3Tableau, Fin.cases, Fin.induction, Fin.induction.go]
  rfl

private def fixedObservation {S : Type} (physics : Physics S) (options : NumericalOptions)
    (legacyPrepare : Option (LegacyPreparation physics)) (plan : Plan)
    (h : Float) (cursor : FixedCursor S) : Except String (FixedObservation S × StageCfl) := do
  let step := cursor.number + 1
  let (dt, time, final) ← scheduledStep options plan h cursor.time step
    (fun _ => (checkedRadius physics step "1" cursor.state).map Prod.fst)
  let (slots, stages) ← (fixedFrame (capturedStage physics options legacyPrepare h dt step)
    physics.blend cursor.state).run {}
  let next := slots[5]
  checkState physics step "final" next
  let saved : SavedStep S := ⟨step, time, dt, stages.maximum, final, cursor.state, next⟩
  let previous := cursor.summary
  return (⟨saved, slots⟩, ⟨max previous.maximum stages.maximum, previous.abovePlanned + stages.abovePlanned,
    previous.scaledCells + stages.scaledCells, previous.limitedCells + stages.limitedCells⟩)

/-- The F6 opt-in explicit plan retains the stage CFL controls of the ordinary
driver and fixes the represented timestep before the initial state is advanced. -/
def planExplicitFixed {S : Type} (options : NumericalOptions) (physics : Physics S)
    (dt : Float) (initial : Array S) : Except String Plan := do
  let .fixedSteps count := options.schedule | throw "fixed-step plan required"
  unless count ≤ maxSteps do throw stepCapMessage
  unless dt.isFinite && 0 < dt && (count.toFloat * dt).isFinite do throw "invalid fixed timestep"
  checkState physics 0 "initial" initial
  return ⟨some count, some dt⟩

/-- Expose the six states emitted by the shared evaluator. The end index is
a capture boundary, so an early checkpoint does not change the original plan. -/
def evolveCapturedFixed {S : Type} (physics : Physics S) (options : NumericalOptions) (plan : Plan)
    (h : Float) (cursor : FixedCursor S) (stopIndex : Nat) (save : FixedObservation S → IO Unit)
    (legacyPrepare : Option (LegacyPreparation physics) := none) :
    IO (Except String (FixedCursor S)) := do
  let .fixedSteps count := options.schedule | return .error "fixed-step plan required"
  let some dt := plan.dt | return .error "fixed timestep required"
  let .ssprk3 := options.integrator | return .error "unsupported fixed-stage capture"
  unless physics.guarded.isNone do
    return .error "unsupported fixed-stage capture"
  unless plan.count == some count && cursor.number ≤ stopIndex && stopIndex ≤ count &&
      (cursor.number.toFloat * dt).toBits == cursor.time.toBits do
    return .error "invalid fixed-step cursor"
  let advance (previous : FixedCursor S) : ExceptT String IO (FixedCursor S) := ExceptT.mk do
    match fixedObservation physics options legacyPrepare plan h previous with
    | .error problem => return .error problem
    | .ok (observed, summary) =>
      save observed
      return .ok ⟨observed.saved.number, observed.saved.time, observed.saved.output, summary⟩
  (evolveFixedFrom advance (stopIndex - cursor.number) cursor).run

end FV1DDriver

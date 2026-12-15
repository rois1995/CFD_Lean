import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Reference
import CFDLean.Exec.E1.Limiter

/-! Inspect and reuse the transfers of the shared periodic Burgers profiles. -/

namespace CFDLean.Exec.FV.Contracts.Entropy

open CFDLean.Exec.FV1D.Compatibility
open scoped CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

abbrev Method := HighOrderBinary64.Method

private structure FaceProfile (α : Type) [Scalar α] (n : Nat) where
  arithmetic : Internal.ArithmeticProfile
  width : Fin n → α
  unit : α
  reconstruction : ScalarReconstruction (Periodic1D.mesh width unit)
  stencil : Fin n → Array (Fin n)

private def profile {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx : α) (n : Nat) : FaceProfile α n :=
  match method with
  | .musclVanLeer =>
    ⟨.uniformBurgers, fun _ => dx, 0,
      Internal.muscl1D .uniformBurgers (limiterSlope .vanLeer),
      fun i => #[prevIdx i, i, nextIdx i]⟩
  | .wenoJS5 =>
    let widths := (FV1D.MeshOption.uniform dx).toWidths n
    let width : Fin n → α := fun i => widthAt widths i.val
    ⟨.fv1d, width, 1, Periodic1D.wenoJS5 (width := width) (unitArea := 1) epsilon,
      fun i => #[i]⟩

private def profileFace {α : Type} [Scalar α] {n : Nat} (p : FaceProfile α n) (state : Fin n → α) :
    Fin n → α :=
  let m := Periodic1D.mesh p.width p.unit
  let coordinates := scalarComponents α
  let traces := lift (m := m) legacyBurgers coordinates p.reconstruction p.stencil
    (Periodic1D.cellIndex p.width p.unit) (Periodic1D.incidenceIndex p.width p.unit) state
  let flux := Internal.rusanovProfile p.arithmetic legacyBurgers coordinates Scalar.half
  transfers (m := m) flux (fun _ _ tag _ => nomatch tag) 0 traces

/-- Materialize the same ordered transfers that the selected Burgers face profile uses. -/
def candidateFaces {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx : α) (u : Array α) : _root_.Vector α u.size :=
  _root_.Vector.ofFn (profileFace (profile method epsilon dx u.size) fun i => u[i])

private def profileAdvance {α : Type} [Scalar α] {n : Nat} (p : FaceProfile α n)
    (dt : α) (state face : Fin n → α) : Fin n → α :=
  let residual := Periodic1D.gather (legacyBurgers (α := α)).sub face
  let op := fvOperator (m := Periodic1D.mesh p.width p.unit) legacyBurgers p.unit (fun _ _ => residual)
  Internal.advanceProfile (m := Periodic1D.mesh p.width p.unit) p.arithmetic legacyBurgers
    (scalarComponents α) op 0 dt state

private theorem profileAdvance_eq_step {α : Type} [Scalar α] {n : Nat}
    (p : FaceProfile α n) (h : p.arithmetic ≠ .canonical) (dt : α) (u : Fin n → α) :
    profileAdvance p dt u (profileFace p u) =
      Internal.periodicStep p.arithmetic p.width p.unit legacyBurgers (scalarComponents α)
        p.reconstruction p.stencil Scalar.half 0 dt u := by
  obtain ⟨arithmetic, width, unit, reconstruction, stencil⟩ := p
  cases arithmetic
  · exact False.elim (h rfl)
  all_goals
    simp only [profileAdvance, profileFace, Internal.periodicStep, Internal.periodicOperator,
      Internal.advanceProfile, advanceFV, fvOperator, Internal.fvResidualProfile, Internal.assemble]; rfl

/-- Use the shared advance action with the transfers already checked at this stage. -/
def candidateAdvance {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx dt : α) (u : Array α) (faces : _root_.Vector α u.size) : Array α :=
  Array.ofFn (profileAdvance (profile method epsilon dx u.size) dt (fun i => u[i]) faces.get)

theorem candidateAdvance_eq_shared {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx dt : α) (u : Array α) :
    candidateAdvance method epsilon dx dt u (candidateFaces method epsilon dx u) =
      method.forward epsilon dx dt u.size u := by
  have lookup : (candidateFaces method epsilon dx u).get =
      profileFace (profile method epsilon dx u.size) (fun i => u[i]) := by
    funext i
    change (_root_.Vector.ofFn (profileFace (profile method epsilon dx u.size) fun j => u[j]))[i.val] = _
    rw [_root_.Vector.getElem_ofFn]
  rw [candidateAdvance, lookup, profileAdvance_eq_step]
  · cases method <;> rfl
  · cases method <;> simp [profile]

private theorem uniformWidthAt {α : Type} [Zero α] (dx : α) {n : Nat} (i : Fin n) :
    widthAt ((FV1D.MeshOption.uniform dx).toWidths n) i.val = dx := by
  have h : i.val < ((FV1D.MeshOption.uniform dx).toWidths n).size := by
    simp [FV1D.MeshOption.toWidths]
  rw [widthAt_of_lt _ h]
  simp [FV1D.MeshOption.toWidths]

theorem candidateAdvance_size {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx dt : α) (u : Array α) (faces : _root_.Vector α u.size) :
    (candidateAdvance method epsilon dx dt u faces).size = u.size := Array.size_ofFn

theorem candidateAdvance_real (method : Method) (epsilon dx dt : ℝ) (u : Array ℝ)
    (faces : _root_.Vector ℝ u.size) (i : Fin u.size) :
    (candidateAdvance method epsilon dx dt u faces)[i.val]'(by
      rw [candidateAdvance_size]; exact i.isLt) =
    u[i] - (dt / dx) * (faces.get i - faces.get (prevIdx i)) := by
  simp only [candidateAdvance, Array.getElem_ofFn]
  cases method <;> simp only [profile, profileAdvance, Internal.advanceProfile, advanceFV,
    fvOperator, Periodic1D.gather_apply]

  · change u[i] + dt * (-(faces.get i - faces.get (prevIdx i)) / dx) = _
    ring
  · change u[i] - (dt / widthAt ((FV1D.MeshOption.uniform dx).toWidths u.size) i.val) *
        (faces.get i - faces.get (prevIdx i)) = _
    rw [uniformWidthAt dx i]

theorem candidateAdvance_rat (method : Method) (epsilon dx dt : ℚ) (u : Array ℚ)
    (faces : _root_.Vector ℚ u.size) (i : Fin u.size) :
    (candidateAdvance method epsilon dx dt u faces)[i.val]'(by
      rw [candidateAdvance_size]; exact i.isLt) =
    u[i] - (dt / dx) * (faces.get i - faces.get (prevIdx i)) := by
  simp only [candidateAdvance, Array.getElem_ofFn]
  cases method <;> simp only [profile, profileAdvance, Internal.advanceProfile, advanceFV,
    fvOperator, Periodic1D.gather_apply]

  · change u[i] + dt * (-(faces.get i - faces.get (prevIdx i)) / dx) = _
    ring
  · change u[i] - (dt / widthAt ((FV1D.MeshOption.uniform dx).toWidths u.size) i.val) *
        (faces.get i - faces.get (prevIdx i)) = _
    rw [uniformWidthAt dx i]

end CFDLean.Exec.FV.Contracts.Entropy

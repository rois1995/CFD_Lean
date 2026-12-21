import CFDLean.Exec.FV.Contracts.EulerFace.NativeCheck
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerSSPEntropy

/-! Exact incidence evidence connects the rational replay update to the real cell inequality. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open FV Mesh2D Multidimensional
open scoped BigOperators

structure VerifiedReferenceFace where
  data : FaceData
  evidence : FaceEvidence
  checked : (checkReferenceFace data).result = .ok evidence

structure CellIncidence where
  face : VerifiedReferenceFace
  length : ℚ
  reversed : Bool

def CellIncidence.outward (i : CellIncidence) : FaceData :=
  let d := i.face.data
  if i.reversed then { d with normal := (-d.normal.1, -d.normal.2), left := d.right, right := d.left }
  else d

private theorem state_zero {α : Type} (a b c d : α) : Mesh2D.Euler.state a b c d 0 = a := rfl
private theorem state_one {α : Type} (a b c d : α) : Mesh2D.Euler.state a b c d 1 = b := rfl
private theorem state_two {α : Type} (a b c d : α) : Mesh2D.Euler.state a b c d 2 = c := rfl
private theorem state_three {α : Type} (a b c d : α) : Mesh2D.Euler.state a b c d 3 = d := rfl

private theorem physical_linear (g : ℝ) (n : Area ℝ) (u : RealState) :
    Mesh2D.Euler.physical g n u =
      n.1 • Mesh2D.Euler.physical g (1, 0) u + n.2 • Mesh2D.Euler.physical g (0, 1) u := by
  funext k
  fin_cases k <;>
    simp [Mesh2D.Euler.physical, Mesh2D.Euler.normalMomentum, state_zero, state_one, state_two, state_three, smul_eq_mul] <;> ring

private theorem entropyFlux_linear (g : ℝ) (n : Area ℝ) (u : RealState) :
    eulerEntropyFlux g n u = n.1 * eulerEntropyFlux g (1, 0) u + n.2 * eulerEntropyFlux g (0, 1) u := by
  simp [eulerEntropyFlux, Mesh2D.Euler.normalMomentum]
  ring

private theorem CellIncidence.sound (i : CellIncidence) :
    let d := i.outward
    RusanovFaceEntropy (Blocks.euler2DDomain d.gamma) (physicalEulerEntropy d.gamma)
      (Mesh2D.Euler.physical d.gamma (castArea d.normal))
      (eulerEntropyFlux d.gamma (castArea d.normal)) d.speed (castState d.left) (castState d.right) := by
  have h := (checkReferenceFace_sound i.face.data i.face.checked).1
  cases hrev : i.reversed
  · simpa [CellIncidence.outward, hrev] using h
  · have physical : Mesh2D.Euler.physical (i.face.data.gamma : ℝ)
        (castArea (-i.face.data.normal.1, -i.face.data.normal.2)) =
        fun u => -Mesh2D.Euler.physical (i.face.data.gamma : ℝ) (castArea i.face.data.normal) u := by
      funext u k
      rw [physical_linear _ (castArea (-i.face.data.normal.1, -i.face.data.normal.2)) u,
        physical_linear _ (castArea i.face.data.normal) u]
      simp only [castArea, Rat.cast_neg, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have entropy : eulerEntropyFlux (i.face.data.gamma : ℝ)
        (castArea (-i.face.data.normal.1, -i.face.data.normal.2)) =
        fun u => -eulerEntropyFlux (i.face.data.gamma : ℝ) (castArea i.face.data.normal) u := by
      funext u
      rw [entropyFlux_linear _ (castArea (-i.face.data.normal.1, -i.face.data.normal.2)) u,
        entropyFlux_linear _ (castArea i.face.data.normal) u]
      simp only [castArea, Rat.cast_neg]
      ring
    simpa [CellIncidence.outward, hrev, physical, entropy] using rusanovFaceEntropy_reverse h

noncomputable def incidenceFaces (g : ℚ) (incidences : Array CellIncidence) :
    EulerCellFaces (Fin incidences.size) 4 where
  length i := incidences[i].length
  rate i := incidences[i].outward.speed
  neighbor i := castState incidences[i].outward.right
  physical i := Mesh2D.Euler.physical g (castArea incidences[i].outward.normal)
  normalFlux i := eulerEntropyFlux g (castArea incidences[i].outward.normal)

def rationalTransfer (g : ℚ) (face : FaceData) : Mesh2D.Euler.State ℚ :=
  let model := Mesh2D.Euler.model (0 : Mesh2D.Euler.State ℚ) g abs (fun _ => 0) max
    (fun _ => True) (fun _ => true)
  let fixed := { model with speed := fun _ _ _ => face.speed }
  rusanov fixed (1/2) face.normal face.left face.right

/-- Casting a rational physical transfer preserves its Euler components. -/
theorem physical_cast (g : ℚ) (a : Area ℚ) (u : Mesh2D.Euler.State ℚ) (k : Fin 4) :
    ((Mesh2D.Euler.physical g a u k : ℚ) : ℝ) = Mesh2D.Euler.physical (g : ℝ) (castArea a) (castState u) k := by
  fin_cases k <;> simp [Mesh2D.Euler.physical, state_zero, state_one, state_two, state_three,
    Mesh2D.Euler.normalMomentum, Mesh2D.Euler.pressure, castArea, castState]

theorem transfer_cast (g : ℚ) (d : FaceData) (k : Fin 4) :
    (rationalTransfer g d k : ℝ) = rusanovTransfer (Mesh2D.Euler.physical g (castArea d.normal))
      d.speed (castState d.left) (castState d.right) k := by
  change ((1/2 * (Mesh2D.Euler.physical g d.normal d.left k + Mesh2D.Euler.physical g d.normal d.right k) -
    d.speed * (1/2) * (d.right k - d.left k) : ℚ) : ℝ) = _
  simp [physical_cast, rusanovTransfer, castState, smul_eq_mul]
  ring

noncomputable def incidenceLoss (g factor : ℚ) (incidences : Array CellIncidence) (u : Mesh2D.Euler.State ℚ) : ℝ :=
  let faces := incidenceFaces g incidences
  (factor : ℝ) * ∑ i, faces.length i *
    rusanovEntropyFlux (physicalEulerEntropy g) (faces.normalFlux i) (faces.rate i)
      (castState u) (faces.neighbor i)

/-- All checks are rational; the physical entropy bound follows by the existing real cell theorem. -/
def cellCheck (g factor cfl : ℚ) (incidences : Array CellIncidence)
    (u v : Mesh2D.Euler.State ℚ) : Prop :=
  1 < g ∧ 0 ≤ factor ∧ cfl ≤ 1/2 ∧
  (∀ i : Fin incidences.size, let e := incidences[i]; let d := e.outward
    0 < e.length ∧ 0 < d.speed ∧ d.gamma = g ∧ ∀ k, d.left k = u k) ∧
  (∑ i : Fin incidences.size, factor * incidences[i].length * incidences[i].outward.speed) = 2*cfl ∧
  (∑ i : Fin incidences.size, incidences[i].length * incidences[i].outward.normal.1) = 0 ∧
  (∑ i : Fin incidences.size, incidences[i].length * incidences[i].outward.normal.2) = 0 ∧
  ∀ k, v k = u k - factor * ∑ i : Fin incidences.size,
    incidences[i].length * rationalTransfer g incidences[i].outward k

instance (g factor cfl : ℚ) (is : Array CellIncidence) (u v : Mesh2D.Euler.State ℚ) :
    Decidable (cellCheck g factor cfl is u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem cellCheck_sound {g factor cfl : ℚ} {is : Array CellIncidence}
    {u v : Mesh2D.Euler.State ℚ} (h : cellCheck g factor cfl is u v)
    (initial : castState u ∈ Blocks.euler2DDomain (g : ℝ)) :
    castState v ∈ Blocks.euler2DDomain (g : ℝ) ∧
      physicalEulerEntropy g (castState v) ≤ physicalEulerEntropy g (castState u) - incidenceLoss g factor is u := by
  obtain ⟨hg, ht, cap, pair, weight, x, y, update⟩ := h
  let faces := incidenceFaces g is
  have x' : (∑ i : Fin is.size, (is[i].length : ℝ) * (is[i].outward.normal.1 : ℝ)) = 0 := by exact_mod_cast x
  have y' : (∑ i : Fin is.size, (is[i].length : ℝ) * (is[i].outward.normal.2 : ℝ)) = 0 := by exact_mod_cast y
  have paired (i : Fin is.size) : is[i].outward.left = u := funext (pair i).2.2.2
  have source (i : Fin is.size) : is[i].outward.gamma = g := (pair i).2.2.1
  have closed : ∑ i, faces.length i • faces.physical i (castState u) = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceFaces, faces, Pi.zero_apply]
    calc
      _ = ∑ i : Fin is.size, (is[i].length : ℝ) *
          ((is[i].outward.normal.1 : ℝ) * Mesh2D.Euler.physical (g : ℝ) (1, 0) (castState u) k +
            (is[i].outward.normal.2 : ℝ) * Mesh2D.Euler.physical (g : ℝ) (0, 1) (castState u) k) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [physical_linear _ (castArea is[i].outward.normal)]
        rfl
      _ = 0 := by
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, x', y', zero_mul, add_zero]
  have entClosed : ∑ i, faces.length i * faces.normalFlux i (castState u) = 0 := by
    simp only [incidenceFaces, faces]
    calc
      _ = ∑ i : Fin is.size, (is[i].length : ℝ) *
          ((is[i].outward.normal.1 : ℝ) * eulerEntropyFlux g (1, 0) (castState u) +
            (is[i].outward.normal.2 : ℝ) * eulerEntropyFlux g (0, 1) (castState u)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [entropyFlux_linear _ (castArea is[i].outward.normal)]
        rfl
      _ = 0 := by
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, x', y', zero_mul, add_zero]
  have faceOk (i : Fin is.size) : RusanovFaceEntropy (Blocks.euler2DDomain (g : ℝ)) (physicalEulerEntropy g)
      (faces.physical i) (faces.normalFlux i) (faces.rate i) (castState u) (faces.neighbor i) := by
    have valid := (is[i]).sound
    dsimp only at valid
    rwa [source i, paired i] at valid
  have occupied : (∑ i, faces.weight factor i) ≤ 1 := by
    have bound : (∑ i : Fin is.size, factor * is[i].length * is[i].outward.speed) ≤ 1 := by
      rw [weight]
      linarith
    change (∑ i : Fin is.size, (factor : ℝ) * (is[i].length : ℝ) * (is[i].outward.speed : ℝ)) ≤ 1
    exact_mod_cast bound
  have exactOutput : faces.advance factor (castState u) = castState v := by
    funext k
    have raw := congrArg (fun z : ℚ => (z : ℝ)) (update k)
    push_cast at raw
    simp only [EulerCellFaces.advance, faces, incidenceFaces, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    change _ = (v k : ℝ)
    rw [raw]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [transfer_cast, paired i]
  have result := faces.advance_entropy factor _ (physicalEulerEntropy_convex (by exact_mod_cast hg)) initial
    (by exact_mod_cast ht) (fun i => by change 0 ≤ (is[i].length : ℝ); exact_mod_cast (pair i).1.le)
    (fun i => by change 0 < (is[i].outward.speed : ℝ); exact_mod_cast (pair i).2.1) occupied closed entClosed faceOk
  rw [exactOutput] at result
  exact result

end CFDLean.Exec.FV.Contracts.EulerFace

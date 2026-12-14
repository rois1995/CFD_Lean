import CFDLean.Exec.FV.Contracts.Blocks.Instances.Fluxes
import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.RealScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scalar HLL for Burgers with an additive projection of the oriented area. -/

namespace CFDLean.Exec.FV.Contracts.Blocks

def hllLeft (normal L R : ℝ) : ℝ := min 0 (min (normal * L) (normal * R))

def hllRight (normal L R : ℝ) : ℝ := max 0 (max (normal * L) (normal * R))

-- This formula is shared with the exact-rational counterexample to its sign premises.
private def hllFormula {α : Type} [Add α] [Sub α] [Mul α] [Div α]
    (fL fR L R left right : α) : α :=
  (right * fL - left * fR + left * right * (R - L)) / (right - left)

noncomputable section

variable {A : Type} [AddCommGroup A] (projection : A →+ ℝ)

def burgersHLL : NumericalTransfer A ℝ := fun a L R =>
  let normal := projection a
  let left := hllLeft normal L R
  let right := hllRight normal L R
  if left = right then 0 else
    hllFormula (normal * Scalar.burgersFlux L) (normal * Scalar.burgersFlux R) L R left right

def burgersHLLRate (a : A) (L R : ℝ) : ℝ :=
  max (-hllLeft (projection a) L R) (hllRight (projection a) L R)

def lineBurgersProjection : ℝ →+ ℝ := AddMonoidHom.id ℝ

def diagonalBurgersProjection : Mesh2D.Area ℝ →+ ℝ where
  toFun a := a.1 + a.2
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring

private theorem hll_left_nonpos (normal L R : ℝ) : hllLeft normal L R ≤ 0 := min_le_left _ _

private theorem hll_right_nonneg (normal L R : ℝ) : 0 ≤ hllRight normal L R := le_max_left _ _

private theorem hll_left_bounds (normal L R : ℝ) :
    hllLeft normal L R ≤ normal * L ∧ hllLeft normal L R ≤ normal * R :=
  ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem hll_right_bounds (normal L R : ℝ) :
    normal * L ≤ hllRight normal L R ∧ normal * R ≤ hllRight normal L R :=
  ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

theorem burgersHLL_waveBounds (normal L R u : ℝ) (hu : u ∈ Set.Icc (min L R) (max L R)) :
    hllLeft normal L R ≤ normal * u ∧ normal * u ≤ hllRight normal L R := by
  have onEndpoint (x : ℝ) (hx : x = L ∨ x = R) :
      hllLeft normal L R ≤ normal * x ∧ normal * x ≤ hllRight normal L R := by
    rcases hx with rfl | rfl
    · exact ⟨(hll_left_bounds _ _ _).1, (hll_right_bounds _ _ _).1⟩
    · exact ⟨(hll_left_bounds _ _ _).2, (hll_right_bounds _ _ _).2⟩
  have lower := onEndpoint (min L R) (min_choice _ _)
  have upper := onEndpoint (max L R) (max_choice _ _)
  by_cases h : 0 ≤ normal
  · exact ⟨lower.1.trans (mul_le_mul_of_nonneg_left hu.1 h),
      (mul_le_mul_of_nonneg_left hu.2 h).trans upper.2⟩
  · have hn := le_of_not_ge h
    exact ⟨upper.1.trans (mul_le_mul_of_nonpos_left hu.2 hn),
      (mul_le_mul_of_nonpos_left hu.1 hn).trans lower.2⟩

private def hllMiddle (fL fR L R left right : ℝ) : ℝ :=
  (right * R - left * L - (fR - fL)) / (right - left)

private theorem hllMiddle_mem {lo hi normal L R : ℝ}
    (hL : L ∈ Set.Icc lo hi) (hR : R ∈ Set.Icc lo hi)
    (separated : hllLeft normal L R < hllRight normal L R) :
    hllMiddle (normal * Scalar.burgersFlux L) (normal * Scalar.burgersFlux R) L R
      (hllLeft normal L R) (hllRight normal L R) ∈ Set.Icc lo hi := by
  let left := hllLeft normal L R
  let right := hllRight normal L R
  let secant := normal * (L + R) / 2
  have hl := hll_left_bounds normal L R
  have hr := hll_right_bounds normal L R
  have leftSecant : left ≤ secant := by dsimp only [secant, left]; linarith [hl.1, hl.2]
  have rightSecant : secant ≤ right := by dsimp only [secant, right]; linarith [hr.1, hr.2]
  have sep : 0 < right - left := sub_pos.mpr separated
  have fluxDiff : normal * Scalar.burgersFlux R - normal * Scalar.burgersFlux L = secant * (R - L) := by
    change normal * (R * R / 2) - normal * (L * L / 2) = _
    dsimp only [secant]
    ring
  have formula : hllMiddle (normal * Scalar.burgersFlux L) (normal * Scalar.burgersFlux R) L R left right =
      (secant - left) / (right - left) * L + (right - secant) / (right - left) * R := by
    unfold hllMiddle
    rw [fluxDiff]
    field_simp [sep.ne']
    ring
  rw [formula]
  have balance : (secant - left) / (right - left) + (right - secant) / (right - left) = 1 := by
    rw [← add_div, show secant - left + (right - secant) = right - left by ring, div_self sep.ne']
  exact convex_Icc lo hi hL hR
    (div_nonneg (sub_nonneg.mpr leftSecant) sep.le)
    (div_nonneg (sub_nonneg.mpr rightSecant) sep.le) balance

private theorem hllFormula_faces (fL fR L R left right : ℝ) (separated : left < right) :
    hllFormula fL fR L R left right = fL + (-left) * (L - hllMiddle fL fR L R left right) ∧
    hllFormula fL fR L R left right = fR - right * (R - hllMiddle fL fR L R left right) := by
  have sep : right - left ≠ 0 := sub_ne_zero.mpr separated.ne'
  constructor <;> unfold hllFormula hllMiddle <;> field_simp [sep] <;> ring

theorem burgersHLL_fluxContract (model : Model ℝ A ℝ)
    (physical : ∀ a u, model.flux a u = projection a * Scalar.burgersFlux u) (lo hi : ℝ) :
    FluxContract model (Set.Icc lo hi) (burgersHLL projection) (burgersHLLRate projection) 1 := by
  have rate (a : A) (L R : ℝ) : 0 ≤ burgersHLLRate projection a L R :=
    (hll_right_nonneg _ _ _).trans (le_max_right _ _)
  have zeroFlux (normal L R : ℝ) (same : hllLeft normal L R = hllRight normal L R) :
      normal * Scalar.burgersFlux L = 0 ∧ normal * Scalar.burgersFlux R = 0 := by
    have left := hll_left_nonpos normal L R
    have right := hll_right_nonneg normal L R
    have lower := hll_left_bounds normal L R
    have upper := hll_right_bounds normal L R
    have hL : normal * L = 0 := by linarith [lower.1, upper.1]
    have hR : normal * R = 0 := by linarith [lower.2, upper.2]
    have vanish (u : ℝ) (hu : normal * u = 0) : normal * Scalar.burgersFlux u = 0 := by
      calc
        _ = (normal * u) * u / 2 := by change normal * (u * u / 2) = _; ring
        _ = 0 := by simp [hu]
    exact ⟨vanish L hL, vanish R hR⟩
  have casesAt (a : A) (L R : ℝ) :
      hllLeft (projection a) L R = hllRight (projection a) L R ∨
      hllLeft (projection a) L R < hllRight (projection a) L R :=
    ((hll_left_nonpos _ _ _).trans (hll_right_nonneg _ _ _)).eq_or_lt
  refine ⟨fun a {L R} _ _ => rate a L R, ?_, ?_⟩
  · intro a L R hL hR
    rcases casesAt a L R with same | separated
    · refine ⟨0, ⟨le_rfl, rate a L R⟩, L, hL, ?_⟩
      simp [burgersHLL, same, physical, (zeroFlux _ _ _ same).1]
    · refine ⟨-hllLeft (projection a) L R, ⟨neg_nonneg.mpr (hll_left_nonpos _ _ _), le_max_left _ _⟩,
        _, hllMiddle_mem hL hR separated, ?_⟩
      simp only [burgersHLL, ite_eq_right separated.ne, smul_eq_mul, one_mul, physical]
      exact (hllFormula_faces _ _ _ _ _ _ separated).1
  · intro a L R hL hR
    rcases casesAt a L R with same | separated
    · refine ⟨0, ⟨le_rfl, rate a L R⟩, R, hR, ?_⟩
      simp [burgersHLL, same, physical, (zeroFlux _ _ _ same).2]
    · refine ⟨hllRight (projection a) L R, ⟨hll_right_nonneg _ _ _, le_max_right _ _⟩,
        _, hllMiddle_mem hL hR separated, ?_⟩
      simp only [burgersHLL, ite_eq_right separated.ne, smul_eq_mul, one_mul, physical]
      exact (hllFormula_faces _ _ _ _ _ _ separated).2

/-- Control (g) compares the actual real transfers on an asymmetric face. -/
theorem burgersHLL_asymmetric :
    burgersHLL lineBurgersProjection 1 1 2 = 1/2 ∧
      rusanov (Instances.burgers (α := ℝ)) (1/2) 1 1 2 = 1/4 := by
  constructor
  · norm_num [burgersHLL, lineBurgersProjection, hllLeft, hllRight, hllFormula, Scalar.burgersFlux]
    change (2 : ℝ)⁻¹ = 1/2
    norm_num
  · rw [rusanov_eq_real _ ⟨rfl, rfl, rfl, rfl⟩]
    norm_num [Instances.burgers, Scalar.burgersFlux, smul_eq_mul]
    change (1/2 : ℝ) * ((2 : ℝ)⁻¹ + 4/2) - |(1 : ℝ)| * max |(1 : ℝ)| |(2 : ℝ)| * (1/2) = 1/4
    norm_num

end

section InvalidSignalControl

private local instance : Scalar Rat where
  abs x := max x (-x)
  max := max
  two := 2
  half := 1 / 2
  third := 1 / 3
  twoThirds := 2 / 3
  quarter := 1 / 4
  threeQuarters := 3 / 4

private def invalidSignalStep : Array Rat :=
  let width : Fin 3 → Rat := fun _ => 1
  let initial : _root_.Vector Rat 3 := #v[2, 2, 1]
  let invalidTransfer : NumericalTransfer Rat Rat := fun a L R =>
    hllFormula (a * Scalar.burgersFlux L) (a * Scalar.burgersFlux R) L R 1 2
  (Periodic1D.advancePeriodic width 1 Instances.burgers (scalarComponents Rat) firstOrder
    (fun c => #[c]) invalidTransfer 0 (1/8) initial.get).toArray

-- Control (d) deliberately uses the two-wave formula with a positive left speed.
#guard invalidSignalStep == #[15/8, 33/16, 17/16]

end InvalidSignalControl

end CFDLean.Exec.FV.Contracts.Blocks

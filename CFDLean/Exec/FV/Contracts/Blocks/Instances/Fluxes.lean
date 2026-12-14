import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.FV.Contracts.Burgers
import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.Periodic2DCompatibility

/-! The shared flux contract for the existing Rusanov and signed upwind blocks. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open Mesh2D (Area)
open Mesh2D.PeriodicMUSCL (dotPair)

variable {A S : Type} [AddCommGroup S] [Module ℝ S]

private def atArea (model : Model ℝ A S) (a : A) : Model ℝ ℝ S :=
  { model with flux := fun _ => model.flux a, speed := fun _ => model.speed a }

/-- The existing Rusanov bar state evaluated at one area of an arbitrary area type. -/
def faceBar (model : Model ℝ A S) (a : A) (L R : S) : S :=
  barState (atArea model a) 1 L R

theorem rusanov_eq_real (model : Model ℝ A S) (ops : StateOps model) (a : A) (L R : S) :
    rusanov model (1/2) a L R =
      (1/2 : ℝ) • (model.flux a L + model.flux a R) -
        (model.speed a L R * (1/2)) • (R - L) :=
  rusanov_eq (atArea model a) ⟨ops.zero, ops.add, ops.sub, ops.scale⟩ 1 L R

theorem rusanov_fluxContract (model : Model ℝ A S) (ops : StateOps model) (K : Set S)
    (rate : ∀ a {L R}, L ∈ K → R ∈ K → 0 ≤ model.speed a L R)
    (compatible : ∀ a {L R}, L ∈ K → R ∈ K → model.speed a L R = 0 →
      model.flux a L = model.flux a R)
    (bar : ∀ a {L R}, L ∈ K → R ∈ K → 0 < model.speed a L R → faceBar model a L R ∈ K) :
    FluxContract model K (rusanov model (1/2)) model.speed 1 := by
  have bars (a : A) {L R : S} (hL : L ∈ K) (hR : R ∈ K) : faceBar model a L R ∈ K := by
    rcases (rate a hL hR).eq_or_lt with hz | hp
    · simpa [faceBar, barState, atArea, hz.symm] using hL
    · exact bar a hL hR hp
  have identities (a : A) {L R : S} (hL : L ∈ K) (hR : R ∈ K) :
      rusanov model (1/2) a L R =
        model.flux a L + model.speed a L R • (L - faceBar model a L R) ∧
      rusanov model (1/2) a L R =
        model.flux a R - model.speed a L R • (R - faceBar model a L R) :=
    rusanov_face (atArea model a) ⟨ops.zero, ops.add, ops.sub, ops.scale⟩ 1 L R (compatible a hL hR)
  refine ⟨rate, ?_, ?_⟩
  · intro a L R hL hR
    exact ⟨_, ⟨rate a hL hR, le_rfl⟩, _, bars a hL hR, by simpa only [one_smul] using (identities a hL hR).1⟩
  · intro a L R hL hR
    exact ⟨_, ⟨rate a hL hR, le_rfl⟩, _, bars a hL hR, by simpa only [one_smul] using (identities a hL hR).2⟩

theorem signed_upwind_fluxContract (model : Model ℝ A ℝ) (normal : A → ℝ)
    (flux : ∀ a u, model.flux a u = normal a * u) (K : Set ℝ) :
    FluxContract model K (upwind normal) (fun a _ _ => |normal a|) 1 := by
  refine ⟨fun a {_ _} _ _ => abs_nonneg (normal a), ?_, ?_⟩
  · intro a L R hL hR
    by_cases h : 0 ≤ normal a
    · exact ⟨0, ⟨le_rfl, abs_nonneg _⟩, L, hL, by simp [upwind, h, flux]⟩
    · have hn := le_of_lt (lt_of_not_ge h)
      refine ⟨-normal a, ⟨neg_nonneg.mpr hn, by rw [abs_of_nonpos hn]⟩, R, hR, ?_⟩
      simp [upwind, h, flux, smul_eq_mul]
      ring
  · intro a L R hL hR
    by_cases h : 0 ≤ normal a
    · refine ⟨normal a, ⟨h, le_abs_self _⟩, L, hL, ?_⟩
      simp [upwind, h, flux, smul_eq_mul]
      ring
    · exact ⟨0, ⟨le_rfl, abs_nonneg _⟩, R, hR, by simp [upwind, h, flux]⟩

theorem advection_modelContract (velocity : ℝ) {K : Set ℝ} (convex : Convex ℝ K) :
    ModelContract (Instances.advection velocity) K := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, convex, ?_⟩
  intro a b u
  change (velocity * (a + b)) * u = (velocity * a) * u + (velocity * b) * u
  ring

theorem advection2D_modelContract (velocity : Area ℝ) {K : Set ℝ} (convex : Convex ℝ K) :
    ModelContract (Periodic2D.advectionModel velocity) K := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, convex, ?_⟩
  intro a b u
  change dotPair velocity (a + b) * u = dotPair velocity a * u + dotPair velocity b * u
  simp only [dotPair, Prod.fst_add, Prod.snd_add]
  ring

theorem advection_fluxContract (velocity : ℝ) (K : Set ℝ) :
    FluxContract (Instances.advection velocity) K (upwind (velocity * ·))
      (fun a _ _ => |velocity * a|) 1 :=
  signed_upwind_fluxContract _ _ (fun _ _ => rfl) K

theorem advection2D_fluxContract (velocity : Area ℝ) (K : Set ℝ) :
    FluxContract (Periodic2D.advectionModel velocity) K (upwind (dotPair velocity))
      (fun a _ _ => |dotPair velocity a|) 1 :=
  signed_upwind_fluxContract _ _ (fun _ _ => rfl) K

theorem burgers_modelContract (lo hi : ℝ) :
    ModelContract (Instances.burgers (α := ℝ)) (Set.Icc lo hi) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, convex_Icc lo hi, ?_⟩
  intro a b u
  change (a + b) * Scalar.burgersFlux u = a * Scalar.burgersFlux u + b * Scalar.burgersFlux u
  exact add_mul _ _ _

theorem burgers2D_modelContract (lo hi : ℝ) :
    ModelContract (Instances.burgersDiagonal (α := ℝ)) (Set.Icc lo hi) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, convex_Icc lo hi, ?_⟩
  intro a b u
  change ((a + b).1 + (a + b).2) * Scalar.burgersFlux u =
    (a.1 + a.2) * Scalar.burgersFlux u + (b.1 + b.2) * Scalar.burgersFlux u
  simp only [Prod.fst_add, Prod.snd_add]
  ring

private theorem burgers_zeroFlux (a L R : ℝ) (h : (Instances.burgers (α := ℝ)).speed a L R = 0) :
    (Instances.burgers (α := ℝ)).flux a L = Instances.burgers.flux a R := by
  change |a| * max |L| |R| = 0 at h
  rcases mul_eq_zero.mp h with ha | hs
  · rw [abs_eq_zero.mp ha]
    change 0 * Scalar.burgersFlux L = 0 * Scalar.burgersFlux R
    simp
  · have hL := abs_nonpos_iff.mp (hs ▸ le_max_left |L| |R|)
    have hR := abs_nonpos_iff.mp (hs ▸ le_max_right |L| |R|)
    rw [hL, hR]

private theorem burgers_faceBar_mem {lo hi L R : ℝ} (a : ℝ)
    (hL : L ∈ Set.Icc lo hi) (hR : R ∈ Set.Icc lo hi)
    (hp : 0 < (Instances.burgers (α := ℝ)).speed a L R) :
    faceBar Instances.burgers a L R ∈ Set.Icc lo hi := by
  let s := max |L| |R|
  change 0 < |a| * s at hp
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hp
  have hs : 0 < s := pos_of_mul_pos_right hp (abs_nonneg _)
  have positive (x y : ℝ) (h : max |x| |y| = s) :
      0 < (Instances.burgers (α := ℝ)).speed 1 x y := by
    change 0 < |(1 : ℝ)| * max |x| |y|
    simpa only [abs_one, one_mul, h] using hs
  have reference (x y : ℝ) (h : max |x| |y| = s) :
      barState Instances.burgers 1 x y = (x+y)/2 - (Scalar.burgersFlux y - Scalar.burgersFlux x)/(2*s) := by
    have hp' := positive x y h
    simp only [barState, ite_eq_right hp'.ne', smul_eq_mul]
    change (1/2 : ℝ) * (x+y) - (1/(2*(|(1 : ℝ)| * max |x| |y|))) *
      (1 * Scalar.burgersFlux y - 1 * Scalar.burgersFlux x) = _
    rw [abs_one, h, one_mul, one_mul, one_mul]
    ring
  have formula : faceBar Instances.burgers a L R = (L+R)/2 -
      (a * Scalar.burgersFlux R - a * Scalar.burgersFlux L)/(2*(|a| * s)) := by
    have nonzero : (atArea (Instances.burgers (α := ℝ)) a).speed 1 L R ≠ 0 := hp.ne'
    dsimp only [faceBar, barState]
    rw [ite_eq_right nonzero]
    change (1/2 : ℝ) * (L+R) - 1 / (2*(|a| * s)) *
      (a * Scalar.burgersFlux R - a * Scalar.burgersFlux L) = _
    ring
  rcases ha.lt_or_gt with hn | hp'
  · have swap : max |R| |L| = s := max_comm _ _
    have eq : faceBar Instances.burgers a L R = barState Instances.burgers 1 R L := by
      rw [formula, reference R L swap, abs_of_neg hn]
      field_simp [ha, hs.ne']
      ring
    rw [eq]
    exact burgers_bar_mem hR hL (positive R L swap)
  · have eq : faceBar Instances.burgers a L R = barState Instances.burgers 1 L R := by
      rw [formula, reference L R rfl, abs_of_pos hp']
      field_simp [ha, hs.ne']
    rw [eq]
    exact burgers_bar_mem hL hR (positive L R rfl)

theorem burgers_fluxContract (lo hi : ℝ) :
    FluxContract (Instances.burgers (α := ℝ)) (Set.Icc lo hi)
      (rusanov Instances.burgers (1/2)) (Instances.burgers (α := ℝ)).speed 1 := by
  refine rusanov_fluxContract _ ⟨rfl, rfl, rfl, rfl⟩ _ ?_ ?_ ?_
  · intro a L R _ _
    change 0 ≤ |a| * max |L| |R|
    exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  · intro a L R _ _
    exact burgers_zeroFlux a L R
  · intro a L R hL hR
    exact burgers_faceBar_mem a hL hR

theorem burgers2D_fluxContract (lo hi : ℝ) :
    FluxContract (Instances.burgersDiagonal (α := ℝ)) (Set.Icc lo hi)
      (Instances.burgersDiagonalTransfer (α := ℝ)) (Instances.burgersDiagonal (α := ℝ)).speed 1 := by
  have transfer : Instances.burgersDiagonalTransfer =
      rusanov (Instances.burgersDiagonal (α := ℝ)) (1/2) := by
    funext a L R
    rw [Instances.burgersDiagonalTransfer_apply, rusanov_eq_real _ ⟨rfl, rfl, rfl, rfl⟩]
    change (a.1 + a.2) * ((Scalar.burgersFlux L + Scalar.burgersFlux R) / 2) -
      (|(a.1+a.2)| * max |L| |R| / 2) * (R - L) =
      (1/2 : ℝ) * ((a.1+a.2) * Scalar.burgersFlux L + (a.1+a.2) * Scalar.burgersFlux R) -
      (|(a.1+a.2)| * max |L| |R| * (1/2)) * (R - L)
    ring
  rw [transfer]
  refine rusanov_fluxContract _ ⟨rfl, rfl, rfl, rfl⟩ _ ?_ ?_ ?_
  · intro a L R _ _
    change 0 ≤ |(a.1 + a.2)| * max |L| |R|
    exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  · intro a L R _ _
    exact burgers_zeroFlux (a.1+a.2) L R
  · intro a L R hL hR
    exact burgers_faceBar_mem (a.1+a.2) hL hR

end CFDLean.Exec.FV.Contracts.Blocks

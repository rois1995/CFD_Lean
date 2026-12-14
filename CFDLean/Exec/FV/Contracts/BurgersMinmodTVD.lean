import CFDLean.Exec.FV.SpatialCompatibility
import CFDLean.Exec.NonuniformTransfer

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic _root_.CFDLean.Scalar.FiniteVolume
open _root_.CFDLean.Exec.FV1D (samples)
open FV1D.Compatibility (uniformBurgersMUSCL gradedBurgersMUSCL)
variable {n : ℕ} [NeZero n]

theorem graded_muscl_profile (L : Limiter) (dt : ℝ) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i (hi : i < w.size), 0 < w[i]) (U : ZMod n → ℝ) :
    gradedBurgersMUSCL (limiterSlope L) dt w (samples U) =
      samples (Burgers.Nonuniform.musclStep (meshOf w hw hp) dt L.slopeFn U) := by
  rw [← FV1D.Compatibility.nuLimiterEulerStepArray_eqGeneric]
  exact nuLimiterEulerStepArray_refines L w hw hp U dt _ rfl

theorem uniform_muscl_profile (L : Limiter) (dx dt : ℝ) (hdx : 0 < dx) (U : ZMod n → ℝ) :
    uniformBurgersMUSCL (limiterSlope L) dx dt (samples U) =
      samples (Burgers.Rusanov.musclEulerStep (zmodGrid n) dx dt L.slopeFn U) := by
  let w := Array.replicate n dx
  have hw : w.size = n := by simp [w]
  have constant (i : ℕ) (hi : i < w.size) : w[i] = dx := by simp [w]
  have hp (i : ℕ) (hi : i < w.size) : 0 < w[i] := by rwa [constant]
  have widths : (fun j : ZMod n => widthAt w j.val) = fun _ => dx := by
    funext j
    rw [widthAt_of_lt _ (by rw [hw]; exact j.val_lt), constant]
  have sameMesh : meshOf w hw hp = Mesh1D.uniform (zmodGrid n) dx hdx := by
    unfold meshOf Mesh1D.uniform
    congr
  rw [← FV1D.Compatibility.limiterEulerStepArray_eqGeneric,
    ← nuLimiterEulerStepArray_uniform dx dt w L hdx _ (hw.trans (FV1D.samples_size U).symm) constant,
    nuLimiterEulerStepArray_refines L w hw hp U dt _ rfl, sameMesh]
  exact congrArg samples (funext (Burgers.Nonuniform.musclStep_uniform _ dx hdx dt L.slopeFn U))

theorem uniform_muscl_stable (L : Limiter) (θ dx dt lo hi : ℝ) (law : SlopeBounded θ L.slopeFn)
    (hθ : θ ≤ 2) (hdx : 0 < dx) (hdt : 0 ≤ dt) (cfl : (4+2*θ)*(dt*max |lo| |hi|) ≤ dx)
    (U : ZMod n → ℝ) (old : EntriesBetween lo hi (samples U)) :
    let out := uniformBurgersMUSCL (limiterSlope L) dx dt (samples U)
    EntriesBetween lo hi out ∧ totalVariationArray out ≤ totalVariationArray (samples U) := by
  simp only [uniform_muscl_profile L dx dt hdx, entriesBetween_samples_iff, totalVariationArray_samples]
  have hu := (entriesBetween_samples_iff lo hi U).mp old
  exact ⟨Burgers.Rusanov.musclEulerStep_mem_bounded _ dx dt lo hi _ θ law hθ hdx hdt cfl U hu,
    Burgers.Rusanov.musclEulerStep_totalVariation_le_bounded _ dx dt lo hi _ θ law hθ hdx hdt cfl U hu⟩

theorem graded_muscl_stable (L : Limiter) (θ dt lo hi : ℝ) (law : SlopeBounded θ L.slopeFn)
    (w : Array ℝ) (hw : w.size = n) (hp : ∀ i (hi : i < w.size), 0 < w[i])
    (ratio : (meshOf w hw hp).MeshRatio θ) (hdt : 0 ≤ dt)
    (cfl : ∀ j, 8*dt*max |lo| |hi| ≤ (meshOf w hw hp).width j)
    (U : ZMod n → ℝ) (old : EntriesBetween lo hi (samples U)) :
    let out := gradedBurgersMUSCL (limiterSlope L) dt w (samples U)
    EntriesBetween lo hi out ∧ totalVariationArray out ≤ totalVariationArray (samples U) := by
  simp only [graded_muscl_profile L dt w hw hp, entriesBetween_samples_iff, totalVariationArray_samples]
  have hu := (entriesBetween_samples_iff lo hi U).mp old
  simpa only [Function.iterate_one, meshOf_grid] using
    Burgers.Nonuniform.musclStep_iterate_stable (meshOf w hw hp) dt lo hi L.slopeFn θ law ratio hdt cfl U hu 1

theorem uniform_minmod_stable (dx dt lo hi : ℝ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (cfl : 6*(dt*max |lo| |hi|) ≤ dx) (u : Array ℝ) (hs : u.size = n) (old : EntriesBetween lo hi u) :
    let out := uniformBurgersMUSCL Scalar.minmod dx dt u
    EntriesBetween lo hi out ∧ totalVariationArray out ≤ totalVariationArray u := by
  obtain ⟨U, rfl⟩ : ∃ U : ZMod n → ℝ, u = samples U := ⟨_, (FV1D.samples_entries u hs).symm⟩
  exact uniform_muscl_stable .minmod 1 dx dt lo hi slopeBounded_minmodFactor (by norm_num) hdx hdt
    (by norm_num; exact cfl) U old

theorem graded_minmod_stable (dt lo hi : ℝ) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i (hi : i < w.size), 0 < w[i]) (hdt : 0 ≤ dt)
    (cfl : ∀ j, 8*dt*max |lo| |hi| ≤ (meshOf w hw hp).width j)
    (u : Array ℝ) (hs : u.size = n) (old : EntriesBetween lo hi u) :
    let out := gradedBurgersMUSCL Scalar.minmod dt w u
    EntriesBetween lo hi out ∧ totalVariationArray out ≤ totalVariationArray u := by
  obtain ⟨U, rfl⟩ : ∃ U : ZMod n → ℝ, u = samples U := ⟨_, (FV1D.samples_entries u hs).symm⟩
  let m := meshOf w hw hp
  have ratio : m.MeshRatio 1 := by
    intro i
    rw [one_mul]
    exact max_le (le_add_of_nonneg_right (m.width_pos _).le) (le_add_of_nonneg_left (m.width_pos _).le)
  exact graded_muscl_stable .minmod 1 dt lo hi slopeBounded_minmodFactor w hw hp ratio hdt cfl U old

end CFDLean.Exec.FV.Contracts

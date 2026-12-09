import CFDLean.Exec.E1.Propagation

namespace CFDLean.Exec.E1.Restart

open CFDLean.Time CFDLean.Burgers.Rusanov CFDLean.Periodic
open scoped BigOperators

noncomputable section

def near {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (fun i => x i - s) (fun i => x i + s)

theorem near_of_distance {n : ℕ} {u x : Fin n → ℝ} {s : ℝ}
    (h : l1Distance u x ≤ s) : u ∈ near x s := by
  constructor <;> intro i
  all_goals
    have hc : |u i - x i| ≤ s :=
      (Finset.single_le_sum (f := fun j => |u j - x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h
    linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]

theorem distance_nonneg {n : ℕ} (u v : Fin n → ℝ) : 0 ≤ l1Distance u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem distance_self {n : ℕ} (u : Fin n → ℝ) : l1Distance u u = 0 := by
  simp [l1Distance]

def contractsOn {n : ℕ} (H : (Fin n → ℝ) → Fin n → ℝ) (B : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃u v⦄, u ∈ B → v ∈ B → l1Distance (H u) (H v) ≤ l1Distance u v

def mix {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (b : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a * u i + b * v i

theorem mix_distance {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u₁ u₂ v₁ v₂ : Fin n → ℝ) :
    l1Distance (mix a u₁ b v₁) (mix a u₂ b v₂) ≤ a*l1Distance u₁ u₂ + b*l1Distance v₁ v₂ := by
  unfold l1Distance
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [mix]
  rw [show a*u₁ i + b*v₁ i - (a*u₂ i + b*v₂ i) =
    a*(u₁ i - u₂ i) + b*(v₁ i - v₂ i) by ring]
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
    (abs_add_le (a*(u₁ i-u₂ i)) (b*(v₁ i-v₂ i)))

theorem stage_radius {n : ℕ} {H : (Fin n → ℝ) → Fin n → ℝ}
    {X Y u : Fin n → ℝ} {s : ℝ}
    (h : l1Distance u X ≤ s) (hc : contractsOn H (near X s)) :
    l1Distance (H u) Y ≤ s + l1Distance (H X) Y := by
  have hx : l1Distance X X ≤ s := by rw [distance_self]; exact (distance_nonneg _ _).trans h
  have contracted : l1Distance (H u) (H X) ≤ l1Distance u X :=
    hc (near_of_distance h) (near_of_distance hx)
  have triangle := E1.distance_triangle (H u) (H X) Y
  linarith only [contracted, h, triangle]

theorem stage_blend_radius {n : ℕ} (u X v Y Z : Fin n → ℝ) {r s : ℝ}
    (hu : l1Distance u X ≤ r) (hv : l1Distance v Y ≤ s) :
    l1Distance (mix (3/4) u (1/4) v) Z ≤
      (3/4)*r + (1/4)*s + l1Distance (mix (3/4) X (1/4) Y) Z := by
  apply (E1.distance_triangle _ (mix (3/4) X (1/4) Y) _).trans
  apply add_le_add_left
  exact (mix_distance (by norm_num) (by norm_num) u X v Y).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num)) (mul_le_mul_of_nonneg_left hv (by norm_num)))

theorem local_ssprk3_contraction {n : ℕ} (H : (Fin n → ℝ) → Fin n → ℝ)
    (u X Y₁ Y₂ Z : Fin n → ℝ) (s : ℝ) (initial : l1Distance u X ≤ s)
    (first : contractsOn H (near X s))
    (second : contractsOn H (near Y₁ (s + l1Distance (H X) Y₁)))
    (third : contractsOn H (near Z
      ((3/4)*s + (1/4)*(s + l1Distance (H X) Y₁ + l1Distance (H Y₁) Y₂) +
        l1Distance (mix (3/4) X (1/4) Y₂) Z))) :
    l1Distance (SSP.ssprk3 H u) (SSP.ssprk3 H X) ≤ l1Distance u X := by
  have self : l1Distance X X ≤ s := by rw [distance_self]; exact (distance_nonneg _ _).trans initial
  have h₁ := first (near_of_distance initial) (near_of_distance self)
  have hy₁ := stage_radius (Y := Y₁) initial first
  have hx₁ := stage_radius (Y := Y₁) self first
  have h₂ := second (near_of_distance hy₁) (near_of_distance hx₁)
  have hy₂ := stage_radius (Y := Y₂) hy₁ second
  have hx₂ := stage_radius (Y := Y₂) hx₁ second
  have hz₁ := stage_blend_radius u X (H (H u)) Y₂ Z initial hy₂
  have hz₂ := stage_blend_radius X X (H (H X)) Y₂ Z self hx₂
  have h₃ := third (near_of_distance hz₁) (near_of_distance hz₂)
  have blend := mix_distance (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4)
    u X (H (H u)) (H (H X))
  have final := mix_distance (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3)
    u X (H (mix (3/4) u (1/4) (H (H u)))) (H (mix (3/4) X (1/4) (H (H X))))
  change l1Distance (mix (1/3) u (2/3) (H (mix (3/4) u (1/4) (H (H u)))))
    (mix (1/3) X (2/3) (H (mix (3/4) X (1/4) (H (H X))))) ≤ l1Distance u X
  linarith only [h₁, h₂, h₃, blend, final]

theorem halfCFL_euler_mem {n : ℕ} (g : Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (cap : 2*A*dt ≤ dx)
    {u : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    eulerStep g dx dt u ∈ Set.Icc (fun _ => -A) (fun _ => A) := by
  have cfl : 2*(dt*max |(-A)| |A|) ≤ dx := by
    simp only [abs_neg, abs_of_nonneg hA, max_self]
    linarith only [cap]
  have h := eulerStep_mem g dx dt (-A) A hdx hdt cfl u (fun i => ⟨hu.1 i, hu.2 i⟩)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

end
end CFDLean.Exec.E1.Restart

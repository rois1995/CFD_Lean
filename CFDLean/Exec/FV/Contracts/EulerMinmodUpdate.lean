import CFDLean.Exec.FV.Contracts.EulerMinmodTraces
import CFDLean.Exec.FV.Contracts.ReconstructedUpdate

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {n : ℕ}

abbrev eulerMinmodStep (γ dx dt : ℝ) (u : Fin n → CFDLean.Vector 3) :=
  (advancePeriodic (fun _ : Fin n => dx) 1 (eulerModel γ) (conservedComponents ℝ 3)
    (muscl Scalar.minmod) (fun i => #[i]) (rusanov (eulerModel γ) (1/2)) 0 dt u).get

/-- Each half-cell sees its own exterior face and the same internal pair of selected traces. -/
def eulerMinmodCFL (γ dx dt : ℝ) (u : Fin n → CFDLean.Vector 3) : Prop :=
  ∀ c, let t := eulerMinmodTrace γ dx u
    let speed := (eulerModel γ).speed 1
    let internal := speed (t c false) (t c true)
    dt*(speed (t (prevIdx c) true) (t c false) + internal) ≤ dx ∧
    dt*(internal + speed (t c true) (t (nextIdx c) false)) ≤ dx

theorem euler_unitFace (γ : ℝ) (l r : CFDLean.Vector 3) :
    rusanov (eulerModel γ) (1/2) 1 l r =
      rusanov ((FV1D.euler 1 2 γ abs Real.sqrt max).toShared l (fun _ => true)) (1/2) () l r := by
  let m := FV1D.euler 1 2 γ abs Real.sqrt max
  funext k
  change (1/2 : ℝ)*(1*m.flux l k + 1*m.flux r k) -
    (|(1 : ℝ)| * m.speed l r*(1/2))*(r k-l k) = (1/2)*(m.flux l k+m.flux r k) -
    (m.speed l r*(1/2))*(r k-l k)
  simp

/-- All updated cells agree with the minmod branch used by the real FV1D driver. -/
theorem euler_minmod_step_profile (γ dx dt : ℝ) (hdx : 0 < dx) (u : Array (CFDLean.Vector 3)) :
    Array.ofFn (eulerMinmodStep γ dx dt (fun i : Fin u.size => u[i])) =
      FV1D.eulerForwardEuler (.muscl .minmod) (.uniform dx) γ Real.sqrt (eulerModel γ).testAdmissible dt u := by
  change _ = reconstructedStep _ _ _ (Array.replicate u.size dx) u
    (FV1D.eulerCell .minmod 0 _ _ u)
  rw [reconstructedStep_eq_components]
  apply congrArg Array.ofFn
  funext c
  rw [eulerMinmodStep, advance_reconstructed_cell _ _ _ _ _ _ _ _ _ _ (eulerOps γ)]
  have hw : widthAt (Array.replicate u.size dx) c.val = dx := by
    rw [widthAt_of_lt _ (by simp)]
    simp
  simp only [FV1D.MeshOption.toWidths, Vector.getElem_ofFn, Fin.getElem_fin, Fin.eta, euler_minmod_profile_pair γ dx hdx, hw, nextIdx_prevIdx]
  change u[c] - (dt/dx) • (rusanov _ _ _ (eulerMinmodTrace _ _ _ _ true)
    (eulerMinmodTrace _ _ _ _ false) - rusanov _ _ _ (eulerMinmodTrace _ _ _ _ true)
    (eulerMinmodTrace _ _ _ _ false)) = _
  simp only [euler_minmod_selected γ dx hdx, Bool.false_eq_true, ite_false, ite_true, euler_unitFace]
  rfl

private def halfCell (c : Fin n) (right : Bool) : Fin (2*n) :=
  ⟨2*c.val + right.toNat, by
    cases right
    · change 2*c.val+0 < 2*n; omega
    · change 2*c.val+1 < 2*n; omega⟩

private def interleave {S : Type} (t : Fin n → Bool → S) (i : Fin (2*n)) : S :=
  t ⟨i.val / 2, by omega⟩ (decide (i.val % 2 = 1))

private theorem interleave_half {S : Type} (t : Fin n → Bool → S) (c : Fin n) (b : Bool) :
    interleave t (halfCell c b) = t c b := by
  unfold interleave
  have cell : (⟨(halfCell c b).val / 2, by have := (halfCell c b).isLt; omega⟩ : Fin n) = c := by
    apply Fin.ext
    cases b <;> simp [halfCell, Bool.toNat]
    omega
  rw [cell]
  cases b <;> simp [halfCell, Bool.toNat]

private theorem half_cases (i : Fin (2*n)) : ∃ c b, i = halfCell c b := by
  let c : Fin n := ⟨i.val / 2, by omega⟩
  by_cases odd : i.val % 2 = 1
  · exact ⟨c, true, Fin.ext (by change i.val = 2*(i.val/2)+1; omega)⟩
  · exact ⟨c, false, Fin.ext (by change i.val = 2*(i.val/2)+0; omega)⟩

private theorem next_half_left (c : Fin n) : nextIdx (halfCell c false) = halfCell c true := by
  apply Fin.ext
  change (2*c.val+0+1) % (2*n) = 2*c.val+1
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_zero]

private theorem next_half_right (c : Fin n) : nextIdx (halfCell c true) = halfCell (nextIdx c) false := by
  apply Fin.ext
  change (2*c.val+1+1) % (2*n) = 2*((c.val+1)%n)+0
  by_cases inside : c.val+1 < n
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt inside]
    omega
  · rw [show 2*c.val+1+1 = 2*n by omega, show c.val+1=n by omega]
    simp

private theorem prev_half_right (c : Fin n) : prevIdx (halfCell c true) = halfCell c false := by
  rw [← next_half_left, prevIdx_nextIdx]

private theorem prev_half_left (c : Fin n) : prevIdx (halfCell c false) = halfCell (prevIdx c) true := by
  have h := next_half_right (prevIdx c)
  rw [nextIdx_prevIdx] at h
  rw [← h, prevIdx_nextIdx]

/-- Apply the C1 first-order split-state argument on the periodic line of selected half-cells. -/
theorem euler_minmod_admissible (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : Fin n → CFDLean.Vector 3) (hu : ∀ c, (Euler1D.decode (u c)).Admissible γ)
    (cfl : eulerMinmodCFL γ dx dt u) (c : Fin n) :
    (Euler1D.decode (eulerMinmodStep γ dx dt u c)).Admissible γ := by
  let t := eulerMinmodTrace γ dx u
  let v := interleave t
  have valid (i : Fin (2*n)) : (Euler1D.decode (v i)).Admissible γ := by
    obtain ⟨j,b,rfl⟩ := half_cases i
    rw [show v (halfCell j b) = t j b from interleave_half _ _ _]
    have h := euler_minmod_trace_domain γ dx hdx u j (hu j)
    cases b
    · exact h.1
    · exact h.2.1
  have halfCFL : eulerCFL γ (dx/2) dt v := by
    intro i
    obtain ⟨j,b,rfl⟩ := half_cases i
    have h := cfl j
    change dt * ((eulerModel γ).speed 1 (t (prevIdx j) true) (t j false) +
      (eulerModel γ).speed 1 (t j false) (t j true)) ≤ dx ∧
      dt * ((eulerModel γ).speed 1 (t j false) (t j true) +
        (eulerModel γ).speed 1 (t j true) (t (nextIdx j) false)) ≤ dx at h
    rw [euler_unitSpeed] at h
    cases b <;> simp only [prev_half_left, prev_half_right, next_half_left, next_half_right, v,
      interleave_half, show 2*(dx/2)=dx by ring]
    · exact h.1
    · exact h.2
  have halfValid (i : Fin (2*n)) : (Euler1D.decode (localUpdate (rusanov (eulerModel γ) (1/2) 1)
      (2*dt/dx) (v (prevIdx i)) (v i) (v (nextIdx i)))).Admissible γ := by
    have h := euler_admissible γ (dx/2) dt hg (by positivity) hdt v valid halfCFL i
    rw [eulerStep, uniformStep, advance_firstOrder _ _ (eulerOps γ) _ _ _ _ (fun _ => rfl)] at h
    simpa only [localUpdate, show dt/(dx/2) = 2*dt/dx by ring] using h
  change eulerMinmodStep γ dx dt u c ∈ {x : CFDLean.Vector 3 | (Euler1D.decode x).Admissible γ}
  apply advance_reconstructed_mem _ _ _ _ _ _ _ _ _ _ (eulerOps γ) (eulerDomain_convex γ hg)
  · funext k
    have h := (euler_minmod_trace_domain γ dx hdx u c (hu c)).2.2 k
    change (1/2 : ℝ) * (t c false k + t c true k) = u c k
    change (t c false k + t c true k)/2 = u c k at h
    linarith
  · change (Euler1D.decode (localUpdate (rusanov (eulerModel γ) (1/2) 1) (2*dt/dx)
      (t (prevIdx c) true) (t c false) (t c true))).Admissible γ
    simpa only [prev_half_left, next_half_left, v, interleave_half] using halfValid (halfCell c false)
  · change (Euler1D.decode (localUpdate (rusanov (eulerModel γ) (1/2) 1) (2*dt/dx)
      (t c false) (t c true) (t (nextIdx c) false))).Admissible γ
    simpa only [prev_half_right, next_half_right, v, interleave_half] using halfValid (halfCell c true)

theorem euler_minmod_profile_admissible (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : Array (CFDLean.Vector 3)) (hu : ∀ i : Fin u.size, (Euler1D.decode u[i]).Admissible γ)
    (cfl : eulerMinmodCFL γ dx dt (fun i : Fin u.size => u[i])) :
    ∀ q ∈ FV1D.eulerForwardEuler (.muscl .minmod) (.uniform dx) γ Real.sqrt (eulerModel γ).testAdmissible dt u,
      (Euler1D.decode q).Admissible γ := by
  rw [← euler_minmod_step_profile γ dx dt hdx u]
  intro q hq
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hq
  exact euler_minmod_admissible γ dx dt hg hdx hdt _ hu cfl i

end CFDLean.Exec.FV.Contracts

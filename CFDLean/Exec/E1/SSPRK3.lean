import CFDLean.Exec.E1.SSPRK3Checker
import CFDLean.Exec.E1.Propagation

namespace CFDLean.Exec.E1.SSPRK3

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility CFDLean.Burgers.Rusanov CFDLean.Time
open scoped BigOperators

abbrev Box (n : ℕ) (A : ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => -A) (fun _ => A)

abbrev mix {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (b : ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ := fun i => a * u i + b * v i

def thirdQ : ℚ := 6004799503160661 / 2^54
def twoThirdsQ : ℚ := 6004799503160661 / 2^53

private theorem mix_distance {n : ℕ} (a b : ℝ) (u v w : Fin n → ℝ) :
    l1Distance (mix a u b v) (mix a u b w) = |b| * l1Distance v w := by
  unfold l1Distance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |a * u i + b * v i - (a * u i + b * w i)| = _
  rw [show a * u i + b * v i - (a * u i + b * w i) = b * (v i - w i) by ring, abs_mul]

private theorem coefficient_distance {n : ℕ} {A : ℝ} {u v : Fin n → ℝ}
    (hu : u ∈ Box n A) (hv : v ∈ Box n A) :
    l1Distance (mix (thirdQ : ℝ) u (twoThirdsQ : ℝ) v) (mix (1/3) u (2/3) v) ≤
      (n : ℝ) * (A / 2^54) := by
  apply distance_le_budget
  intro i
  have hu' : |u i| ≤ A := abs_le.mpr ⟨hu.1 i, hu.2 i⟩
  have hv' : |v i| ≤ A := abs_le.mpr ⟨hv.1 i, hv.2 i⟩
  let a := (thirdQ : ℝ) - 1/3
  let b := (twoThirdsQ : ℝ) - 2/3
  have hc : |a| + |b| = (1 : ℝ) / 2^54 := by norm_num [a, b, thirdQ, twoThirdsQ, abs_of_nonpos]
  change |(thirdQ : ℝ) * u i + (twoThirdsQ : ℝ) * v i - (1/3 * u i + 2/3 * v i)| ≤ _
  rw [show (thirdQ : ℝ) * u i + (twoThirdsQ : ℝ) * v i -
    (1/3 * u i + 2/3 * v i) = a * u i + b * v i by dsimp [a,b]; ring]
  calc
    _ ≤ |a * u i| + |b * v i| := abs_add_le _ _
    _ ≤ |a| * A + |b| * A := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by rw [← add_mul, hc]; ring

/-- The five local stage budgets imply the frozen weighted L¹ SSPRK3 budget. -/
theorem local_bound {n : ℕ} [NeZero n] {dx dt A : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hA : 0 ≤ A) (hcfl : 4 * A * dt ≤ dx)
    {u y₁ y₂ z y₃ w : Fin n → ℝ} (hu : u ∈ Box n A)
    (hy₁ : y₁ ∈ Box n A) (hz : z ∈ Box n A) (hy₃ : y₃ ∈ Box n A)
    (b : Budgets)
    (e₁ : ∀ i, |y₁ i - eulerStep (finGrid n) dx dt u i| ≤ (b.e1 : ℝ))
    (e₂ : ∀ i, |y₂ i - eulerStep (finGrid n) dx dt y₁ i| ≤ (b.e2 : ℝ))
    (r₂ : ∀ i, |z i - mix (3/4) u (1/4) y₂ i| ≤ (b.r2 : ℝ))
    (e₃ : ∀ i, |y₃ i - eulerStep (finGrid n) dx dt z i| ≤ (b.e3 : ℝ))
    (r₃ : ∀ i, |w i - mix (thirdQ : ℝ) u (twoThirdsQ : ℝ) y₃ i| ≤ (b.r3 : ℝ)) :
    dx * l1Distance w (ssprk3Step (finGrid n) dx dt u) ≤
      (n : ℝ) * dx * ((2/3) * (((b.e1 : ℝ) + (b.e2 : ℝ)) / 4 + (b.r2 : ℝ) +
        (b.e3 : ℝ)) + (b.r3 : ℝ) + A / 2^54) := by
  let H := eulerStep (finGrid n) dx dt
  let z' := mix (3/4) u (1/4) (H (H u))
  have retain : ∀ {v : Fin n → ℝ}, v ∈ Box n A → H v ∈ Box n A :=
    fun hv => eulerStep_mem_sharedBox _ hdx hdt hA hcfl hv
  have contract {v v' : Fin n → ℝ} (hv : v ∈ Box n A) (hv' : v' ∈ Box n A) :
      l1Distance (H v) (H v') ≤ l1Distance v v' :=
    eulerStep_l1_contraction _ hdx hdt hcfl hv hv'
  have stages := ssprk3Stages_mem_sharedBox (finGrid n) hdx hdt hA hcfl hu
  have hz' : z' ∈ Box n A := stages.2.2.1
  have h₂ : l1Distance y₂ (H (H u)) ≤ (n : ℝ) * ((b.e1 : ℝ) + (b.e2 : ℝ)) := by
    have h := (distance_triangle y₂ (H y₁) (H (H u))).trans (add_le_add
      (distance_le_budget e₂) ((contract hy₁ (retain hu)).trans (distance_le_budget e₁)))
    linarith
  have hZ : l1Distance z z' ≤ (n : ℝ) * (b.r2 : ℝ) +
      (1/4) * ((n : ℝ) * ((b.e1 : ℝ) + (b.e2 : ℝ))) := by
    refine (distance_triangle z (mix (3/4) u (1/4) y₂) z').trans (add_le_add (distance_le_budget r₂) ?_)
    change l1Distance (mix (3/4) u (1/4) y₂) (mix (3/4) u (1/4) (H (H u))) ≤ _
    rw [mix_distance, abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]
    gcongr
  have h₃ : l1Distance y₃ (H z') ≤
      (n : ℝ) * (b.e3 : ℝ) + ((n : ℝ) * (b.r2 : ℝ) +
        (1/4) * ((n : ℝ) * ((b.e1 : ℝ) + (b.e2 : ℝ)))) :=
    (distance_triangle y₃ (H z) (H z')).trans
      (add_le_add (distance_le_budget e₃) ((contract hz hz').trans hZ))
  let rounded := mix (thirdQ : ℝ) u (twoThirdsQ : ℝ) y₃
  let ideal := mix (1/3) u (2/3) y₃
  let exactOut := mix (1/3) u (2/3) (H z')
  have hout := (distance_triangle w ideal exactOut).trans (add_le_add
    ((distance_triangle w rounded ideal).trans
      (add_le_add (distance_le_budget r₃) (coefficient_distance hu hy₃)))
    (le_of_eq (mix_distance (1/3) (2/3) u y₃ (H z'))))
  rw [abs_of_nonneg (by norm_num : 0 ≤ (2/3 : ℝ))] at hout
  have bound := hout.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : 0 ≤ (2/3 : ℝ))) _)
  change dx * l1Distance w exactOut ≤ _
  refine (mul_le_mul_of_nonneg_left bound hdx.le).trans_eq ?_
  ring

/-- Exact time stepping with the recorded, potentially different timesteps. -/
noncomputable def exactTrajectory {n : ℕ} [NeZero n] (dx : ℝ) (dt : ℕ → ℝ)
    (initial : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => initial
  | k+1 => ssprk3Step (finGrid n) dx (dt k) (exactTrajectory dx dt initial k)

/-- A local weighted arithmetic budget for each represented step propagates to each prefix. -/
theorem propagation_bound {n : ℕ} [NeZero n] {dx A : ℝ} (hdx : 0 < dx) (hA : 0 ≤ A)
    (dt : ℕ → ℝ) (U : ℕ → Fin n → ℝ) (budget : ℕ → ℝ) (steps : ℕ)
    (cfl : ∀ k < steps, 0 ≤ dt k ∧ 4 * A * dt k ≤ dx)
    (box : ∀ k ≤ steps, U k ∈ Box n A)
    (localError : ∀ k < steps,
      dx * l1Distance (U (k+1)) (ssprk3Step (finGrid n) dx (dt k) (U k)) ≤
        (n : ℝ) * dx * budget k)
    (k : ℕ) (hk : k ≤ steps) :
    exactTrajectory dx dt (U 0) k ∈ Box n A ∧
    dx * l1Distance (U k) (exactTrajectory dx dt (U 0) k) ≤
      (n : ℝ) * dx * ∑ j ∈ Finset.range k, budget j := by
  induction k with
  | zero => exact ⟨box 0 (Nat.zero_le _), by simp [exactTrajectory, l1Distance]⟩
  | succ k ih =>
    obtain ⟨tpos, courant⟩ := cfl k hk
    obtain ⟨exactBox, prev⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨ssprk3Step_mem_sharedBox _ hdx tpos hA courant exactBox, ?_⟩
    let S := ssprk3Step (finGrid n) dx (dt k)
    let V := exactTrajectory dx dt (U 0) k
    have contract := ssprk3Step_l1_contraction (finGrid n) hdx tpos hA courant
      (box k (Nat.le_of_succ_le hk)) exactBox
    change l1Distance (S (U k)) (S V) ≤ l1Distance (U k) V at contract
    change dx * l1Distance (U (k+1)) (S V) ≤ _
    rw [Finset.sum_range_succ]
    have htri := mul_le_mul_of_nonneg_left (distance_triangle (U (k+1)) (S (U k)) (S V)) hdx.le
    rw [mul_add] at htri
    exact htri.trans (by
      linarith [localError k hk, (mul_le_mul_of_nonneg_left contract hdx.le).trans prev])


private abbrev decoded (state : Array Float) : Array ℚ := (state.mapM value).getD #[]

private abbrev cells (n : ℕ) (state : Array Float) : Fin n → ℝ :=
  fun i => ((decoded state)[i.val]! : ℝ)

private structure StateFacts (A : ℚ) (n : ℕ) (state : Array Float) : Prop where
  values : state.mapM value = some (decoded state)
  size : (decoded state).size = n
  box : cells n state ∈ Box n (A : ℝ)

private theorem stateFacts {A : ℚ} {n : ℕ} {state : Array Float}
    (h : Propagation.stateOK A n state = true) : StateFacts A n state := by
  obtain ⟨qs, hq, hs, hb⟩ := stateOK_sound h
  have absBound (i : Fin n) : |((qs[i.val]! : ℚ) : ℝ)| ≤ (A : ℝ) := by exact_mod_cast hb i
  exact ⟨by simp [decoded, hq], by simpa [decoded, hq] using hs,
    ⟨fun i => by simpa [cells, decoded, hq] using (abs_le.mp (absBound i)).1,
     fun i => by simpa [cells, decoded, hq] using (abs_le.mp (absBound i)).2⟩⟩

private theorem euler_words {dx dt : Float} {old next : Array Float} {b : ℚ}
    (h : Propagation.stepOK dx dt old next b = true) :
    next = uniformBurgersFirstOrder dx dt old := by
  simp only [Propagation.stepOK, Propagation.stepOKWith, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Array.map_inj_right (fun _ _ hw => toBits_injective hw)).mp h.1

private theorem affine_words {n : ℕ} {a b : Float} {left right out : Array Float} {r : ℚ}
    (h : affineOK n a left b right out r = true) : out = axpby a left b right := by
  simp only [affineOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Array.map_inj_right (fun _ _ hw => toBits_injective hw)).mp h.1

private theorem euler_error {n : ℕ} [NeZero n] {A x t b : ℚ} {dx dt : Float}
    {old next : Array Float} (hx : value dx = some x) (ht : value dt = some t)
    (oldFacts : StateFacts A n old) (nextFacts : StateFacts A n next)
    (h : Propagation.stepOK dx dt old next b = true) (i : Fin n) :
    |cells n next i - eulerStep (finGrid n) (x : ℝ) (t : ℝ) (cells n old) i| ≤ (b : ℝ) := by
  have hold : Represents ((decoded old).map fun q : ℚ => (q : ℝ)) (cells n old) := by
    refine ⟨by simpa using oldFacts.size, fun j => ?_⟩
    have hj : j.val < (decoded old).size := by rw [oldFacts.size]; exact j.isLt
    simp only [Array.getElem_map, cells, getElem!_pos (decoded old) j.val hj]
  have href := uniformBurgersFirstOrder_refines (x : ℝ) (t : ℝ) hold
  have hi : i.val < (uniformBurgersFirstOrder (x : ℝ) (t : ℝ) ((decoded old).map fun q : ℚ => (q : ℝ))).size := by
    rw [href.1]
    exact i.isLt
  have hget : (uniformBurgersFirstOrder (x : ℝ) (t : ℝ) ((decoded old).map fun q : ℚ => (q : ℝ)))[i.val]? =
      some (eulerStep (finGrid n) (x : ℝ) (t : ℝ) (cells n old) i) :=
    getElem?_eq_some_iff.mpr ⟨hi, href.getElem_eq i.val hi i rfl⟩
  have ha : checkStep dx dt old b = true := by
    simp only [Propagation.stepOK, Propagation.stepOKWith, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨q, hq, herr⟩ := real_shared_cell_bound ha hx ht oldFacts.values _ _ hget
  rw [← euler_words h, decoded_entry nextFacts.values] at hq
  have hn : i.val < (decoded next).size := by rw [nextFacts.size]; exact i.isLt
  rw [getElem?_pos (decoded next) i.val hn] at hq
  cases hq
  simpa only [cells, getElem!_pos (decoded next) i.val hn] using herr

private theorem affine_error {n : ℕ} {A p q r : ℚ} {a b : Float} {left right out : Array Float}
    (ha : value a = some p) (hb : value b = some q) (hl : StateFacts A n left)
    (hr : StateFacts A n right) (ho : StateFacts A n out)
    (h : affineOK n a left b right out r = true) (i : Fin n) :
    |cells n out i - mix (p : ℝ) (cells n left) (q : ℝ) (cells n right) i| ≤ (r : ℝ) := by
  simp only [affineOK, ha, hb, hl.values, hr.values, ho.values, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [cells, mix]
  exact_mod_cast h.2.2 i

private theorem coeff₀ (h : kernelCoefficientWords = coefficientWords) :
    value (Scalar.threeQuarters : Float) = some (3/4) := by
  have hb : (Scalar.threeQuarters : Float).toBits = (Float.ofBits 0x3fe8000000000000).toBits := by
    have hw : coefficientWords[0]! = (Float.ofBits 0x3fe8000000000000).toBits := by decide +kernel
    have get : kernelCoefficientWords[0]! = (Scalar.threeQuarters : Float).toBits := by
      rw [getElem!_pos kernelCoefficientWords 0 (by simp [kernelCoefficientWords])]
      simp [kernelCoefficientWords]
    exact get.symm.trans ((congrArg (fun ws : Array UInt64 => ws[0]!) h).trans hw)
  rw [toBits_injective hb]
  decide +kernel

private theorem coeff₁ (h : kernelCoefficientWords = coefficientWords) :
    value (Scalar.quarter : Float) = some (1/4) := by
  have hb : (Scalar.quarter : Float).toBits = (Float.ofBits 0x3fd0000000000000).toBits := by
    have hw : coefficientWords[1]! = (Float.ofBits 0x3fd0000000000000).toBits := by decide +kernel
    have get : kernelCoefficientWords[1]! = (Scalar.quarter : Float).toBits := by
      rw [getElem!_pos kernelCoefficientWords 1 (by simp [kernelCoefficientWords])]
      simp [kernelCoefficientWords]
    exact get.symm.trans ((congrArg (fun ws : Array UInt64 => ws[1]!) h).trans hw)
  rw [toBits_injective hb]
  decide +kernel

private theorem coeff₂ (h : kernelCoefficientWords = coefficientWords) :
    value (Scalar.third : Float) = some thirdQ := by
  have hb : (Scalar.third : Float).toBits = (Float.ofBits 0x3fd5555555555555).toBits := by
    have hw : coefficientWords[2]! = (Float.ofBits 0x3fd5555555555555).toBits := by decide +kernel
    have get : kernelCoefficientWords[2]! = (Scalar.third : Float).toBits := by
      rw [getElem!_pos kernelCoefficientWords 2 (by simp [kernelCoefficientWords])]
      simp [kernelCoefficientWords]
    exact get.symm.trans ((congrArg (fun ws : Array UInt64 => ws[2]!) h).trans hw)
  rw [toBits_injective hb]
  decide +kernel

private theorem coeff₃ (h : kernelCoefficientWords = coefficientWords) :
    value (Scalar.twoThirds : Float) = some twoThirdsQ := by
  have hb : (Scalar.twoThirds : Float).toBits = (Float.ofBits 0x3fe5555555555555).toBits := by
    have hw : coefficientWords[3]! = (Float.ofBits 0x3fe5555555555555).toBits := by decide +kernel
    have get : kernelCoefficientWords[3]! = (Scalar.twoThirds : Float).toBits := by
      rw [getElem!_pos kernelCoefficientWords 3 (by simp [kernelCoefficientWords])]
      simp [kernelCoefficientWords]
    exact get.symm.trans ((congrArg (fun ws : Array UInt64 => ws[3]!) h).trans hw)
  rw [toBits_injective hb]
  decide +kernel

/-- The accepted stage words are precisely the five observations of the logical SSPRK3 step. -/
theorem step_words {dx : Float} {x A : ℚ} {n : ℕ} {old : Array Float} {s : Step}
    (h : stepOK dx x A n old s = true) : s = observe dx s.dt old s.budget := by
  simp only [stepOK, stepOKWith, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, _, _, e₁, e₂, r₂, e₃, r₃⟩ := h
  have a := euler_words e₁
  have b := euler_words e₂
  have c := affine_words r₂
  have d := euler_words e₃
  have e := affine_words r₃
  cases s
  simp_all only [observe, FV.ssprk3Slots_eq]
  rfl

private theorem step_bound {n : ℕ} [NeZero n] {dx : Float} {x A : ℚ} {old : Array Float} {s : Step}
    (hx : value dx = some x) (xpos : 0 < x) (Apos : 0 ≤ A)
    (hcoeff : kernelCoefficientWords = coefficientWords)
    (oldFacts : StateFacts A n old) (h : stepOK dx x A n old s = true) :
    ∃ t : ℚ, value s.dt = some t ∧ (0 ≤ t ∧ 4 * A * t ≤ x) ∧ StateFacts A n s.output ∧
      (x : ℝ) * l1Distance (cells n s.output) (ssprk3Step (finGrid n) (x : ℝ) (t : ℝ) (cells n old)) ≤
        (n : ℝ) * (x : ℝ) * (localBudget A s.budget : ℝ) := by
  simp only [stepOK, stepOKWith, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hdt, h₁, h₂, hz, h₃, hw, e₁, e₂, r₂, e₃, r₃⟩ := h
  cases ht : value s.dt with
  | none => simp [ht] at hdt
  | some t =>
    simp only [ht, Option.any_some, decide_eq_true_eq] at hdt
    have f₁ := stateFacts h₁
    have f₂ := stateFacts h₂
    have fz := stateFacts hz
    have f₃ := stateFacts h₃
    have fw := stateFacts hw
    refine ⟨t, rfl, hdt, fw, ?_⟩
    have r₂' := affine_error (coeff₀ hcoeff) (coeff₁ hcoeff) oldFacts f₂ fz r₂
    push_cast at r₂'
    have r₃' := affine_error (coeff₂ hcoeff) (coeff₃ hcoeff) oldFacts f₃ fw r₃
    have bound := local_bound (by exact_mod_cast xpos) (by exact_mod_cast hdt.1)
      (by exact_mod_cast Apos) (by exact_mod_cast hdt.2)
      oldFacts.box f₁.box fz.box f₃.box s.budget
      (euler_error hx ht oldFacts f₁ e₁) (euler_error hx ht f₁ f₂ e₂) r₂'
      (euler_error hx ht fz f₃ e₃) r₃'
    simpa [localBudget, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow] using bound


/-- An accepted trace is the logical kernel's trajectory and its returned bounds cover every prefix. -/
theorem checkTrace_sound {dx radius : Float} {initial : Array Float} {count : ℕ}
    {coefficients : Array UInt64} {steps : Array Step} {bounds : List ℚ}
    (accepted : checkTrace dx radius initial count coefficients steps = some bounds) :
    ∃ x A : ℚ, value dx = some x ∧ value radius = some A ∧
      0 < x ∧ 0 ≤ A ∧ 0 < count ∧ steps.size = count ∧ coefficients = coefficientWords ∧
      ∃ npos : NeZero initial.size,
        letI := npos
        ∃ (U : ℕ → Fin initial.size → ℝ) (T : ℕ → ℚ),
          (∀ k < steps.size, value steps[k]!.dt = some (T k) ∧
            (0 ≤ T k ∧ 4 * A * T k ≤ x) ∧
            stepOK dx x A initial.size (inputAt initial steps k) steps[k]! = true ∧
            steps[k]! = observe dx steps[k]!.dt (inputAt initial steps k) steps[k]!.budget) ∧
          ∀ k ≤ steps.size, ∃ (qs : Array ℚ) (b : ℚ),
            (inputAt initial steps k).mapM value = some qs ∧
            Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
            bounds[k]? = some b ∧
            (b : ℝ) = (initial.size : ℝ) * (x : ℝ) *
              ∑ j ∈ Finset.range k, (localBudget A steps[j]!.budget : ℝ) ∧
            exactTrajectory (x : ℝ) (fun j => (T j : ℝ)) (U 0) k ∈ Box initial.size (A : ℝ) ∧
            (x : ℝ) * l1Distance (U k) (exactTrajectory (x : ℝ) (fun j => (T j : ℝ)) (U 0) k) ≤ (b : ℝ) ∧
            ∀ i : Fin initial.size,
              |U k i - exactTrajectory (x : ℝ) (fun j => (T j : ℝ)) (U 0) k i| ≤ (b : ℝ) / (x : ℝ) := by
  cases hx : value dx with
  | none => simp [checkTrace, checkTraceWith, hx] at accepted
  | some x =>
    cases hA : value radius with
    | none => simp [checkTrace, checkTraceWith, hx, hA] at accepted
    | some A =>
      simp only [checkTrace, checkTraceWith, hx, hA] at accepted
      split at accepted
      next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
        obtain ⟨xpos, Apos, npos, cpos, hcount, hcoeff, hkernel, hinit, hsteps⟩ := h
        let n := initial.size
        let : NeZero n := ⟨npos.ne'⟩
        have getStep (k : ℕ) (hk : k < steps.size) :
            stepOK dx x A n (inputAt initial steps k) steps[k]! = true := by
          simpa only [Fin.getElem_fin, getElem!_pos steps k hk] using hsteps ⟨k, hk⟩
        have facts (k : ℕ) (hk : k ≤ steps.size) : StateFacts A n (inputAt initial steps k) := by
          cases k with
          | zero => exact stateFacts hinit
          | succ k =>
            have h := getStep k hk
            simp only [stepOK, stepOKWith, Bool.and_eq_true, and_assoc] at h
            exact stateFacts h.2.2.2.2.2.1
        let U (k : ℕ) := cells n (inputAt initial steps k)
        let T (k : ℕ) := (value steps[k]!.dt).getD 0
        have localFacts (k : ℕ) (hk : k < steps.size) :
            value steps[k]!.dt = some (T k) ∧ (0 ≤ T k ∧ 4 * A * T k ≤ x) ∧
            (x : ℝ) * l1Distance (U (k+1)) (ssprk3Step (finGrid n) (x : ℝ) (T k : ℝ) (U k)) ≤
              (n : ℝ) * (x : ℝ) * (localBudget A steps[k]!.budget : ℝ) := by
          obtain ⟨t, ht, hcfl, _, hlocal⟩ := step_bound hx xpos Apos hkernel (facts k hk.le) (getStep k hk)
          simpa only [T, U, inputAt, ht, Option.getD_some] using And.intro ht (And.intro hcfl hlocal)
        have xReal : 0 < (x : ℝ) := by exact_mod_cast xpos
        have ApReal : 0 ≤ (A : ℝ) := by exact_mod_cast Apos
        have cfl (k : ℕ) (hk : k < steps.size) :
            0 ≤ (T k : ℝ) ∧ 4 * (A : ℝ) * (T k : ℝ) ≤ (x : ℝ) :=
          ⟨by exact_mod_cast (localFacts k hk).2.1.1, by exact_mod_cast (localFacts k hk).2.1.2⟩
        refine ⟨x, A, rfl, rfl, xpos, Apos, cpos, hcount, hcoeff, ‹NeZero n›, U, T, ?_, ?_⟩
        · intro k hk
          exact ⟨(localFacts k hk).1, (localFacts k hk).2.1, getStep k hk, step_words (getStep k hk)⟩
        intro k hk
        cases accepted
        let budgets := steps.map fun s => localBudget A s.budget
        have hsize : budgets.size = steps.size := by simp [budgets]
        obtain ⟨b, hb, hbEq⟩ := prefixBounds_get (dx := x) (n := n) (budgets := budgets) k (hsize.symm ▸ hk)
        have hb' : (b : ℝ) = (n : ℝ) * (x : ℝ) * ∑ j ∈ Finset.range k, (localBudget A steps[j]!.budget : ℝ) := by
          rw [hbEq]
          apply congrArg (fun total : ℝ => (n : ℝ) * (x : ℝ) * total)
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j < steps.size := (Finset.mem_range.mp hj).trans_le hk
          rw [getElem!_pos budgets j (hsize.symm ▸ hj'), getElem!_pos steps j hj']
          simp only [budgets, Array.getElem_map]
        obtain ⟨exactBox, hbound⟩ := propagation_bound xReal ApReal (fun j => (T j : ℝ)) U
          (fun j => (localBudget A steps[j]!.budget : ℝ)) steps.size cfl
          (fun j hj => (facts j hj).box) (fun j hj => (localFacts j hj).2.2) k hk
        rw [← hb'] at hbound
        refine ⟨decoded (inputAt initial steps k), b, (facts k hk).values, ?_, hb, hb',
          exactBox, hbound, fun i => cell_error_le xReal hbound i⟩
        refine ⟨by simpa using (facts k hk).size, fun i => ?_⟩
        have hi : i.val < (decoded (inputAt initial steps k)).size := by rw [(facts k hk).size]; exact i.isLt
        simp only [Array.getElem_map, U, cells, getElem!_pos (decoded (inputAt initial steps k)) i.val hi]
      next => simp at accepted

end CFDLean.Exec.E1.SSPRK3

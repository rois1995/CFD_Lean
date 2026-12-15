import CFDLean.Exec.FV.CartesianBurgers
import CFDLean.Exec.FV.Contracts.Entropy.CartesianBurgers
import CFDLean.Exec.FV.Contracts.Entropy.HighOrder

/-! Entropy selection for the exact periodic Cartesian Burgers stage and SSPRK3. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Entropy.Cartesian

open CFDLean.Scalar.FiniteVolume (quadratic_blend_le)
open CFDLean.Scalar.FiniteVolume.ClosedMesh
open Mesh2D (Values)
open Mesh2D.PeriodicMUSCL (realSeam)
open scoped BigOperators

variable {n : ℕ}

/-- The mathematical three-point Gauss rule on the unit-width face. -/
def quadrature : CartesianWeno.Quadrature ℝ :=
  #v[(-Real.sqrt (3 / 5) / 2, 5 / 18), (0, 4 / 9), (Real.sqrt (3 / 5) / 2, 5 / 18)]

private def candidateFaces (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℝ)
    (u : Values ℝ (n * n)) : Values ℝ (2 * (n * n)) :=
  CartesianBurgers.faceTransfers (grid h) (topology n) (realSeam h 0) method (fun _ => true) epsilon quadrature u

/-- Test the production margin before the remainder to keep both refusal causes distinct. -/
def faceGuard (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n)) (face : Values ℝ (2 * (n * n))) :
    Except FluxRefusal Unit :=
  let g := geometry h
  let P := production g.interfaces u.get face.get
  let S := squaredDivergence g.interfaces g.volume face.get
  if P < 0 then .error .negativeProductionMargin
  else if dt * S > 2 * P then .error .quadraticRemainder
  else .ok ()

private theorem faceGuard_sound (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n))
    (face : Values ℝ (2 * (n * n))) (passed : faceGuard h dt u face = .ok ()) :
    dt * squaredDivergence (geometry h).interfaces (geometry h).volume face.get ≤
      2 * production (geometry h).interfaces u.get face.get := by
  dsimp only [faceGuard] at passed
  split at passed
  · contradiction
  · split at passed
    · contradiction
    · rename_i bound
      exact le_of_not_gt bound

/-- An entire checked action uses one shared face vector, including on the fallback path. -/
def checkedStage (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (slot : Nat) (u : Values ℝ (n * n)) : Except Refusal (Values ℝ (n * n) × StageDecision) := by
  classical
  exact
    if dt < 0 then .error ⟨slot, .negativeTimestep, none⟩
    else if method = .weno ∧ epsilon ≤ 0 then .error ⟨slot, .invalidRegularization, none⟩
    else
      let faces := candidateFaces h method epsilon u
      match faceGuard h dt u faces with
      | .ok () => .ok (advance h dt u faces, .highOrder)
      | .error why =>
        if ∀ c, burgersCourant (geometry h).interfaces (length h) (geometry h).volume dt u.get c ≤ 1 / 3 then
          .ok (advance h dt u (firstOrderTransfers h u), .firstOrder why)
        else .error ⟨slot, .firstOrderCfl, some why⟩

private def amount (h : 2 ≤ n) (u : Values ℝ (n * n)) : ℝ :=
  ∑ c, (geometry h).volume c * u[c]

private theorem advance_mass (h : 2 ≤ n) (dt : ℝ) (u : Values ℝ (n * n)) (face : Values ℝ (2 * (n * n))) :
    amount h (advance h dt u face) = amount h u := by
  simp only [amount, advance_eq_candidate h dt u face]
  exact candidate_mass _ _ _ _ _ (generated_volume_positive h 0)

/-- Every successful stage preserves amount and decreases the exact quadratic entropy. -/
theorem checkedStage_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (slot : Nat) (u : Values ℝ (n * n)) {out : Values ℝ (n * n) × StageDecision}
    (passed : checkedStage h method epsilon dt slot u = .ok out) :
    entropy (geometry h).volume out.1.get ≤ entropy (geometry h).volume u.get ∧ amount h out.1 = amount h u := by
  classical
  unfold checkedStage at passed
  split at passed
  · contradiction
  · rename_i time
    split at passed
    · contradiction
    · dsimp only at passed
      cases guard : faceGuard h dt u (candidateFaces h method epsilon u) with
      | ok accepted =>
        cases accepted
        simp only [guard, Except.ok.injEq] at passed
        subst out
        exact advance_entropy h dt u _ (le_of_not_gt time) (faceGuard_sound h dt u _ guard)
      | error why =>
        simp only [guard] at passed
        split at passed
        · rename_i cfl
          cases passed
          exact ⟨firstOrder_total_entropy h dt u (le_of_not_gt time) cfl,
            advance_mass h dt u (firstOrderTransfers h u)⟩
        · contradiction

/-- Blend conserved cell values with the ordinary shared geometry and model. -/
def convexBlend (h : 2 ≤ n) (a : ℝ) (u : Values ℝ (n * n)) (b : ℝ) (v : Values ℝ (n * n)) :
    Values ℝ (n * n) := Periodic2D.blendVectors (grid h) (topology n) Periodic2D.burgersModel a u b v

private theorem blend_sound (h : 2 ≤ n) (a b : ℝ) (u v : Values ℝ (n * n))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a + b = 1) :
    entropy (geometry h).volume (convexBlend h a u b v).get ≤
      a * entropy (geometry h).volume u.get + b * entropy (geometry h).volume v.get ∧
    amount h (convexBlend h a u b v) = a * amount h u + b * amount h v := by
  have atCell (c : Fin (n * n)) : (convexBlend h a u b v)[c] = a * u[c] + b * v[c] :=
    Periodic2D.blendVectors_get _ _ Periodic2D.burgersModel rfl rfl a u b v c
  constructor
  · unfold entropy
    calc
      _ ≤ ∑ c, (geometry h).volume c *
          (a * Scalar.FiniteVolume.quadraticEntropy (u.get c) + b * Scalar.FiniteVolume.quadraticEntropy (v.get c)) := by
        apply Finset.sum_le_sum
        intro c _
        refine mul_le_mul_of_nonneg_left ?_ (generated_volume_positive h 0 c).le
        change Scalar.FiniteVolume.quadraticEntropy ((convexBlend h a u b v)[c]) ≤ _
        rw [atCell]
        exact quadratic_blend_le a b u[c] v[c] ha hb total
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
  · unfold amount
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [atCell]
    ring

private abbrev sspTableau := FV.ssprk3Tableau (1 : ℝ)

private def stageFE (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (label : Fin sspTableau.count) (_ _ : Unit) (u : Values ℝ (n * n)) : Except Refusal (Values ℝ (n * n)) :=
  (checkedStage h method epsilon dt (label.val + 1) u).map Prod.fst

/-- The selected complete step runs the shared SSPRK3 tableau with a fallible FE action. -/
def checkedSSPRK3 (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (u : Values ℝ (n * n)) : Except Refusal (_root_.Vector (Values ℝ (n * n)) (sspTableau.count + 1)) :=
  FV.runTableau.evaluate sspTableau (fun _ _ _ => ()) (stageFE h method epsilon dt)
    (fun _ a l b r => pure (convexBlend h a l b r)) () () u sspTableau.count le_rfl

private theorem convexCoefficients (label : Fin sspTableau.count) {a b : ℝ}
    {l r : Fin (label.val + 1)} (op : sspTableau.instruction label = .blend a l b r) :
    0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 := by
  fin_cases label <;> simp [sspTableau, FV.ssprk3Tableau] at op
  all_goals rcases op with ⟨rfl, _, rfl, _⟩
  all_goals norm_num [Scalar.threeQuarters, Scalar.quarter, Scalar.third, Scalar.twoThirds]

/-- All produced slots of a successful selected SSPRK3 step preserve mass and the entropy bound. -/
theorem checkedSSPRK3_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon dt : ℝ)
    (u : Values ℝ (n * n)) {out : _root_.Vector (Values ℝ (n * n)) (sspTableau.count + 1)}
    (accepted : checkedSSPRK3 h method epsilon dt u = .ok out) (i : Fin (sspTableau.count + 1)) :
    entropy (geometry h).volume out[i].get ≤ entropy (geometry h).volume u.get ∧ amount h out[i] = amount h u := by
  exact FV.evaluateTableau_except_related (T := Unit) (U := Unit)
    sspTableau sspTableau (fun _ _ _ => ()) (fun _ _ _ => ())
    (stageFE h method epsilon dt) (fun _ _ _ (_ : Unit) => ())
    (fun _ a l b r => pure (convexBlend h a l b r)) (fun _ _ _ _ _ => ())
    () () () () u ()
    (fun v _ => entropy (geometry h).volume v.get ≤ entropy (geometry h).volume u.get ∧ amount h v = amount h u)
    ⟨le_rfl, rfl⟩
    (by
      intro k hl _ xs _ before
      cases instruction : sspTableau.instruction ⟨k, hl⟩ with
      | fe offset input =>
        refine ⟨rfl, fun v ok => ?_⟩
        change (checkedStage h method epsilon dt (k+1) xs[input]).map Prod.fst = .ok v at ok
        cases result : checkedStage h method epsilon dt (k + 1) xs[input] with
        | error why => rw [result] at ok; contradiction
        | ok frame =>
          simp only [result, Except.map, Except.ok.injEq] at ok
          subst v
          have stage := checkedStage_sound h method epsilon dt (k + 1) xs[input] result
          exact ⟨stage.1.trans (before input).1, stage.2.trans (before input).2⟩
      | blend a l b r =>
        refine ⟨rfl, rfl, fun v ok => ?_⟩
        change Except.ok (convexBlend h a xs[l] b xs[r]) = .ok v at ok
        cases ok
        obtain ⟨ha, hb, total⟩ := convexCoefficients ⟨k, hl⟩ instruction
        have blend := blend_sound h a b xs[l] xs[r] ha hb total
        constructor
        · calc
            _ ≤ a * entropy (geometry h).volume xs[l].get + b * entropy (geometry h).volume xs[r].get := blend.1
            _ ≤ a * entropy (geometry h).volume u.get + b * entropy (geometry h).volume u.get :=
              add_le_add (mul_le_mul_of_nonneg_left (before l).1 ha) (mul_le_mul_of_nonneg_left (before r).1 hb)
            _ = _ := by rw [← add_mul, total, one_mul]
        · rw [blend.2, (before l).2, (before r).2, ← add_mul, total, one_mul])
    sspTableau.count le_rfl le_rfl out accepted i

end CFDLean.Exec.FV.Contracts.Entropy.Cartesian

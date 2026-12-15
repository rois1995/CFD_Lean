import CFDLean.Entropy.Scalar.FluxCriterion
import CFDLean.Exec.FV.Contracts.Entropy.SharedFaces
import CFDLean.Exec.FV.Contracts.Entropy.SSP
import CFDLean.Exec.FV.TableauRelation

/-! Exact entropy selection for one shared periodic stage, with a conservative fallback. -/

namespace CFDLean.Exec.FV.Contracts.Entropy

open CFDLean.Scalar.FiniteVolume
open CFDLean.Exec.FV1D (TimeIntegrator)
open FV1D.Compatibility
open scoped BigOperators CFDLean.Exec.E1 CFDLean.Exec.E1.E1M

inductive StageDecision where
  | highOrder
  | firstOrder (why : FluxRefusal)
  deriving Repr, DecidableEq

def candidateGuard {α : Type} [Scalar α] [LinearOrder α] {n : Nat}
    (ratio : α) (u face : Fin n → α) : Except FluxRefusal Unit :=
  let g := arrayGrid n
  let margin := (List.ofFn (dissipationAt g u face)).sum
  if margin < 0 then .error .negativeProductionMargin
  else if ratio * (List.ofFn (divergenceSquareAt g face)).sum > Scalar.two * margin then
    .error .quadraticRemainder
  else .ok ()

/-- Select the whole periodic FE stage. The mass transfer is shared by the two incident cells. -/
def selectCandidate {α : Type} [Scalar α] [LinearOrder α]
    (dx dt : α) (slot : Nat) (u : Array α)
    (tryCandidate : Unit → Except FluxRefusal (Unit → Array α)) :
    Except Refusal (Array α × StageDecision) := do
  checkInputs dx dt u
  match tryCandidate () with
  | .ok advance => return (advance (), .highOrder)
  | .error why =>
    match checkedFirstOrderStage dx dt slot u with
    | .ok (fallback, ()) => return (fallback, .firstOrder why)
    | .error refusal => throw { refusal with highOrder := some why }

def checkedHighOrderStage {α : Type} [Scalar α] [LinearOrder α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon dx dt : α) (slot : Nat) (u : Array α) :
    Except Refusal (Array α × StageDecision) := do
  checkInputs dx dt u
  if method = .wenoJS5 ∧ epsilon ≤ 0 then throw ⟨slot, .invalidRegularization, none⟩
  selectCandidate dx dt slot u fun _ => do
    let faces := candidateFaces method epsilon dx u
    candidateGuard (dt / dx) (fun i => u[i.val]) faces.get
    return fun _ => candidateAdvance method epsilon dx dt u faces

def checkedHighOrder {α : Type} [Scalar α] [LinearOrder α] [ScalarSign α] [∀ n, OfNat α n]
    (schedule : TimeIntegrator) (method : Method) (epsilon dx dt : α) (u : Array α) :
    Except Refusal (CheckedSchedule α StageDecision) :=
  runCheckedTableau schedule dx dt (checkedHighOrderStage method epsilon dx dt) u

def stateEntropy {α : Type} [_root_.Field α] (dx : α) (u : Array α) : α :=
  dx * (u.map quadraticEntropy).sum

def stateMass {α : Type} [_root_.Field α] (dx : α) (u : Array α) : α :=
  dx * u.sum

def SoundUpdate {α : Type} [_root_.Field α] [LinearOrder α] (dx : α) (input output : Array α) : Prop :=
  output.size = input.size ∧ stateEntropy dx output ≤ stateEntropy dx input ∧ stateMass dx output = stateMass dx input

private theorem entropy_ofFn {α : Type} [_root_.Field α] {n : Nat} (dx : α) (u : Fin n → α) :
    stateEntropy dx (Array.ofFn u) = weightedEntropy dx u := by
  simp only [stateEntropy, weightedEntropy, Array.map_ofFn, ← Array.sum_toList, Array.toList_ofFn,
    List.sum_ofFn, Function.comp_apply]

private theorem mass_ofFn {α : Type} [_root_.Field α] {n : Nat} (dx : α) (u : Fin n → α) :
    stateMass dx (Array.ofFn u) = weightedMass dx u := by
  simp only [stateMass, weightedMass, ← Array.sum_toList, Array.toList_ofFn, List.sum_ofFn]

private theorem stateEntropy_values {α : Type} [_root_.Field α] (dx : α) (u : Array α) :
    stateEntropy dx u = weightedEntropy dx (fun i : Fin u.size => u[i.val]) :=
  (congrArg (stateEntropy dx) Array.ofFn_getElem).symm.trans (entropy_ofFn dx _)

private theorem stateMass_values {α : Type} [_root_.Field α] (dx : α) (u : Array α) :
    stateMass dx u = weightedMass dx (fun i : Fin u.size => u[i.val]) :=
  (congrArg (stateMass dx) Array.ofFn_getElem).symm.trans (mass_ofFn dx _)

private theorem inputs_sound {α : Type} [Scalar α] [LinearOrder α]
    (dx dt : α) (u : Array α) (passed : checkInputs dx dt u = .ok ()) : 0 < dx ∧ 0 ≤ dt := by
  by_contra! h
  rcases le_or_gt dx 0 with hw | hw
  · simp [checkInputs, hw] at passed
  · have ht := h hw
    simp [checkInputs, not_le.mpr hw, ht] at passed

theorem candidateGuard_sound {n : Nat} (ratio : ℝ) (u face : Fin n → ℝ)
    (passed : candidateGuard ratio u face = .ok ()) :
    0 ≤ dissipationMargin (arrayGrid n) u face ∧
      ratio * divergenceSquares (arrayGrid n) face ≤ 2 * dissipationMargin (arrayGrid n) u face := by
  have shape : candidateGuard ratio u face =
    (if dissipationMargin (arrayGrid n) u face < 0 then Except.error FluxRefusal.negativeProductionMargin
     else if ratio * divergenceSquares (arrayGrid n) face > 2 * dissipationMargin (arrayGrid n) u face
       then Except.error FluxRefusal.quadraticRemainder else Except.ok ()) := by
    simp only [candidateGuard, List.sum_ofFn, dissipationMargin, divergenceSquares]
    rfl
  rw [shape] at passed
  split at passed
  · contradiction
  · rename_i hMargin
    split at passed
    · contradiction
    · rename_i hRemainder
      exact ⟨le_of_not_gt hMargin, le_of_not_gt hRemainder⟩

private theorem firstOrder_sound (dx dt : ℝ) (u : Array ℝ) (slot : Nat) {out : Array ℝ × Unit}
    (success : checkedFirstOrderStage dx dt slot u = .ok out) :
    SoundUpdate dx u out.1 := by
  cases hInputs : checkInputs dx dt u with
  | error why => simp [checkedFirstOrderStage, hInputs, bind, Except.bind] at success
  | ok checked =>
    cases checked
    have facts := inputs_sound dx dt u hInputs
    by_cases hCfl : firstOrderAdmitted dx dt u = true
    · simp [checkedFirstOrderStage, hInputs, hCfl, bind, Except.bind] at success
      subst out
      have cert := firstOrder_total_entropy dx dt u facts.1 facts.2 (firstOrderAdmitted_sound dx dt u hCfl)
      have repr : uniformBurgersFirstOrder dx dt u = Array.ofFn (firstOrderCell dx dt u) :=
        (represents_iff_eq_ofFn _ _).1 ⟨uniformBurgersFirstOrder_size .., fun _ => rfl⟩
      refine ⟨uniformBurgersFirstOrder_size .., ?_, ?_⟩
      · rw [repr, entropy_ofFn, stateEntropy_values]
        exact cert.1
      · rw [repr, mass_ofFn, stateMass_values]
        exact cert.2
    · simp [checkedFirstOrderStage, hInputs, hCfl, bind, Except.bind] at success

private theorem highOrder_sound (method : Method) (epsilon dx dt : ℝ) (u : Array ℝ)
    (faces : _root_.Vector ℝ u.size) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (accepted : candidateGuard (dt / dx) (fun i => u[i.val]) faces.get = .ok ()) :
    SoundUpdate dx u (candidateAdvance method epsilon dx dt u faces) := by
  have candidate : candidateAdvance method epsilon dx dt u faces =
      Array.ofFn (conservativeUpdate (arrayGrid u.size) (dt / dx) (fun i => u[i.val]) faces.get) :=
    (represents_iff_eq_ofFn _ _).1 ⟨candidateAdvance_size ..,
      fun i => candidateAdvance_real method epsilon dx dt u faces i⟩
  let g := arrayGrid u.size
  let values : Fin u.size → ℝ := fun i => u[i.val]
  let ratio := dt / dx
  have enough := (candidateGuard_sound ratio values faces.get accepted).2
  have hRatio : 0 ≤ ratio := div_nonneg hdt hdx.le
  have bound := candidate_entropy g dx ratio values faces.get hdx hRatio enough
  have mass := conservativeUpdate_mass g dx ratio values faces.get
  refine ⟨candidateAdvance_size method epsilon dx dt u faces, ?_, ?_⟩
  · rw [candidate, entropy_ofFn, stateEntropy_values]
    exact bound
  · rw [candidate, mass_ofFn, stateMass_values]
    exact mass

theorem checked_step_sound (method : Method) (epsilon dx dt : ℝ) (slot : Nat) (u : Array ℝ)
    {out : Array ℝ × StageDecision} (success : checkedHighOrderStage method epsilon dx dt slot u = .ok out) :
    SoundUpdate dx u out.1 := by
  cases hInputs : checkInputs dx dt u with
  | error why => simp [checkedHighOrderStage, hInputs, bind, Except.bind] at success
  | ok checked =>
    cases checked
    have facts := inputs_sound dx dt u hInputs
    by_cases bad : method = .wenoJS5 ∧ epsilon ≤ 0
    · simp [checkedHighOrderStage, hInputs, bad, bind, Except.bind] at success
    · let faces := candidateFaces method epsilon dx u
      cases hGuard : candidateGuard (dt / dx) (fun i => u[i.val]) (candidateFaces method epsilon dx u).get with
      | ok result =>
        cases result
        simp [checkedHighOrderStage, hInputs, bad, selectCandidate, hGuard,
          bind, Except.bind, pure, Except.pure] at success
        subst out
        exact highOrder_sound method epsilon dx dt u faces facts.1 facts.2 hGuard
      | error why =>
        cases hFallback : checkedFirstOrderStage dx dt slot u with
        | error reason =>
          simp [checkedHighOrderStage, hInputs, bad, selectCandidate, hGuard, hFallback,
            bind, Except.bind] at success
        | ok fallback =>
          obtain ⟨v, _⟩ := fallback
          simp [checkedHighOrderStage, hInputs, bad, selectCandidate, hGuard, hFallback,
            bind, Except.bind, pure, Except.pure] at success
          subst out
          exact firstOrder_sound dx dt u slot hFallback


private theorem blend_sound (dx : ℝ) (original left right : Array ℝ) (a b : ℝ)
    (hdx : 0 ≤ dx) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    (hleft : SoundUpdate dx original left) (hright : SoundUpdate dx original right) :
    SoundUpdate dx original (axpby a left b right) := by
  let l : Fin original.size → ℝ := fun i => left[i.val]'(by rw [hleft.1]; exact i.isLt)
  let r : Fin original.size → ℝ := fun i => right[i.val]'(by rw [hright.1]; exact i.isLt)
  have leftRepr : Represents left l := ⟨hleft.1, fun _ => rfl⟩
  have rightRepr : Represents right r := ⟨hright.1, fun _ => rfl⟩
  have outRepr : Represents (axpby a left b right) (fun i => a * l i + b * r i) :=
    axpby_refines a b leftRepr rightRepr
  have leftEq := (represents_iff_eq_ofFn left l).1 leftRepr
  have rightEq := (represents_iff_eq_ofFn right r).1 rightRepr
  have outEq := (represents_iff_eq_ofFn (axpby a left b right) (fun i => a * l i + b * r i)).1 outRepr
  have energyLeft : stateEntropy dx left = weightedEntropy dx l :=
    (congrArg (stateEntropy dx) leftEq).trans (entropy_ofFn dx l)
  have energyRight : stateEntropy dx right = weightedEntropy dx r :=
    (congrArg (stateEntropy dx) rightEq).trans (entropy_ofFn dx r)
  have massLeft : stateMass dx left = weightedMass dx l :=
    (congrArg (stateMass dx) leftEq).trans (mass_ofFn dx l)
  have massRight : stateMass dx right = weightedMass dx r :=
    (congrArg (stateMass dx) rightEq).trans (mass_ofFn dx r)
  refine ⟨outRepr.1, ?_, ?_⟩
  · rw [outEq, entropy_ofFn]
    calc
      _ ≤ dx * (∑ i, (a * quadraticEntropy (l i) + b * quadraticEntropy (r i))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => quadratic_blend_le a b (l i) (r i) ha hb sum) hdx
      _ = a * weightedEntropy dx l + b * weightedEntropy dx r := by
        simp only [weightedEntropy, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      _ ≤ a * stateEntropy dx original + b * stateEntropy dx original := by
        rw [← energyLeft, ← energyRight]
        exact add_le_add (mul_le_mul_of_nonneg_left hleft.2.1 ha) (mul_le_mul_of_nonneg_left hright.2.1 hb)
      _ = _ := by rw [← add_mul, sum, one_mul]
  · rw [outEq, mass_ofFn]
    calc
      _ = a * weightedMass dx l + b * weightedMass dx r := by
        simp only [weightedMass, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      _ = _ := by rw [← massLeft, ← massRight, hleft.2.2, hright.2.2, ← add_mul, sum, one_mul]

private theorem blend_coefficients (method : TimeIntegrator) (label : Fin (tableau (α := ℝ) method).count)
    {a b : ℝ} {left right : Fin (label.val + 1)}
    (op : (tableau method).instruction label = .blend a left b right) : 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 := by
  cases method
  all_goals
    fin_cases label <;>
      simp [tableau, FV.feTableau, FV.ssprk2Tableau, FV.ssprk3Tableau] at op
  all_goals rcases op with ⟨rfl, _, rfl, _⟩
  all_goals norm_num [Scalar.half, Scalar.threeQuarters, Scalar.quarter, Scalar.third, Scalar.twoThirds]

private theorem checkedFrames_sound (schedule : TimeIntegrator) (method : Method) (epsilon dx dt : ℝ)
    (u : Array ℝ) (hdx : 0 < dx)
    {frames : _root_.Vector (CheckedState ℝ StageDecision) ((tableau (α := ℝ) schedule).count + 1)}
    (accepted : evaluateChecked (tableau schedule) (checkedHighOrderStage method epsilon dx dt) u = .ok frames)
    (i : Fin ((tableau (α := ℝ) schedule).count + 1)) : SoundUpdate dx u frames[i].values := by
  let tab := tableau (α := ℝ) schedule
  exact FV.evaluateTableau_except_related (T := Unit) (U := Unit)
    tab tab (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun label _ _ state => checkedEulerAction (checkedHighOrderStage method epsilon dx dt) label state)
    (fun _ _ _ (_ : Unit) => ())
    (fun _ a l b r => pure (checkedBlendAction a l b r))
    (fun _ _ _ _ _ => ())
    () () () () ⟨u, none⟩ () (fun state _ => SoundUpdate dx u state.values)
    ⟨rfl, le_refl _, rfl⟩
    (by
      intro k hl hr xs ys previous
      cases op : tab.instruction ⟨k, hl⟩ with
      | fe offset input =>
        refine ⟨rfl, fun z ok => ?_⟩
        cases step : checkedHighOrderStage method epsilon dx dt (k+1) xs[input.val].values with
        | error why => simp [checkedEulerAction, step, bind, Except.bind] at ok
        | ok out =>
          simp [checkedEulerAction, step, bind, Except.bind, pure, Except.pure] at ok
          subst z
          have before := previous input
          have after := checked_step_sound method epsilon dx dt (k+1) xs[input.val].values step
          exact ⟨after.1.trans before.1, after.2.1.trans before.2.1, after.2.2.trans before.2.2⟩
      | blend a l b r =>
        refine ⟨rfl, rfl, fun z ok => ?_⟩
        change Except.ok (checkedBlendAction a xs[l] b xs[r]) = Except.ok z at ok
        cases ok
        have coeff := blend_coefficients schedule ⟨k, hl⟩ op
        exact blend_sound dx u xs[l].values xs[r].values a b hdx.le
          coeff.1 coeff.2.1 coeff.2.2 (previous l) (previous r))
    tab.count (Nat.le_refl _) (Nat.le_refl _) frames accepted i

theorem checked_schedule_sound (schedule : TimeIntegrator) (method : Method) (epsilon dx dt : ℝ) (u : Array ℝ)
    {out : CheckedSchedule ℝ StageDecision} (accepted : checkedHighOrder schedule method epsilon dx dt u = .ok out) :
    SoundUpdate dx u out.result := by
  cases hInputs : checkInputs dx dt u with
  | error why => simp [checkedHighOrder, runCheckedTableau, hInputs, bind, Except.bind] at accepted
  | ok checked =>
    cases checked
    have facts := inputs_sound dx dt u hInputs
    cases heval : evaluateChecked (tableau schedule) (checkedHighOrderStage method epsilon dx dt) u with
    | error why =>
      simp [checkedHighOrder, runCheckedTableau, hInputs, heval, bind, Except.bind] at accepted
    | ok stages =>
      simp [checkedHighOrder, runCheckedTableau, hInputs, heval, bind, Except.bind, pure, Except.pure] at accepted
      subst out
      exact checkedFrames_sound schedule method epsilon dx dt u facts.1 heval (tableau schedule).output

end CFDLean.Exec.FV.Contracts.Entropy

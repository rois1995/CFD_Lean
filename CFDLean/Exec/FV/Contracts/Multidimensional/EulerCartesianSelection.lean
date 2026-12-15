import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianArithmetic
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianBranches

/-! Audit the ordinary short-circuit choices over the raw reconstructed Euler states. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Values Area)
open CartesianEuler (State)

variable {p n : Nat}

def auditEulerCartesianChoices (gamma : Eval p) (states : Array (State (Eval p))) : Except Refusal Bool :=
  states.allM (intervalEulerCartesianDecision gamma)

private theorem list_choices_sound {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    {xs : List (State (Eval p))} {ys : List (State ℝ)} (states : List.Forall₂ EulerCartesianFits xs ys)
    {b : Bool} (success : xs.allM (intervalEulerCartesianDecision gamma) = .ok b) :
    xs.all (intervalEulerCartesianValid gamma) = b ∧ ys.all (realEulerCartesianValid g) = b := by
  induction states generalizing b with
  | nil =>
    cases success
    exact ⟨rfl, rfl⟩
  | @cons x y xs ys fit held ih =>
    cases h : intervalEulerCartesianDecision gamma x with
    | error msg => simp [List.allM, h, bind, Except.bind] at success
    | ok selected =>
      have exactDecision := intervalEulerCartesianDecision_sound hg fit h
      have intervalDecision : intervalEulerCartesianValid gamma x = selected := by
        simp [intervalEulerCartesianValid, h, Except.toOption]
      cases selected
      · simp only [List.allM, h, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
        simp [List.all_cons, intervalDecision, ← exactDecision, ← success]
      · have rest : xs.allM (intervalEulerCartesianDecision gamma) = .ok b := by
          simpa only [List.allM, h, bind, Except.bind] using success
        have tail := ih rest
        simp [List.all_cons, intervalDecision, ← exactDecision, tail.1, tail.2]

theorem auditEulerCartesianChoices_sound {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    {xs : Array (State (Eval p))} {ys : Array (State ℝ)} (states : ArrayRel EulerCartesianFits xs ys)
    {b : Bool} (success : auditEulerCartesianChoices gamma xs = .ok b) :
    xs.all (intervalEulerCartesianValid gamma) = b ∧ ys.all (realEulerCartesianValid g) = b := by
  have relation : List.Forall₂ EulerCartesianFits xs.toList ys.toList := by
    refine List.forall₂_iff_get.mpr ⟨by simpa only [Array.length_toList] using states.size_eq, ?_⟩
    intro i hi hj
    simpa only [List.get_eq_getElem, Array.getElem_toList] using
      states.cell i (by simpa only [Array.length_toList] using hi) (by simpa only [Array.length_toList] using hj)
  have scanned : xs.toList.allM (intervalEulerCartesianDecision gamma) = .ok b := by
    simpa only [Array.allM_toList, auditEulerCartesianChoices] using success
  simpa only [Array.all_toList] using list_choices_sound hg relation scanned

private theorem toArray_related {X Y : Type} {rel : X → Y → Prop} {d : Nat} {xs : Values X d} {ys : Values Y d}
    (points : RelatedValues rel xs ys) : ArrayRel rel xs.toArray ys.toArray := by
  refine ⟨by simp, ?_⟩
  intro i hi hj
  simpa only [Fin.getElem_fin, Vector.getElem_toArray] using points ⟨i, by simpa using hi⟩

def eulerCartesianWenoSelect {α : Type} (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (valid : State α → Bool) (u : Values (State α) (n * n))
    (raw : Values (EulerFacePoints α) (2 * (n * n))) :
    Values (EulerFacePoints α) (2 * (n * n)) :=
  Vector.ofFn fun f =>
    let face := grid.interior[f]
    let left := (raw.get f).1
    let right := (raw.get f).2
    (if left.toArray.all valid then left else Vector.replicate 3 u[face.owner],
     if right.toArray.all valid then right else Vector.replicate 3 u[face.neighbor])

theorem eulerCartesianWenoSelect_eq_shared {α : Type} [Scalar α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0) (valid : State α → Bool) (epsilon : α)
    (rule : CartesianWeno.Quadrature α) (u : Values (State α) (n * n)) :
    eulerCartesianWenoSelect grid valid u (eulerCartesianWenoCandidates grid epsilon rule u) =
      CartesianWeno.faceSamples grid (CartesianEuler.components α) valid epsilon rule u := by
  apply Vector.ext
  intro i hi
  simp only [eulerCartesianWenoSelect, CartesianWeno.faceSamples, Vector.getElem_ofFn,
    eulerCartesianWenoCandidates, ofFn_get, CartesianWeno.sideSamples]
  rfl

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}

theorem eulerCartesianWenoCandidates_related {epsilon : Eval p} {e : ℝ} (he : epsilon.Fits e)
    (geometry : GeometryRelation Eval.Fits left right)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule) {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)}
    (held : RelatedValues EulerCartesianFits u v) :
    RelatedValues (fun x y => RelatedValues EulerCartesianFits x.1 y.1 ∧ RelatedValues EulerCartesianFits x.2 y.2)
      (eulerCartesianWenoCandidates left epsilon rule u) (eulerCartesianWenoCandidates right e exactRule v) := by
  intro f
  simp only [eulerCartesianWenoCandidates, Fin.getElem_fin, Vector.getElem_ofFn]
  have normal := normalTraces_related (eulerCartesianComponents_related p) geometry he held
  exact ⟨sideCandidates_related (eulerCartesianComponents_related p) he quadrature (fun i => (normal i).1) f,
    sideCandidates_related (eulerCartesianComponents_related p) he quadrature (fun i => (normal i).2) f⟩

def auditEulerWenoSides (gamma : Eval p) (raw : Values (EulerFacePoints (Eval p)) (2 * (n * n))) :
    Except Refusal (Array (Bool × Bool)) :=
  auditEvery fun f => do
    let l ← auditEulerCartesianChoices gamma (raw.get f).1.toArray
    let r ← auditEulerCartesianChoices gamma (raw.get f).2.toArray
    return (l, r)

theorem eulerCartesianWenoSelect_related {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    (geometry : GeometryRelation Eval.Fits left right)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {raw : Values (EulerFacePoints (Eval p)) (2 * (n * n))} {exact : Values (EulerFacePoints ℝ) (2 * (n * n))}
    (points : RelatedValues (fun x y => RelatedValues EulerCartesianFits x.1 y.1 ∧ RelatedValues EulerCartesianFits x.2 y.2)
      raw exact) {out} (branch : auditEulerWenoSides (n := n) gamma raw = .ok out) :
    RelatedValues (fun x y => RelatedValues EulerCartesianFits x.1 y.1 ∧ RelatedValues EulerCartesianFits x.2 y.2)
      (eulerCartesianWenoSelect left (intervalEulerCartesianValid gamma) u raw)
      (eulerCartesianWenoSelect right (realEulerCartesianValid g) v exact) := by
  intro f
  obtain ⟨⟨l, r⟩, scanned⟩ := auditEvery_sound branch f
  change (do
    let a ← auditEulerCartesianChoices gamma (raw.get f).1.toArray
    let b ← auditEulerCartesianChoices gamma (raw.get f).2.toArray
    pure (a, b)) = .ok (l, r) at scanned
  cases h₁ : auditEulerCartesianChoices gamma (raw.get f).1.toArray with
  | error msg => simp [h₁, bind, Except.bind] at scanned
  | ok c₁ =>
    cases h₂ : auditEulerCartesianChoices gamma (raw.get f).2.toArray with
    | error msg => simp [h₁, h₂, bind, Except.bind] at scanned
    | ok c₂ =>
      have l := auditEulerCartesianChoices_sound hg (toArray_related (points f).1) h₁
      have r := auditEulerCartesianChoices_sound hg (toArray_related (points f).2) h₂
      change (raw.get f).1.toArray.all _ = c₁ ∧ (exact.get f).1.toArray.all _ = c₁ at l
      change (raw.get f).2.toArray.all _ = c₂ ∧ (exact.get f).2.toArray.all _ = c₂ at r
      have owner : EulerCartesianFits (u.get left.interior[f].owner) (v.get right.interior[f].owner) := by
        rw [← geometry.owner f]
        exact held left.interior[f].owner
      have neighbor : EulerCartesianFits (u.get left.interior[f].neighbor) (v.get right.interior[f].neighbor) := by
        rw [← geometry.neighbor f]
        exact held left.interior[f].neighbor
      simp only [eulerCartesianWenoSelect, Fin.getElem_fin, Vector.getElem_ofFn]
      constructor
      · change RelatedValues EulerCartesianFits
          (if (raw.get f).1.toArray.all (intervalEulerCartesianValid gamma) then _ else _)
          (if (exact.get f).1.toArray.all (realEulerCartesianValid g) then _ else _)
        rw [l.1, l.2]
        cases c₁
        · intro j
          simp only [Bool.false_eq_true, ite_false, Fin.getElem_fin, Vector.getElem_replicate]
          exact owner
        · exact (points f).1
      · change RelatedValues EulerCartesianFits
          (if (raw.get f).2.toArray.all (intervalEulerCartesianValid gamma) then _ else _)
          (if (exact.get f).2.toArray.all (realEulerCartesianValid g) then _ else _)
        rw [r.1, r.2]
        cases c₂
        · intro j
          simp only [Bool.false_eq_true, ite_false, Fin.getElem_fin, Vector.getElem_replicate]
          exact neighbor
        · exact (points f).2

end CFDLean.Exec.FV.Contracts.Multidimensional

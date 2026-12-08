import CFDLean.Exec.FV.Tableau

namespace CFDLean.Exec.FV

/-- Related operands and coefficients give related results at the same labelled slots. -/
theorem evaluateTableau_related {α β T U X Y : Type}
    (left : ShuOsherTableau α) (right : ShuOsherTableau β)
    (timeLeft : α → T → T → T) (timeRight : β → U → U → U)
    (feLeft : FEAction Id (Fin left.count) T X) (feRight : FEAction Id (Fin right.count) U Y)
    (blendLeft : BlendAction Id (Fin left.count) α X)
    (blendRight : BlendAction Id (Fin right.count) β Y)
    (t dt : T) (s ds : U) (x : X) (y : Y) (rel : X → Y → Prop)
    (initial : rel x y)
    (action : ∀ (k : Nat) (hl : k < left.count) (hr : k < right.count)
      (xs : Vector X (k + 1)) (ys : Vector Y (k + 1)),
      (∀ i : Fin (k + 1), rel xs[i] ys[i]) →
      match left.instruction ⟨k, hl⟩, right.instruction ⟨k, hr⟩ with
      | .fe a i, .fe b j =>
        i = j ∧ rel (feLeft ⟨k, hl⟩ (timeLeft a t dt) dt xs[i])
          (feRight ⟨k, hr⟩ (timeRight b s ds) ds ys[j])
      | .blend a i b j, .blend c l d r =>
        i = l ∧ j = r ∧ rel (blendLeft ⟨k, hl⟩ a xs[i] b xs[j])
          (blendRight ⟨k, hr⟩ c ys[l] d ys[r])
      | _, _ => False)
    (n : Nat) (hl : n ≤ left.count) (hr : n ≤ right.count) (i : Fin (n + 1)) :
    rel (Id.run (runTableau.evaluate left timeLeft feLeft blendLeft t dt x n hl))[i]
      (Id.run (runTableau.evaluate right timeRight feRight blendRight s ds y n hr))[i] := by
  induction n with
  | zero =>
    have : i = 0 := Fin.ext (by omega)
    subst i
    exact initial
  | succ k ih =>
    let xs := Id.run (runTableau.evaluate left timeLeft feLeft blendLeft t dt x k
      (Nat.le_trans (Nat.le_succ k) hl))
    let ys := Id.run (runTableau.evaluate right timeRight feRight blendRight s ds y k
      (Nat.le_trans (Nat.le_succ k) hr))
    have earlier : ∀ j : Fin (k + 1), rel xs[j] ys[j] :=
      ih _ _
    have latest := action k hl hr xs ys earlier
    cases lh : left.instruction ⟨k, hl⟩ <;> cases rh : right.instruction ⟨k, hr⟩ <;>
      simp only [lh, rh] at latest
    all_goals
      first
      | exact False.elim latest
      | simp only [runTableau.evaluate, pure, bind, Id.instMonad, lh, rh, Id.run]
        by_cases h : i.val < k + 1
        · simpa only [Fin.getElem_fin, Vector.getElem_push_lt h, xs, ys, Id.run] using
            earlier ⟨i.val, h⟩
        · have hlast : i.val = k + 1 := by omega
          first
          | simpa only [Fin.getElem_fin, hlast, Vector.getElem_push_eq, xs, ys, Id.run] using latest.2
          | simpa only [Fin.getElem_fin, hlast, Vector.getElem_push_eq, xs, ys, Id.run] using latest.2.2

/-- A successful audited evaluation relates every slot to the pure reference.
The action witnesses consume the successful result of the corresponding action. -/
theorem evaluateTableau_except_related {ε α β T U X Y : Type}
    (left : ShuOsherTableau α) (right : ShuOsherTableau β)
    (timeLeft : α → T → T → T) (timeRight : β → U → U → U)
    (feLeft : FEAction (Except ε) (Fin left.count) T X)
    (feRight : FEAction Id (Fin right.count) U Y)
    (blendLeft : BlendAction (Except ε) (Fin left.count) α X)
    (blendRight : BlendAction Id (Fin right.count) β Y)
    (t dt : T) (s ds : U) (x : X) (y : Y) (rel : X → Y → Prop)
    (initial : rel x y)
    (action : ∀ (k : Nat) (hl : k < left.count) (hr : k < right.count)
      (xs : Vector X (k + 1)) (ys : Vector Y (k + 1)),
      (∀ i : Fin (k + 1), rel xs[i] ys[i]) →
      match left.instruction ⟨k, hl⟩, right.instruction ⟨k, hr⟩ with
      | .fe a i, .fe b j =>
        i = j ∧ ∀ z, feLeft ⟨k, hl⟩ (timeLeft a t dt) dt xs[i] = .ok z →
          rel z (feRight ⟨k, hr⟩ (timeRight b s ds) ds ys[j])
      | .blend a i b j, .blend c l d r =>
        i = l ∧ j = r ∧ ∀ z, blendLeft ⟨k, hl⟩ a xs[i] b xs[j] = .ok z →
          rel z (blendRight ⟨k, hr⟩ c ys[l] d ys[r])
      | _, _ => False)
    (n : Nat) (hl : n ≤ left.count) (hr : n ≤ right.count) (out : Vector X (n + 1))
    (ok : runTableau.evaluate left timeLeft feLeft blendLeft t dt x n hl = .ok out)
    (i : Fin (n + 1)) :
    rel out[i] (Id.run (runTableau.evaluate right timeRight feRight blendRight s ds y n hr))[i] := by
  induction n with
  | zero =>
    have : i = 0 := Fin.ext (by omega)
    subst i
    change Except.ok #v[x] = .ok out at ok
    cases ok
    exact initial
  | succ k ih =>
    let ys := Id.run (runTableau.evaluate right timeRight feRight blendRight s ds y k
      (Nat.le_trans (Nat.le_succ k) hr))
    cases previous : runTableau.evaluate left timeLeft feLeft blendLeft t dt x k
        (Nat.le_trans (Nat.le_succ k) hl) with
    | error err =>
      simp only [runTableau.evaluate, bind, Except.bind, previous] at ok
      cases ok
    | ok xs =>
      have earlier : ∀ j : Fin (k + 1), rel xs[j] ys[j] := ih _ _ xs previous
      have latest := action k hl hr xs ys earlier
      cases lh : left.instruction ⟨k, hl⟩ <;> cases rh : right.instruction ⟨k, hr⟩ <;>
        simp only [lh, rh] at latest
      case fe.fe a input b refInput =>
        simp only [runTableau.evaluate, bind, Except.bind, previous, lh] at ok
        cases stage : feLeft ⟨k, hl⟩ (timeLeft a t dt) dt xs[input] with
        | error err => rw [stage] at ok; cases ok
        | ok z =>
          have related := latest.2 z stage
          rw [stage] at ok
          change Except.ok (xs.push z) = Except.ok out at ok
          cases ok
          simp only [runTableau.evaluate, pure, bind, Id.instMonad, rh, Id.run]
          by_cases h : i.val < k + 1
          · simpa only [Fin.getElem_fin, Vector.getElem_push_lt h, ys, Id.run] using earlier ⟨i.val, h⟩
          · have hlast : i.val = k + 1 := by omega
            simpa only [Fin.getElem_fin, hlast, Vector.getElem_push_eq, ys, Id.run] using related
      case blend.blend a l b r c refL d refR =>
        simp only [runTableau.evaluate, bind, Except.bind, previous, lh] at ok
        cases stage : blendLeft ⟨k, hl⟩ a xs[l] b xs[r] with
        | error err => rw [stage] at ok; cases ok
        | ok z =>
          have related := latest.2.2 z stage
          rw [stage] at ok
          change Except.ok (xs.push z) = Except.ok out at ok
          cases ok
          simp only [runTableau.evaluate, pure, bind, Id.instMonad, rh, Id.run]
          by_cases h : i.val < k + 1
          · simpa only [Fin.getElem_fin, Vector.getElem_push_lt h, ys, Id.run] using earlier ⟨i.val, h⟩
          · have hlast : i.val = k + 1 := by omega
            simpa only [Fin.getElem_fin, hlast, Vector.getElem_push_eq, ys, Id.run] using related

end CFDLean.Exec.FV

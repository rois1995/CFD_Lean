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

end CFDLean.Exec.FV

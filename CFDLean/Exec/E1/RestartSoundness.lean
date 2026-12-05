import CFDLean.Exec.E1.RestartChecker

namespace CFDLean.Exec.E1.Restart

open CFDLean.Time
open Interval (Method)

theorem exact_local_defect {n : Nat} [NeZero n] (method : Method) (dx dt : ℚ)
    (u v : Fin n → ℚ) :
    (defect method dx dt u v : ℝ) = l1Distance (realStep method dx dt (real u)) (real v) := by
  rw [defect, cast_distance, cast_ratStep]

inductive PrefixSound {n : Nat} [NeZero n] (method : Method) (dxWord : Float)
    (dx budget : ℚ) : Array Float → (Fin n → ℝ) → List Record → List Prefix → Prop
  | nil : PrefixSound method dxWord dx budget before q [] []
  | cons {before : Array Float} {q : Fin n → ℝ} {s : Record} {p : Prefix} {t : ℚ}
      {tail : List Record} {reports : List Prefix}
      (dt : value s.dt = some t)
      (words : stageWords s.stages = stageWords (nativeStages method dxWord s.dt before))
      (decoded : Frame n s.output)
      (weighted : (dx : ℝ) * l1Distance (realStep method dx t q) (real decoded.vec) ≤ (p.weighted : ℝ))
      (perCell : ∀ i, |realStep method dx t q i - real decoded.vec i| ≤ (p.perCell : ℝ))
      (units : p.perCell = p.weighted / dx)
      (budgetOK : p.weighted ≤ budget)
      (rest : PrefixSound method dxWord dx budget s.output (realStep method dx t q) tail reports) :
      PrefixSound method dxWord dx budget before q (s :: tail) (p :: reports)

theorem CheckedTrace.sound {n : Nat} [NeZero n] {method : Method} {dxWord : Float}
    {dx A budget : ℚ} (hdx : 0 < dx) (hA : 0 ≤ A)
    {before : Array Float} {old : Frame n before} {r : ℚ} {steps : List Record}
    {reports : List Prefix} (trace : CheckedTrace method dxWord dx A budget old r steps reports)
    (q : Fin n → ℝ) (box : q ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)))
    (error : l1Distance q (real old.vec) ≤ (r : ℝ)) :
    PrefixSound method dxWord dx budget before q steps reports := by
  induction trace generalizing q with
  | nil => exact .nil
  | @cons before old r s checked tail reports within rest ih =>
    let T := realStep method dx checked.dt
    let d := defect method dx checked.dt old.vec checked.after.vec
    have contracted := checked.contract q box error
    have triangle := E1.distance_triangle (T q) (T (real old.vec)) (real checked.after.vec)
    have hdefect : (d : ℝ) = l1Distance (T (real old.vec)) (real checked.after.vec) :=
      exact_local_defect _ _ _ _ _
    have next : l1Distance (T q) (real checked.after.vec) ≤ ((r+d : ℚ) : ℝ) := by
      push_cast
      linarith only [triangle, contracted, error, hdefect]
    have w : (dx : ℝ) * l1Distance (T q) (real checked.after.vec) ≤
        ((prefix dx r d).weighted : ℝ) := by
      simpa only [prefix, Rat.cast_mul] using mul_le_mul_of_nonneg_left next
        (show 0 ≤ (dx : ℝ) by exact_mod_cast hdx.le)
    have cell (i : Fin n) : |T q i - real checked.after.vec i| ≤ ((prefix dx r d).perCell : ℝ) :=
      (Finset.single_le_sum (f := fun i => |T q i - real checked.after.vec i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans next
    have units : (prefix dx r d).perCell = (prefix dx r d).weighted / dx := by
      dsimp [prefix]
      rw [mul_comm dx, mul_div_cancel_right₀ _ hdx.ne']
    exact .cons checked.timeDecoded checked.words checked.after w cell units within
      (ih (T q) (halfCFL_mem method hdx checked.timeNonneg hA checked.cap box) next)

theorem check_sound {method : Method} {dxWord : Float} {budget : ℚ}
    {count : Nat} {coeffs : Array UInt64} {initial : Array Float} {steps : Array Record}
    {run : CheckedRun method dxWord budget initial steps.toList}
    (_accepted : check method dxWord budget count coeffs initial steps = .ok run) :
    value dxWord = some run.dx ∧ 0 < run.dx ∧ initial.mapM value = some run.first.rats ∧
      @PrefixSound run.n run.nonzero method dxWord run.dx budget initial
        (real run.first.vec) steps.toList run.reports := by
  let _ := run.nonzero
  exact ⟨run.widthDecoded, run.widthPos, run.first.decoded,
    run.trace.sound run.widthPos (maxAbs_nonneg _) _ (shared_real (maxAbs_shared _))
      (by simp [distance_self])⟩

end CFDLean.Exec.E1.Restart

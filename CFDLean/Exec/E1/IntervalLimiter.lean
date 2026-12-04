import CFDLean.Exec.E1.IntervalTrajectory
import CFDLean.Exec.FV1DUnifiedSSP

/-! Audited interval evaluation of the existing uniform Burgers MUSCL kernels. -/
namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec
open CFDLean.Exec.Scalar

variable {p : Nat}

scoped instance : ScalarSign (Eval p) where
  isPos x := match x.result with
    | .ok d => decide (0 < d.lo)
    | .error _ => false

/-- Audit an interval product before the kernel evaluates its Boolean sign. -/
def auditSign (x : Eval p) : Except Failure Unit := do
  let d ← x.result
  if positive d = .undecided then throw .undecidedSign

theorem auditSign_agrees {x : Eval p} {a : ℝ} (hf : x.Fits a)
    (ha : auditSign x = .ok ()) : ScalarSign.isPos x = ScalarSign.isPos a := by
  rcases x with ⟨e | d⟩
  · simp [auditSign, bind, Except.bind] at ha
  change d.Contains a at hf
  have hzeroLo : (Dyadic.mk 0 0 0 le_rfl).lo = 0 := by decide
  have hzeroHi : (Dyadic.mk 0 0 0 le_rfl).hi = 0 := by decide
  have hd : positive d = if 0 < d.lo then .yes else if d.hi ≤ 0 then .no else .undecided := by
    simp [positive, compareLT, hzeroLo, hzeroHi]
  have hs := positive_sound hf
  change decide (0 < d.lo) = decide (0 < a)
  by_cases hlo : 0 < d.lo
  · have hpos : 0 < a := by simpa [hd, hlo] using hs
    simp [hlo, hpos]
  by_cases hhi : d.hi ≤ 0
  · have hnonpos : ¬ 0 < a := by simpa [hd, hlo, hhi] using hs
    simp [hlo, hnonpos]
  simp [auditSign, bind, Except.bind, hd, hlo, hhi] at ha

def usesGuard : Limiter → Bool
  | .vanLeer | .vanAlbada => true
  | _ => false

private def guardAt (u : Array (Eval p)) (i : Fin u.size) : Eval p :=
  (u[i] - u[prevIdx i]) * (u[nextIdx i] - u[i])

/-- Every reconstructed face uses its owner's audited product, including across the periodic seam. -/
def audit (L : Limiter) (u : Array (Eval p)) : Except Failure (Array Unit) :=
  if usesGuard L then (Array.ofFn fun i : Fin u.size => guardAt u i).mapM auditSign
  else .ok #[]

private theorem audit_owner {L : Limiter} {u : Array (Eval p)} {out : Array Unit}
    (guarded : usesGuard L = true) (h : audit L u = .ok out) (i : Fin u.size) :
    auditSign (guardAt u i) = .ok () := by
  have hc := mapM_sound (by simpa [audit, guarded] using h :
    (Array.ofFn fun j : Fin u.size => guardAt u j).mapM auditSign = .ok out)
  have hi : i.val < (Array.ofFn fun j : Fin u.size => guardAt u j).size := by simp
  have hj : i.val < out.size := hc.size_eq ▸ hi
  have cell := hc.cell i.val hi hj
  simpa [Array.getElem_ofFn, Subsingleton.elim (out[i.val]'hj) ()] using cell

end CFDLean.Exec.E1.Interval

import CFDLean.Exec.E1.BurgersIntervalRelation

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec

variable {p : Nat}

theorem euler_encloses {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ} {out}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys)
    (success : collect (eulerStepArray dx dt xs) = .ok out) :
    Enclosed out (eulerStepArray a b ys) :=
  collect_sound (uniformBurgersFirstOrder_related hx ht hu) success

theorem ssprk3_encloses {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ} {out}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys)
    (success : collect (ssprk3StepArray dx dt xs) = .ok out) :
    Enclosed out (ssprk3StepArray a b ys) :=
  collect_sound (uniformBurgersSSPRK3_related hx ht hu) success

end CFDLean.Exec.E1.Interval

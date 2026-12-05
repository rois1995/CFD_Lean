import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.FV.Tableau

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} [Scalar α] [LE α] [DecidableLE α] [OfNat α 1] {n : Nat}
variable (width : Fin n → α) (velocity : α) (reconstruct : ScalarReconstruction (mesh width 1))

def advectionStep (time dt : α) (u : Fin n → α) : Fin n → α :=
  let model := Instances.advection velocity
  let op := periodicOperator width 1 model (scalarComponents α) reconstruct
    (fun c => #[c]) (upwind fun area => velocity * area)
  advanceFV (m := mesh width 1) model op time dt u

/-- Store the evaluated cell values so the next stencil reads each stage by index. -/
def advectionRun (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → α) : Fin n → α :=
  let result : Vector α n := runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ v => Vector.ofFn (advectionStep width velocity reconstruct time dt v.get))
    (fun _ a l b r => Vector.ofFn (blend (m := mesh width 1) (Instances.advection velocity) a l.get b r.get))
    () () (Vector.ofFn u)
  result.get

theorem advectionRun_eq (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → α) :
    advectionRun width velocity reconstruct scheme time dt u =
      runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
        (fun _ _ _ => advectionStep width velocity reconstruct time dt)
        (fun _ => blend (m := mesh width 1) (Instances.advection velocity)) () () u := by
  have readBack (field : Fin n → α) : (Vector.ofFn field).get = field := by
    funext c
    simp [Vector.get]
    rfl
  unfold advectionRun
  simpa only [readBack] using runTableau_id_map scheme (T := Unit) (fun _ _ _ => ())
    (fun values : Vector α n => values.get) _ _
    (fun _ _ _ => advectionStep width velocity reconstruct time dt)
    (fun _ => blend (m := mesh width 1) (Instances.advection velocity))
    (fun _ _ _ v => readBack (advectionStep width velocity reconstruct time dt v.get))
    (fun _ a l b r => readBack (blend (m := mesh width 1) (Instances.advection velocity) a l.get b r.get))
    () () (Vector.ofFn u)

end CFDLean.Exec.FV.Periodic1D

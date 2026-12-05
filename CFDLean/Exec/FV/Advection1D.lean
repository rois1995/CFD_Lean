import CFDLean.Exec.FV.Instances.Advection
import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.FV.Tableau

namespace CFDLean.Exec.FV.Periodic1D

variable {α : Type} [Scalar α] [LE α] [DecidableLE α] [OfNat α 1] {n : Nat}
variable (width : Fin n → α) (velocity : α) (reconstruct : ScalarReconstruction (mesh width 1))

def advectionStep (time dt : α) (u : Fin n → α) : Vector α n :=
  let model := Instances.advection velocity
  advancePeriodic width 1 model (scalarComponents α) reconstruct
    (fun c => #[c]) (upwind fun area => velocity * area) time dt u

theorem advectionStep_get (time dt : α) (u : Fin n → α) :
    (advectionStep width velocity reconstruct time dt u).get =
      advanceFV (m := mesh width 1) (Instances.advection velocity)
        (periodicOperator width 1 (Instances.advection velocity) (scalarComponents α) reconstruct
          (fun c => #[c]) (upwind fun area => velocity * area)) time dt u :=
  advancePeriodic_get _ _ _ _ _ _ _ _ _ _

/-- Store the evaluated cell values so the next stencil reads each stage by index. -/
def advectionRun (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → α) : Vector α n :=
  runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ v => advectionStep width velocity reconstruct time dt v.get)
    (fun _ a l b r => Vector.ofFn (blend (m := mesh width 1) (Instances.advection velocity) a l.get b r.get))
    () () (Vector.ofFn u)

theorem advectionRun_get (scheme : ShuOsherTableau α) (time dt : α) (u : Fin n → α) :
    (advectionRun width velocity reconstruct scheme time dt u).get =
      runTableau (M := Id) scheme (T := Unit) (fun _ _ _ => ())
        (fun _ _ _ v => (advectionStep width velocity reconstruct time dt v).get)
        (fun _ => blend (m := mesh width 1) (Instances.advection velocity)) () () u := by
  have readBack (field : Fin n → α) : (Vector.ofFn field).get = field := by
    funext c
    simp [Vector.get]
    rfl
  unfold advectionRun
  simpa only [readBack] using runTableau_id_map scheme (T := Unit) (fun _ _ _ => ())
    (fun values : Vector α n => values.get) _ _
    (fun _ _ _ v => (advectionStep width velocity reconstruct time dt v).get)
    (fun _ => blend (m := mesh width 1) (Instances.advection velocity))
    (fun _ _ _ _ => rfl)
    (fun _ a l b r => readBack (blend (m := mesh width 1) (Instances.advection velocity) a l.get b r.get))
    () () (Vector.ofFn u)

end CFDLean.Exec.FV.Periodic1D

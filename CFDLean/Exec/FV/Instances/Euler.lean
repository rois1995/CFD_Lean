import CFDLean.Exec.FV.Kernel
import CFDLean.Exec.FV1D

namespace CFDLean.Exec.FV.Instances

def eulerWithAdmissibility {α : Type} [Scalar α] [OfNat α 1] (gamma : α) (sqrt : α → α)
    (admissible : FV1D.EulerState α → Prop) (test : FV1D.EulerState α → Bool) :
    Model α α (FV1D.EulerState α) :=
  let legacy := FV1D.euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max
  { zero := fun _ => 0
    add := legacy.add
    sub := legacy.sub
    scale := legacy.scale
    flux := fun area u => legacy.scale area (legacy.flux u)
    speed := fun area l r => Scalar.abs area * legacy.speed l r
    admissible := admissible
    testAdmissible := test }

def eulerAdmissible {α : Type} [Scalar α] [OfNat α 1] [LT α]
    (gamma : α) (u : FV1D.EulerState α) : Prop :=
  0 < u 0 ∧ 0 < FV1D.pressure 1 Scalar.two gamma u

def euler {α : Type} [Scalar α] [OfNat α 1] [LT α] [DecidableLT α] (gamma : α) (sqrt : α → α) :
    Model α α (FV1D.EulerState α) :=
  eulerWithAdmissibility gamma sqrt (eulerAdmissible gamma)
    (fun u => decide (0 < u 0 ∧ 0 < FV1D.pressure 1 Scalar.two gamma u))

theorem euler_testAdmissible {α : Type} [Scalar α] [OfNat α 1] [LT α] [DecidableLT α]
    (gamma : α) (sqrt : α → α) (u : FV1D.EulerState α) :
    (euler gamma sqrt).testAdmissible u = true ↔ eulerAdmissible gamma u := by
  simp [euler, eulerWithAdmissibility, eulerAdmissible]

end CFDLean.Exec.FV.Instances

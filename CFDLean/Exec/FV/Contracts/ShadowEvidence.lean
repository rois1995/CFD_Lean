import CFDLean.Exec.FV.Contracts.DyadicEvidence

namespace CFDLean.Exec.FV.Contracts.Certification

open E1 E1.Interval

/-- Only the last stage is observed by the FV driver's save callback. -/
def reconstructedRecord (m : Method) (width : Float) (s : FV1DDriver.SavedStep Float) : Restart.Record :=
  ⟨s.dt, Restart.sharedNativeStages m width s.dt s.input⟩

theorem reconstructed_output (m : Method) (width : Float) (s : FV1DDriver.SavedStep Float) :
    (reconstructedRecord m width s).output =
      FV1DDriver.observedStep (M := Id) m.eulerIntegrator (fun _ _ => ())
        ((FV1DDriver.burgersPhysics .firstOrder (.uniform width) s.input.size).fe s.dt)
        (FV1DDriver.burgersPhysics .firstOrder (.uniform width) s.input.size).blend s.input := by
  rw [← firstOrder_native_dispatch m 80 width 0 s.dt s.input]
  change (Restart.Record.mk s.dt (Restart.sharedNativeStages m width s.dt s.input)).output =
    m.sharedStep width s.dt s.input
  rw [Restart.sharedNativeStages_eq, Method.sharedStep_eq]
  cases m <;> rfl

/-- Each saved input must continue the observed trajectory. All comparisons retain signed zero. -/
def firstWordMismatch (m : Method) (width : Float) (before : Array Float)
    (index : Nat) : List (FV1DDriver.SavedStep Float) → Option Nat
  | [] => none
  | s :: tail =>
    if s.input.map Float.toBits = before.map Float.toBits ∧
        (reconstructedRecord m width s).output.map Float.toBits = s.output.map Float.toBits then
      firstWordMismatch m width s.output (index + 1) tail
    else some index

inductive SavedWords (m : Method) (width : Float) :
    Array Float → List (FV1DDriver.SavedStep Float) → Prop where
  | nil (before) : SavedWords m width before []
  | cons {before s rest} (input : s.input = before) (output : (reconstructedRecord m width s).output = s.output)
      (tail : SavedWords m width s.output rest) : SavedWords m width before (s :: rest)

theorem firstWordMismatch_none (m : Method) (width : Float) (before : Array Float)
    (index : Nat) (saved : List (FV1DDriver.SavedStep Float)) :
    firstWordMismatch m width before index saved = none ↔ SavedWords m width before saved := by
  induction saved generalizing before index with
  | nil => exact ⟨fun _ => .nil _, fun _ => rfl⟩
  | cons s tail ih =>
    rw [firstWordMismatch]
    constructor
    · intro h
      split at h
      next both =>
        exact .cons ((Array.map_inj_right (fun _ _ eq => E1.toBits_injective eq)).mp both.1)
          ((Array.map_inj_right (fun _ _ eq => E1.toBits_injective eq)).mp both.2) ((ih _ _).mp h)
      · contradiction
    · intro h
      cases h with
      | cons input output tail => simpa [input, output] using (ih _ (index + 1)).mpr tail

end CFDLean.Exec.FV.Contracts.Certification

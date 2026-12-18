import CFDLean.Exec.FV.Contracts.EulerBoundary.PhysicalCase

/-! The moving-shock measurement window and its finite dependency cone. -/

namespace CFDLean.Exec.FV.Contracts.EulerBoundary

open Lean

theorem uncontaminatedWindow_sound {S : Type} (cells first last : Nat)
    (u v : Nat → Nat → S)
    (locality : ∀ t i, 0 < i → i+1 < cells →
      u t (i-1) = v t (i-1) → u t i = v t i → u t (i+1) = v t (i+1) →
      u (t+1) i = v (t+1) i)
    (visits : Nat) (leftScope : visits ≤ first) (rightScope : last+visits ≤ cells)
    (initial : ∀ i, first-visits ≤ i → i < last+visits → u 0 i = v 0 i)
    (i : Nat) (left : first ≤ i) (right : i < last) : u visits i = v visits i := by
  induction visits generalizing first last i with
  | zero => exact initial i (by omega) (by omega)
  | succ k ih =>
    apply locality k i (by omega) (by omega)
    · apply ih (first := first-1) (last := last+1) (by omega) (by omega)
      · intro j h₁ h₂; exact initial j (by omega) (by omega)
      · omega
      · omega
    · apply ih (first := first-1) (last := last+1) (by omega) (by omega)
      · intro j h₁ h₂; exact initial j (by omega) (by omega)
      · omega
      · omega
    · apply ih (first := first-1) (last := last+1) (by omega) (by omega)
      · intro j h₁ h₂; exact initial j (by omega) (by omega)
      · omega
      · omega

theorem measurementTime_sound {lo hi horizon : ℚ} (_h : 0 ≤ horizon)
    (left : lo < 0) (right : horizon < hi) :
    ∀ t : ℚ, 0 ≤ t → t ≤ horizon → lo < t ∧ t < hi :=
  fun _ h₀ h₁ => ⟨left.trans_le h₀, h₁.trans_lt right⟩

private def shockLeft : CartesianEuler.State Float := #v[1, 3, 0, 44/7]
private def shockRight : CartesianEuler.State Float := #v[8/3, 14/3, 0, 509/42]

def checkWindow (c : PhysicalCase) : Except String Json := do
  let some w := c.window | return Json.null
  unless c.dimension == 1 && c.mesh.cells == 128 && c.method == .fe && c.steps == 16 &&
    c.dtExact == 1/256 && c.gamma.toBits == ((7 : Float)/5).toBits do throw "window-shock-scope"
  unless c.mesh.exactLineFaces[0]? == some (-4 : ℚ) && c.mesh.exactLineFaces[128]? == some (4 : ℚ) do
    throw "window-shock-geometry"
  for i in List.finRange c.mesh.cells do
    let expected := if i.val < 64 then shockLeft else shockRight
    unless c.initial[i].toArray.map Float.toBits == expected.toArray.map Float.toBits do
      throw "window-shock-initialization"
  unless w.firstFace < w.lastFace && w.lastFace ≤ c.mesh.cells do throw "invalid-window-faces"
  let some lo := c.mesh.exactLineFaces[w.firstFace]? | throw "invalid-window-faces"
  let some hi := c.mesh.exactLineFaces[w.lastFace]? | throw "invalid-window-faces"
  let duration := (c.steps : ℚ) * c.dtExact
  unless lo < 0 && duration < hi do throw "shock-front-outside-window"
  unless c.steps ≤ w.firstFace && w.lastFace+c.steps ≤ c.mesh.cells do
    throw "window-boundary-influence"
  return Json.mkObj [
    ("kind", toJson "euler1d-moving-shock-v1"), ("level", toJson "fixed-schedule-numerical-dependency"),
    ("face_slots", toJson [w.firstFace, w.lastFace]),
    ("physical_faces", toJson [toString lo, toString hi]),
    ("initial_ancestors_half_open", toJson [w.firstFace-c.steps, w.lastFace+c.steps]),
    ("time_exact", toJson (toString duration)),
    ("reference_gamma", toJson "7/5"), ("reference_speed", toJson "1"),
    ("reference_left", toJson ["1", "3", "44/7"]),
    ("reference_right", toJson ["8/3", "14/3", "509/42"]),
    ("reference_final_front", toJson (toString duration)),
    ("pde_error_status", toJson "not_computed")]

end CFDLean.Exec.FV.Contracts.EulerBoundary

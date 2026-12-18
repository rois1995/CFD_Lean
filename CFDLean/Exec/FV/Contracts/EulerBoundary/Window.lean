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

theorem boundedLine_window {α S : Type} [Zero α] [OfNat α 1] [Neg α] [Div α]
    [Zero S] [Add S] [Sub S] {n : Nat} (dx : α) (dt : Nat → α) (scale : α → S → S)
    (flux : Nat → Mesh2D.Area α → S → S → S)
    (u v : Nat → Mesh2D.Values S (n+1)) (bu bv : Nat → Mesh2D.Values S 2)
    (stepU : ∀ t,
      let mesh := lineRecords n dx
      let inside := (Mesh2D.transfers mesh (flux t) (u t) (bu t)).1
      u (t+1) = Mesh2D.advance mesh scale (dt t) (u t) (Mesh2D.scatter mesh inside (bu t)))
    (stepV : ∀ t,
      let mesh := lineRecords n dx
      let inside := (Mesh2D.transfers mesh (flux t) (v t) (bv t)).1
      v (t+1) = Mesh2D.advance mesh scale (dt t) (v t) (Mesh2D.scatter mesh inside (bv t)))
    (first last visits : Nat) (leftScope : visits ≤ first) (rightScope : last+visits ≤ n+1)
    (initial : ∀ i : Fin (n+1), first-visits ≤ i.val → i.val < last+visits → (u 0)[i] = (v 0)[i])
    (i : Fin (n+1)) (left : first ≤ i.val) (right : i.val < last) : (u visits)[i] = (v visits)[i] := by
  let extend (x : Nat → Mesh2D.Values S (n+1)) (t j : Nat) := (x t)[j]?.getD 0
  have within (x : Nat → Mesh2D.Values S (n+1)) (t j : Nat) (h : j < n+1) :
      extend x t j = (x t)[j] := by simp [extend, getElem?_pos, h]
  change (u visits)[i.val] = (v visits)[i.val]
  rw [← within u visits i.val i.isLt, ← within v visits i.val i.isLt]
  apply uncontaminatedWindow_sound (n+1) first last (extend u) (extend v) _ visits leftScope rightScope _ i.val left right
  · intro t j hj hz hl hc hr
    let atCell : Fin (n+1) := ⟨j, by omega⟩
    rw [within u _ _ atCell.isLt, within v _ _ atCell.isLt, stepU t, stepV t]
    have interior : atCell.val < n := by change j < n; omega
    apply boundedLine_FE_local dx (dt t) scale (flux t) (u t) (v t) (bu t) (bv t) atCell hj interior
    intro k near
    change (u t)[k.val] = (v t)[k.val]
    rw [← within u t _ k.isLt, ← within v t _ k.isLt]
    rcases near with before | here | after
    · have eq : k.val = j-1 := by dsimp [atCell] at before; omega
      rwa [eq]
    · have eq : k.val = j := here
      rwa [eq]
    · have eq : k.val = j+1 := after
      rwa [eq]
  · intro j low high
    have h : j < n+1 := by omega
    rw [within u _ _ h, within v _ _ h]
    exact initial ⟨j,h⟩ low high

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

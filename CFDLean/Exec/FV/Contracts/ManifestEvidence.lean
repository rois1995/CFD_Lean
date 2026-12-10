import CFDLean.Exec.FV.Contracts.GuaranteeRequest

namespace CFDLean.Exec.FV.Contracts.Certification

open Lean E1 E1.Interval

abbrev exactWord := CaseFile.word

def traceWords (saved : FV1DDriver.SavedStep Float) : Json := Json.mkObj [
  ("prefix", toJson saved.number), ("dt_word", toJson (exactWord saved.dt)),
  ("input_words", toJson (saved.input.map exactWord)), ("output_words", toJson (saved.output.map exactWord))]

def dyadicReport (weight : Option ℚ) (i : Nat) (r : Summary) : Json := Json.mkObj ([
  ("prefix", toJson i), ("componentwise_absolute_error", toJson (toString r.error)),
  ("enclosure_width", toJson (toString r.width))] ++ weight.toList.map fun w =>
    ("weighted_l1_upper_bound", toJson (toString (w * r.error))))

def shadowReport (i : Nat) (r : Shadow.Prefix) : Json := Json.mkObj [
  ("prefix", toJson i), ("defect", toJson (toString r.defect)), ("radius", toJson (toString r.radius)),
  ("native_to_center", toJson (toString r.nativeDistance)), ("weighted_l1_upper_bound", toJson (toString r.total))]

/-- Retain the graph of the checker call through serialization. -/
structure IssuedDyadic {path : Path} (w : Witness path) (p count : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) where
  reports : List Summary
  accepted : checkDyadic w p count limits cfl cflMax initial steps = some (.ok reports)

def issueDyadic {path : Path} (w : Witness path) (p count : Nat) (limits : Limits)
    (cfl cflMax : Float) (initial : Array Float) (steps : Array Step) :
    Option (Except Rejection (IssuedDyadic w p count limits cfl cflMax initial steps)) :=
  match h : checkDyadic w p count limits cfl cflMax initial steps with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok rs) => some (.ok ⟨rs, h⟩)

def commonWeight {path : Path} (w : Witness path) (cells : Nat) : Option ℚ :=
  match w with
  | .burgers dx _ => (E1.value dx).map fun x => x * cells
  | _ => none

def IssuedDyadic.serialized {path w p count limits cfl cflMax initial steps}
    (issued : @IssuedDyadic path w p count limits cfl cflMax initial steps) : List Json :=
  issued.reports.mapIdx (dyadicReport (commonWeight w initial.size))

theorem IssuedDyadic.serialized_sound {path w p count limits cfl cflMax initial steps}
    (issued : @IssuedDyadic path w p count limits cfl cflMax initial steps) :
    DyadicCoverage w p limits cfl cflMax initial steps issued.reports ∧
      ∀ i r, issued.reports[i]? = some r →
        issued.serialized[i]? = some (dyadicReport (commonWeight w initial.size) i r) := by
  refine ⟨checkDyadic_sound w p count limits cfl cflMax initial steps issued.reports issued.accepted, ?_⟩
  intro i r h
  simp [IssuedDyadic.serialized, List.getElem?_mapIdx, h]

/-- The weighted field in a serialized Burgers row bounds the observed error
at that same positive prefix, using the number of initially decoded cells. -/
theorem IssuedDyadic.serialized_weighted_prefix {m width p count limits cfl cflMax initial steps}
    (issued : IssuedDyadic (.burgers width m) p count limits cfl cflMax initial steps)
    (prior : List Step) (last : Step) (later : List Step) (split : steps.toList = prior ++ last :: later) :
    ∃ (x : ℚ) (start exactState : Array ℝ) (words : Array ℚ) (r : Summary)
      (sizes : words.size = exactState.size),
      E1.value width = some x ∧ 0 < x ∧
      ArrayRel (fun w v => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = v) initial start ∧
      decodedTrajectory (sharedBurgersExact m x) start (prior ++ [last]) = some exactState ∧
      ArrayRel (fun w q => E1.value w = some q) last.output words ∧ initial.size = words.size ∧
      (let k := prior.length + 1
       let bound := x * (initial.size : ℚ) * r.error
       issued.serialized[k]? = some (Json.mkObj [
         ("prefix", toJson k), ("componentwise_absolute_error", toJson (toString r.error)),
         ("enclosure_width", toJson (toString r.width)), ("weighted_l1_upper_bound", toJson (toString bound))]) ∧
       (x : ℝ) * CFDLean.Time.l1Distance (fun i : Fin words.size => (words[i] : ℝ))
         (fun i => exactState[i.val]'(sizes ▸ i.isLt)) ≤ (bound : ℝ)) := by
  obtain ⟨x, start, exactState, words, r, sizes, nonempty, hx, pos, decoded, path, indexed,
    index, observed, _, dist⟩ := firstOrder_weighted_prefix m width p count limits cfl cflMax
      initial steps issued.reports prior last later split issued.accepted
  have length : initial.size = words.size := by
    cases times : (prior ++ [last]).mapM (fun (s : Step) => E1.value s.dt) with
    | none => simp [times] at indexed
    | some ts =>
      simp only [times, Option.map_some, Option.some.injEq] at indexed
      rw [decoded.size_eq, sizes, ← indexed, Array.size_ofFn]
  refine ⟨x, start, exactState, words, r, sizes, hx, pos, decoded, path, observed, length, ?_, ?_⟩
  · simpa [commonWeight, hx, dyadicReport] using issued.serialized_sound.2 _ _ index
  · simpa [length] using dist

def CheckedShadowRun.serialized {m width p norm budget initial saved}
    (issued : CheckedShadowRun m width p norm budget initial saved) : List Json :=
  (issued.checked.initialReport :: issued.checked.reports).mapIdx shadowReport

theorem CheckedShadowRun.serialized_sound {m width p norm budget initial saved}
    (issued : CheckedShadowRun m width p norm budget initial saved) :
    Shadow.check m p norm width budget SSPRK3.kernelCoefficientWords initial issued.initialPoints issued.steps =
      .ok issued.checked ∧ ∀ i r, (issued.checked.initialReport :: issued.checked.reports)[i]? = some r →
        issued.serialized[i]? = some (shadowReport i r) := by
  refine ⟨issued.accepted, ?_⟩
  intro i r h
  rw [CheckedShadowRun.serialized, List.getElem?_mapIdx, h]
  rfl

end CFDLean.Exec.FV.Contracts.Certification

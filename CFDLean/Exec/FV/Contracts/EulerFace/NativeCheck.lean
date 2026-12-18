import CFDLean.Exec.FV.Contracts.EulerFace.ExactEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeReplay

/-! Native face-check input and outcome, shared by the direct control and prepared solver stages. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open Lean Multidimensional.NativeReplay

structure NativeCheck where
  precisions : List Nat
  result : Except FaceRefusal FaceEvidence

/-- Retry only the two indeterminate interval comparisons, from the exact input. -/
def checkNativeFace (data : FaceData) : NativeCheck :=
  match verifyExactFace 160 64 data with
  | .error .ambiguousAdmissibility | .error (.ambiguousDefect _) =>
    ⟨[160, 320], verifyExactFace 320 128 data⟩
  | result => ⟨[160], result⟩

theorem checkNativeFace_sound (data : FaceData) {report : FaceEvidence}
    (success : (checkNativeFace data).result = .ok report) :
    Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) ∧
        report.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right) := by
  unfold checkNativeFace at success
  cases first : verifyExactFace 160 64 data with
  | ok bounds =>
    rw [first] at success
    cases success
    exact verifyExactFace_checked 160 64 data first
  | error reason =>
    cases reason <;> simp only [first] at success <;>
      first | exact verifyExactFace_checked 320 128 data success | cases success

def checkReferenceFace (data : FaceData) : NativeCheck :=
  match verifyReferenceFace 160 64 data with
  | .error .ambiguousAdmissibility | .error (.ambiguousDefect _) =>
    ⟨[160, 320], verifyReferenceFace 320 128 data⟩
  | result => ⟨[160], result⟩

theorem checkReferenceFace_sound (data : FaceData) {report : FaceEvidence}
    (success : (checkReferenceFace data).result = .ok report) :
    Multidimensional.RusanovFaceEntropy (FV.Contracts.Blocks.euler2DDomain data.gamma)
      (Multidimensional.physicalEulerEntropy data.gamma)
      (Mesh2D.Euler.physical data.gamma (castArea data.normal))
      (Multidimensional.eulerEntropyFlux data.gamma (castArea data.normal)) data.speed
      (castState data.left) (castState data.right) ∧
        report.bounds.Encloses data.gamma (castArea data.normal) data.speed
          (castState data.left) (castState data.right) := by
  unfold checkReferenceFace at success
  cases first : verifyReferenceFace 160 64 data with
  | ok bounds =>
    rw [first] at success
    cases success
    exact verifyReferenceFace_sound 160 64 data first
  | error reason =>
    cases reason <;> simp only [first] at success <;>
      first | exact verifyReferenceFace_sound 320 128 data success | cases success

theorem checkNativeFace_admissible (data : FaceData) {report : FaceEvidence}
    (success : (checkNativeFace data).result = .ok report) :
    1 < (data.gamma : ℝ) ∧ castState data.left ∈ FV.Contracts.Blocks.euler2DDomain data.gamma ∧
      castState data.right ∈ FV.Contracts.Blocks.euler2DDomain data.gamma := by
  unfold checkNativeFace at success
  cases first : verifyExactFace 160 64 data with
  | ok bounds =>
    rw [first] at success
    cases success
    exact verifyExactFace_admissible 160 64 data first
  | error reason =>
    cases reason <;> simp only [first] at success <;>
      first | exact verifyExactFace_admissible 320 128 data success | cases success

structure PreparedNativeFace (base : FaceData) where
  evaluate : ℚ → NativeCheck
  agrees : ∀ a, evaluate a = checkNativeFace {base with speed := a}

def prepareNativeFace (base : FaceData) : PreparedNativeFace base :=
  let endpoints := cacheFaceEndpoints 160 64 base
  let retry := Thunk.mk fun _ => cacheFaceEndpoints 320 128 base
  ⟨fun a => match verifyCachedExactFace 160 64 base endpoints a with
    | .error .ambiguousAdmissibility | .error (.ambiguousDefect _) => ⟨[160, 320], verifyCachedExactFace 320 128 base retry.get a⟩
    | result => ⟨[160], result⟩, by
      intro a
      simp only [endpoints, retry, Thunk.get, verifyCachedExactFace_eq, checkNativeFace]⟩

private def rationalWord (word : Json) : Except String ℚ := do
  let x ← rawWord word
  match E1.value x with
  | some q => return q
  | none => throw "nonfinite-word"

private def faceState (dimension : Nat) (word : Json) : Except String (Mesh2D.Euler.State ℚ) := do
  let values ← (← word.getArr?).mapM rationalWord
  if dimension == 1 then
    let v ← fitSize 3 values
    return Mesh2D.Euler.state v[0] v[1] 0 v[2]
  let v ← fitSize 4 values
  return v.get

def decodeFaceControl (dimension : Nat) (json : Json) : Except String FaceData := do
  let fields ← json.getObj?
  let expected := ["schema_version", "gamma_word", "normal_words", "speed_word", "left_words", "right_words"]
  unless fields.toList.length == expected.length && fields.toList.all (fun item => expected.contains item.1) do
    throw "shape"
  let version ← (← field json "schema_version").getNat?
  unless version == 1 do throw "schema-version"
  let gamma ← rationalWord (← field json "gamma_word")
  let words ← (← (← field json "normal_words").getArr?).mapM rationalWord
  let normal : Mesh2D.Area ℚ ← if dimension == 1 then do
      let a ← fitSize 1 words
      pure (a[0], 0)
    else do
      let a ← fitSize 2 words
      pure (a[0], a[1])
  unless normal.1 ^ (2 : Nat) + normal.2 ^ (2 : Nat) == 1 do throw "non-unit-normal"
  let speed ← rationalWord (← field json "speed_word")
  let left ← faceState dimension (← field json "left_words")
  let right ← faceState dimension (← field json "right_words")
  return ⟨gamma, normal, speed, left, right⟩

private def boundsJson (bounds : Bounds) : List (String × Json) :=
  [("bar_density_lower", toJson (toString bounds.density.lo)),
   ("bar_pressure_lower", toJson (toString bounds.pressure.lo)),
   ("phi_lower", toJson (toString bounds.defect.lo)),
   ("phi_upper", toJson (toString bounds.defect.hi))]

private def evidenceName : FaceEvidenceKind → String
  | .interval => "interval"
  | .equalStates => "equal-states"
  | .contact => "contact"

def faceControlResult (checked : NativeCheck) : Json × UInt32 :=
  let response (status reason : String) (guarantee : Bool) (details : List (String × Json)) :=
    Json.mkObj ([("schema_version", toJson (1 : Nat)), ("status", toJson status),
      ("reason", toJson reason), ("guarantee", toJson guarantee),
      ("precision_bits", toJson checked.precisions)] ++ details)
  match checked.result with
  | .ok proof =>
    (response "accepted" "verified" true (("evidence", toJson (evidenceName proof.kind)) :: boundsJson proof.bounds), 0)
  | .error (.positiveDefect bounds) => (response "refused" "positive-entropy-defect" false (boundsJson bounds), 2)
  | .error (.ambiguousDefect bounds) => (response "inconclusive" "ambiguous-entropy-defect" false (boundsJson bounds), 3)
  | .error .ambiguousAdmissibility => (response "inconclusive" "ambiguous-admissibility" false [], 3)
  | .error .nonpositiveRate => (response "invalid" "nonpositive-speed" false [], 2)
  | .error .inadmissibleEndpoint => (response "invalid" "inadmissible-endpoint" false [], 2)
  | .error .inadmissibleBar => (response "refused" "inadmissible-bar" false [], 2)
  | .error (.interval .resourceLimit) => (response "resource-exhausted" "interval-resource-limit" false [], 4)
  | .error (.interval .endpointLimit) => (response "resource-exhausted" "interval-endpoint-limit" false [], 4)
  | .error (.interval _) => (response "inconclusive" "interval-failure" false [], 3)

/-- `FILE` contains binary64 words and never changes the speed selected by a solver. -/
def runFaceControl (dimension : Nat) (path : System.FilePath) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let result := (Json.parse input).bind (decodeFaceControl dimension)
  match result with
  | .error reason =>
    IO.println (Json.mkObj [("schema_version", toJson (1 : Nat)), ("status", toJson "invalid"),
      ("reason", toJson reason), ("guarantee", toJson false)]).compress
    return 2
  | .ok data =>
    let (report, code) := faceControlResult (checkNativeFace data)
    IO.println report.compress
    return code

end CFDLean.Exec.FV.Contracts.EulerFace

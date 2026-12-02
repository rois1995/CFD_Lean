# FP-1 proposal — binary64 standard model for core `Float` through FloatLib

**Status: proposed for independent freeze review.** FP-1 is the first package of the a priori track of the
[feasibility study](../references/FP-a-priori-feasibility.md#q5-recommendation). It states the standard rounding model
for Lean's core `Float` `+ − × ÷` in terms of the accepted [E1 decoder](E1-results.json)
`CFDLean.Exec.E1.value : Float → Option ℚ`. It composes theorems of FloatLib
([lean-dojo/FloatLib](https://github.com/lean-dojo/FloatLib) at `7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c`, MIT). It
adds no kernel-level, trajectory or scheme claim. A scratch spike of the chosen layout is recorded in
[`build-record/fp1-spike/`](../benchmarks/fp-feasibility/build-record/fp1-spike/).

## Notation and constants

For `x : Float`, `E1.value x = some a` means that `x` is finite and decodes to the rational `a`
([`value_isSome`](../CFDLean/Exec/E1/Binary64.lean)). FP-1 defines, in `CFDLeanFP.Binary64`:

| Name | Value | FloatLib counterpart |
| --- | --- | --- |
| `u : ℚ` | `1/2^53` | `Model.unitRoundoffAt FloatFormat.binary64` (by `unitRoundoffAt_eq`) |
| `eta : ℚ` | `1/2^1075` (half the least subnormal) | `Model.underflowErrorAt FloatFormat.binary64` (by `underflowErrorAt_eq`) |
| `maxFinite : ℚ` | `(2^53 − 1)·2^971 = (2 − 2^-52)·2^1023` | `Model.toReal (Model.posMaxFinite FloatFormat.binary64)` (by `toReal_posMaxFinite_ieee`) |

Every claim is stated over core `Float` and `E1.value`, with rational values. The real form of each claim is a separate
corollary obtained by the cast `ℚ → ℝ` (`Rat.cast`). Nothing is stated over FloatLib types in the exported interface,
except FP-1a, which is the bridge itself.

In this document `Model.` abbreviates `FloatLib.Floats.Formats.BinaryInterchange.Model.`, `Binary.` abbreviates
`FloatLib.Floats.ExecFloat.Binary.`, and file paths are relative to `FloatLib/Floats/Formats/` at `7835e85c`. Every
name below was checked by `#print axioms` in the spike (log `61-fp1-audit.log`).

## Proposed obligations

| ID | Claim |
| --- | --- |
| FP-1a | Decoder agreement. For every `x : Float` with `x.isFinite = true` there is `a : ℚ` with `E1.value x = some a` and `(a : ℝ) = Model.toReal (Binary.toModel (Binary.ofFloat x : Binary64))`. The cast goes from ℚ to ℝ. |
| FP-1b | Standard model. For `x y : Float`, `E1.value x = some a`, `E1.value y = some b` and `E1.value (x ∘ y) = some c`: `abs (c − (a + b)) ≤ u·abs (a + b)` for `+`; `abs (c − (a − b)) ≤ u·abs (a − b)` for `−`; `abs (c − a·b) ≤ u·abs (a·b) + eta` for `×`; and, with `b ≠ 0`, `abs (c − a/b) ≤ u·abs (a/b) + eta` for `÷`. |
| FP-1c | No overflow. For `E1.value x = some a` and `E1.value y = some b`: `abs (a + b) ≤ maxFinite` implies `(x + y).isFinite = true`; `abs (a − b) ≤ maxFinite` implies `(x − y).isFinite = true`; `abs a · abs b ≤ maxFinite` implies `(x * y).isFinite = true`; `b ≠ 0` and `abs (a / b) ≤ maxFinite` imply `(x / y).isFinite = true`. |
| FP-1d | Exact operations. For `E1.value x = some a` and `E1.value y = some b`: `E1.value (-x) = some (-a)`; `E1.value (Float.abs x) = some (abs a)`; `E1.value (Scalar.max x y) = some (max a b)` for the kernel instance `max a b := if a ≤ b then b else a` of [`Scalar Float`](../CFDLean/Exec/Kernel.lean); `x ≤ y ↔ a ≤ b`; and `E1.value (Scalar.two : Float) = some 2`. |

The hypothesis `E1.value (x ∘ y) = some c` of FP-1b is the finite-result hypothesis. FP-1c is the tool that discharges
it from a magnitude bound, through `value_isSome`. In FP-1b `÷`, `b ≠ 0` also follows from the finite result; FP-1 keeps
it as a hypothesis, as the study does. The kernel uses `Float.abs` for `Scalar.abs`, so FP-1d covers the kernel `abs`.

### Why `eta = 0` for `+` and `−`

FloatLib proves the bound without an underflow term:
`Model.abs_toReal_add_sub_le_unitRoundoffAt` and `Model.abs_toReal_sub_sub_le_unitRoundoffAt`
(`BinaryInterchange/Analysis/StandardModel.lean:456`, `:468`). They rest on
`Model.genericFormat_add_of_abs_lt_minNormalAt` (`:393`): a sum of two grid values below the smallest normal is itself
on the grid, so it is exact. Control C2 checks one such sum. A product or a quotient can fall between subnormals, so
`×` and `÷` keep `eta`. Controls C3 and C4 show a case where `eta` is attained. FP-1 obtains `−` from `+` (see
*Route for `−`* below), so it composes only the `+` lemma; the `−` lemma shows the same bound.

### FloatLib declarations composed

| ID | Declarations (FloatLib `7835e85c`) |
| --- | --- |
| FP-1a | `Binary.toModel_ofFloat` (`IEEE754/Native/Representation.lean:74`, `rfl`: the import is `Model.ofFloatModel x.toModel`); `Model.toModel_ofFloatModel` (`IEEE754/Native/Model.lean:118`, `rfl`: its unpacked form is `x.toModel.unpack`, the same term `E1.value` reads); `Model.toReal_eq_unpackedToReal_toModel` (`BinaryInterchange/Model/RealSemantics.lean:224`); `Model.unpackedToReal_zero`, `Model.unpackedToReal_finite` (`:142`, `:147`); `Binary.isFinite_ofFloat` (`IEEE754/Native/Roundoff.lean:75`). The remaining step is a case split on `x.toModel.unpack` that matches `unpackedToReal` with the private `unpackedValue` of `E1.value` (see *Route for FP-1a* below). It needs no change to E1. |
| FP-1b | Step (i), core operation = FloatLib operation: `Binary.ofFloat_add_of_isFinite` (`IEEE754/Native/AddSub.lean:242`), `Binary.ofFloat_mul_of_isFinite`, `Binary.ofFloat_div_of_isFinite` (`IEEE754/Native/MulDiv.lean:574`, `:583`). Step (ii), error: `Model.abs_toReal_add_sub_le_unitRoundoffAt` (`BinaryInterchange/Analysis/StandardModel.lean:456`); `Model.toReal_mul_eq_roundAt` (`BinaryInterchange/Arithmetic/Semantics.lean:234`) and `Model.toReal_div_eq_roundAt` (`BinaryInterchange/Arithmetic/DivisionSemantics.lean:151`), each followed by `Model.abs_roundAt_sub_le_unitRoundoffAt` (`BinaryInterchange/Analysis/StandardModel.lean:338`: `abs (roundAt x − x) ≤ u·abs x + eta`). Constants: `Model.unitRoundoffAt_eq`, `Model.underflowErrorAt_eq` (`:70`, `:76`). Then FP-1a on the three operands. `−`: FP-1b(+) for `x` and `-y`, with FP-1d negation and `float_sub_eq_add_neg` (*Route for `−`*). |
| FP-1c | `Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite` (`BinaryInterchange/Arithmetic/Semantics.lean:100`), `Model.isFinite_mul_of_abs_mul_le_posMaxFinite` (`BinaryInterchange/Arithmetic/Semantics.lean:216`), `Model.isFinite_div_of_abs_div_le_posMaxFinite` (`BinaryInterchange/Arithmetic/DivisionSemantics.lean:119`, which also needs `isZero y = false`, given by `b ≠ 0`); `Model.toReal_posMaxFinite_ieee` (`BinaryInterchange/Arithmetic/Finiteness.lean:31`); step (i) lemmas of FP-1b; `Binary.isFinite_ofFloat`. `−`: FP-1c(+) for `x` and `-y`, with FP-1d negation and `float_sub_eq_add_neg`. |
| FP-1d | Negation: `Binary.toReal_ofFloat_neg`, `Binary.isFinite_ofFloat_neg` (`IEEE754/Native/Roundoff.lean:170`, `:176`), `Model.toReal_neg` (`BinaryInterchange/Arithmetic/SignedSemantics/Core.lean:737`). Order: `Model.Interval.le_iff_toReal_le_of_isFinite` (`BinaryInterchange/IntervalSemantics/Order.lean:76`) is available, **but FloatLib has no lemma that links core `Float.le` (Lean core `Init/Data/Float/Float.lean:122`, defined by `Float.Model.UnpackedFloat.le`) to FloatLib's `Model.compare`** (searched at `7835e85c`). FP-1 proves `x ≤ y ↔ a ≤ b` for finite `x`, `y` itself, either directly on the unpacked values or through a new link lemma to `Model.compare`. Absolute value: FloatLib has no `Float.abs` bridge either. FP-1 proves it from core `Float.abs = ofModel (toModel.abs)` (`Float.lean:532`) and `Model.ofFloatModel_pack` (`IEEE754/Native/Model.lean:123`). `max` follows from the order lemma by cases. The literal: a closed `decide +kernel` (control C6); `Binary.ofFloat_ofNat` (`IEEE754/Native/Roundoff.lean:194`) is an alternative. |

**Route for FP-1a.** `E1.value x` is `unpackedValue x.toModel.unpack`, and `unpackedValue` is private, with no public
equation lemma. FP-1 does not change E1. It states, inside `fp/`, a public restatement of the body,
`value_eq_match : E1.value x = match x.toModel.unpack with | .zero _ => some 0 | .finite s m e _ => … | _ => none`,
proved by unfolding and `rfl` (definitional unfolding does not need the private name). FP-1a then works on that `match`. The spike checks this route: `value_eq_match` builds by `unfold` and a case split closed by `rfl`, with only the three standard axioms (`71-fp1-decode-c8.log`), and the comparator accepts it with all kernels.
Adding a public equation lemma to E1 instead would be a new declaration in an accepted module; it would change no
statement, but it would still change accepted source pinned by `verify.py`, so it would need the amendment workflow.
FP-1 avoids that.

**Route for `−`.** Core `Float` subtraction is its own definition (`Float.Model.UnpackedFloat.sub`, Lean core
`Init/Data/Float/Model/Unpacked/Operations/Sub.lean:21`), not addition of the negation. FP-1 proves, inside `fp/`,
`CFDLeanFP.Binary64.float_sub_eq_add_neg (x y : Float) : x - y = x + -y`, for every input, finite or not. The `float_` prefix keeps the name apart from
Mathlib's root `sub_eq_add_neg`, which FP-2 also uses, when the namespace is opened. The proof has two
parts: `UnpackedFloat.sub spec a b = UnpackedFloat.add spec a b.neg` by cases on `a` and `b` (the two definitions differ
only by the sign of the second operand), and `unpack (pack v.neg) = (unpack (pack v)).neg` with FloatLib's public
packing lemmas `Model.unpack_pack_unpack` (`IEEE754/Native/Model/Representation.lean:125`),
`Model.unpack_pack_notANumber` (`:111`) and `Model.unpackSign_packComponents` (`BinaryInterchange/Model/Lean.lean:228`).
Then FP-1b(−) and FP-1c(−) are FP-1b(+) and FP-1c(+) for `x` and `-y`, because FP-1d gives `E1.value (-y) = some (-b)`
and `a − b = a + (−b)`. FP-1 therefore does not compose `Binary.ofFloat_sub_of_isFinite` (`IEEE754/Native/AddSub.lean:251`),
`Model.abs_toReal_sub_sub_le_unitRoundoffAt` (`BinaryInterchange/Analysis/StandardModel.lean:468`) or
`Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite` (`BinaryInterchange/Arithmetic/SignedSemantics/Subtraction.lean:50`): the
exported closure of each of them contains a FloatLib declaration that three of the six comparator kernels cannot check
(see *Trust boundary*). The spike builds the route in 1.3 s with axioms `propext`, `Classical.choice`, `Quot.sound`, and
the comparator accepts it with all six kernels (`b33-*` logs). The statements of FP-1b and FP-1c do not change.

**Difference from the study.** The study's Q3 composed the error bound from
`Model.one_add_mul_abs_roundAt_sub_le_add` (`Analysis/HalfUlp.lean:342`) and the overflow guard from
`Model.isFinite_add_of_mixedError`. FP-1 uses the direct `StandardModel.lean` and `*_le_posMaxFinite` lemmas above
instead. They give `eta = 0` for `+ −`, and they cover `−`, `×` and `÷` overflow, which the study did not list. The
study's lemmas stay valid; FP-1 does not need them.

## Packaging

**Decision: a separate Lake package `fp/` (option a of the study).** The root package, `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json` stay unchanged.

```text
fp/
  stage.sh             stages the repository at HEAD into .lake/cfdlean-src (git archive HEAD | tar -x)
  lakefile.toml        name = "cfdlean_fp"; requires cfdlean (path = ".lake/cfdlean-src") and floatlib (git, full SHA)
  lean-toolchain       identical to ../lean-toolchain (checked in CI)
  lake-manifest.json   cfdlean (path .lake/cfdlean-src) + floatlib 7835e85c + the root's mathlib pin and its transitive pins
  CFDLeanFP.lean       umbrella
  CFDLeanFP/Binary64/Constants.lean      u, eta, maxFinite and their FloatLib identities
  CFDLeanFP/Binary64/Decode.lean         FP-1a
  CFDLeanFP/Binary64/SubAsAddNeg.lean    float_sub_eq_add_neg on core Float (route for −)
  CFDLeanFP/Binary64/StandardModel.lean  FP-1b and real corollaries
  CFDLeanFP/Binary64/Overflow.lean       FP-1c
  CFDLeanFP/Binary64/Exact.lean          FP-1d
  CFDLeanFP/Binary64/Controls.lean       controls C1–C8
  Challenges/FP1.lean  FP-1a–FP-1d and C1–C8 with `sorry` (comparator challenge)
  comparator/*.json    one comparator configuration per obligation and operation, controls apart (see CI)
  Audit.lean           #print axioms of every FP-1 declaration and every composed FloatLib declaration
```

Package `cfdlean_fp`, library `CFDLeanFP`, namespace `CFDLeanFP.Binary64`. FP-1 imports only
`CFDLean.Exec.E1.Binary64` and `CFDLean.Exec.Kernel` from the root package (both Mathlib-free), and FloatLib modules
under `FloatLib.Floats.Formats`. No root module imports `CFDLeanFP`.

**Why a staged copy, not `path = ".."`.** The `lake comparator` sandbox (`Lake/CLI/Check.lean`, `buildSandboxArgs`)
covers `/home`, `/root`, `/run/user` and `/tmp` with empty file systems and binds back only the project directory and
the Lean installation; only `<project>/.lake` is writable. With `path = ".."` the parent repository is hidden (on a
GitHub runner it is under `/home/runner/work`), and its build directory is not writable. The spike showed this: the
comparator stopped with `cfdlean: configuration file not found` (`66a-fp1-comparator-path-dotdot.log`). With the repository staged
in `fp/.lake/cfdlean-src` the comparator ran (`67-…`, `68-…`, `69/`). The staged copy is the tracked tree at `HEAD`,
so `fp/` always checks the same commit as the root. It is under `.lake/`, so git ignores it. CFDLean modules build into
`fp/.lake/cfdlean-src/.lake/build`, so the FP job neither reads nor writes the root `.lake/build` or its CI cache.

Consequences:

- **`lake-manifest.json` and `scripts/verify.py`.** The root manifest is unchanged, so the dependency-revision loop of
  `verify.py` (it reads the root manifest and checks each `.lake/packages/<name>` checkout) is unchanged and does not
  see FloatLib. The FP job runs the same loop over `fp/lake-manifest.json` and `fp/.lake/packages`, and also requires
  every package that appears in both manifests to have the same `rev`. This keeps one Mathlib pin for the project.
- **`evidence/SHA256SUMS`.** `verify.py` hashes a fixed file list plus `CFDLean/`, `Challenges/`, `references/`,
  `specifications/` and `scripts/`. `fp/` is outside that set. FP-1 adds `fp/lakefile.toml`, `fp/lean-toolchain`,
  `fp/lake-manifest.json` and `fp/**/*.lean` to the hashed set, so the evidence manifest covers the FP sources and
  pins. The new checksums come from the CI artifact, as for every evidence change.
- **Module graph and catalog.** `scripts/generate_import_graph.py` reads root `*.lean` and `CFDLean/`, `Challenges/`,
  `benchmarks/`, `scripts/`. It does not read `fp/` (spike: `generate_import_graph.py --check` passes with `fp/`
  present). FP-1 does not add `fp/` to the graph. Catalog entries and declaration bindings wait for implementation.
- **`fixedToolchain := true`.** In Lake v4.36.0 the flag only affects how `lake update` chooses the root toolchain
  (`Lake/Load/Resolve.lean`, `Workspace.updateToolchain`): a different fixed toolchain of a dependency gives a warning
  or a proposed toolchain change. It does not stop a build. The real constraint is that FloatLib source at a pinned SHA
  must compile on our toolchain. Rule: `fp/lean-toolchain` must equal the root file, and `fp/` never runs `lake update`
  without pinning FloatLib to a full SHA again.
- **Toolchain-bump policy: fork-pin.** A Lean or Mathlib bump of the root never waits for FloatLib. If no upstream
  FloatLib commit builds on the new pair, the bump PR pins `fp/` to a commit of a fork (`rois1995/FloatLib`) that
  carries the minimal port, by full SHA, with the diff recorded in the PR. FP-1 statements do not change, so the port
  needs no new freeze; a statement change would use the amendment workflow. If the port is not done in the bump PR, the
  FP job fails visibly (see CI) and `specifications/FP1-results.json` records `"status": "suspended"` with the reason
  until a later PR restores it. Freeze was rejected because it would block the main project on an optional package.
  Drop was rejected because FP-2 and FP-3 would lose their foundation. Rules for a port:
  - the fork keeps FloatLib's MIT `LICENSE` and copyright notice unchanged, and the port commit names the upstream SHA
    it starts from;
  - the PR that moves the pin reruns the axiom audit and the full comparator replay, and records both results;
  - `"suspended"` is set only by the PR that moves the toolchain, with the reason and the failing run. It is not an
    acceptance status and not a statement change. While FP-1 is suspended, FP-2 and FP-3 are suspended too: their
    result maps carry the same status, and no FP result may be cited as accepted. Restoring needs a green FP job on the
    new pin and a note in the FP-1 acceptance record; the independent reviewer confirms it.

## CI and cost

- **Two jobs.** A separate workflow `fp-verification.yml` holds two jobs, so FP work never shares a job with
  Integration CI and the comparator never shares a time limit with the build.
  1. **`fp-build`** (`timeout-minutes: 40`). It runs on pull requests into `develop`, `proposal/**` and `feat/**` when a
     path matches `fp/**`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `CFDLean/Exec/E1/Binary64.lean`,
     `CFDLean/Exec/Kernel.lean`, `specifications/FP1-*` or the workflow file, and always on push to `develop`. Steps:
     run `fp/stage.sh`; check that `fp/lean-toolchain` equals the root file; run the dependency-revision loop above;
     `lake exe cache get` for Mathlib inside `fp/`; `lake build CFDLeanFP` with the FloatLib cache below;
     `lake env lean Audit.lean` and fail on any axiom outside `propext`, `Classical.choice`, `Quot.sound`; the
     controls C1–C8 (they build as part of `CFDLeanFP`). Lean's default kernel checks every FP-1 proof here.
  2. **`fp-comparator`** (its own `timeout-minutes`, 60 at the start; the decision rule below may raise it, at most to
     360, the GitHub-hosted maximum). It needs a green `fp-build` of the same commit. It runs on push to `develop`; in
     release verification, which calls the workflow through `workflow_call`, because the root release step only loops
     over `Challenges/*.comparator.json` and would not see `fp/comparator/`; on demand (`workflow_dispatch`); and on
     pull requests that change the FloatLib pin, `fp/lean-toolchain`, `fp/lakefile.toml`, `fp/lake-manifest.json`,
     `fp/Challenges/**`, `fp/comparator/**`, the FP-1 statement modules `fp/CFDLeanFP/Binary64/**`, or the two staged
     root modules `CFDLean/Exec/E1/Binary64.lean` and `CFDLean/Exec/Kernel.lean`. A root toolchain or Mathlib bump
     changes `fp/lean-toolchain` and `fp/lake-manifest.json`, so it runs the comparator too.
- **Comparator matrix.** `fp/comparator/` holds one configuration per obligation, with FP-1b and FP-1c split by
  operation, and the controls apart: `FP1a`, `FP1b-add`, `FP1b-sub`, `FP1b-mul`, `FP1b-div`, `FP1c-add`, `FP1c-sub`,
  `FP1c-mul`, `FP1c-div`, `FP1d`, `controls`. Each is its own matrix entry of `fp-comparator` with `fail-fast: false`,
  so one slow configuration does not hide the verdicts of the others. Each entry runs
  `lake comparator --paranoid --config comparator/<name>.json` and uploads its log with per-kernel timestamps.
- **Cache.** Key `fp-floatlib-${os}-${arch}-${hash(fp/lean-toolchain, fp/lake-manifest.json)}`. The manifest carries
  the FloatLib SHA and the Mathlib SHA, so the key changes exactly when FloatLib, Mathlib or the toolchain changes.
  Path: FloatLib's build directory in `fp/.lake/packages/floatlib/.lake/build`. The staged CFDLean modules build in
  `fp/.lake/cfdlean-src/.lake/build` and are not cached (two small, Init-only modules).
- **Time budget.** Spike, local 8-core machine, `LEAN_NUM_THREADS=2`, `nice 19`, Mathlib from its cache: a cold build of the FP-1
  closure compiled 453 FloatLib modules in 11 min 34 s, peak 1.8 GB per process (`63-fp1-cold-floatlib.summary.log`).
  Warm: 10.4 s for the package and 10.6 s for the audit module (`60-…`, `61-…`). Budget for `fp-build`: `timeout-minutes: 40` cold; a warm run is expected under 5 minutes. A GitHub runner is
  slower than the local machine; the first CI run of the job records the hosted number. The 40-minute cap applies
  only to `fp-build`; comparator time never counts against it.
- **Failure reporting.** Neither job is part of Integration CI, and neither is a required check for PRs outside the
  FP paths. A PR that does not touch them runs neither job, so a FloatLib failure cannot block unrelated work. A PR
  that touches the paths of a job sees its failure as its own red check, and the reviewer must not merge it red. A
  toolchain-bump PR sees the failure too; under the fork-pin policy it either ports FloatLib or records the suspended
  status. On push to `develop` and in the release PR both jobs run, so drift cannot stay hidden. If `fp-comparator`
  does not finish, `fp-build` and its verdict are unaffected. This keeps the existing rule that unrelated PRs are judged
  by Integration CI only.

## Trust boundary and audit

- **Policy.** FloatLib is a proof dependency, like Mathlib: its theorems are used, not trusted as statements. The
  trusted base of FP-1 stays the Lean kernel and the FP-1 statements in this document. Unlike Mathlib, FloatLib has no
  downloaded build cache: CI builds it from source, so the Lean kernel checks every FloatLib proof FP-1 uses.
- **Axiom audit.** `fp/Audit.lean` prints the axioms of every FP-1 declaration and of every FloatLib declaration named
  above. CI fails on any axiom outside `propext`, `Classical.choice`, `Quot.sound` (this excludes `sorryAx`,
  `Lean.ofReduceBool` from `native_decide`, and `Lean.trustCompiler`). Spike: 30 declarations (29 FloatLib, plus `E1.value_isSome`), all within the three
  axioms (`61-fp1-audit.log`). With the route for `−`, the implementation's list drops the three FloatLib `−` lemmas
  and adds `float_sub_eq_add_neg` and the packing lemmas it uses (spike: `b33-subroute-axioms.log`, the same three axioms).
- **Paranoid comparator.** Replay of the FP-1 statements only. A challenge `fp/Challenges/FP1.lean` states FP-1a–FP-1d
  and C1–C8 with `sorry`, and the configurations in `fp/comparator/` name these theorems (see the matrix above) with the
  three permitted axioms.
  `lake comparator --paranoid` exports each named theorem with everything it uses, so the five external kernels
  (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) and Lean's default kernel re-check the
  FloatLib and Mathlib closure that FP-1 actually uses. A full replay of all of FloatLib (1,832 source files at
  `7835e85c`) is not needed for any FP-1 claim. An exemption was rejected: FP-1 is the trust root of the a priori track.
- **Spike through the real harness.** The spike ran `lake comparator --paranoid` in the staged `fp/` package on a
  stand-in challenge: each of the 29 composed FloatLib declarations restated by `type_of%`, C1–C8, and the
  FP-1a restatement `value_eq_match`
  (`build-record/fp1-spike/`, logs `66` to `71`). The run was local, on a shared 8-core machine, under the memory cap.
  Results (times are wall time of one `lake comparator` run, including about 20 s of build and export):

  | Exported set | `leanchecker-paranoid` | `lean4lean` | `nanoda` | `con-leche` | `con-ron` | Lean default | Total |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | C1–C8 and `value_eq_match` (2,477 declarations) | accepts | accepts | accepts | accepts | accepts | accepts | 30 s |
  | each of 23 FloatLib declarations alone | accepts | accepts | accepts | accepts | accepts | accepts | 22–114 s each |
  | `ofFloat_add_of_isFinite`, `ofFloat_div_of_isFinite`, `abs_toReal_add_sub_le_unitRoundoffAt`, each alone | accepts (25–28 s) | accepts (26–30 s) | accepts (4–5 s) | accepts (11–12 s) | accepts (15–16 s) | accepts (20–23 s) | 122–133 s |
  | FloatLib's three `−` lemmas (`ofFloat_sub_of_isFinite`, `abs_toReal_sub_sub_le_unitRoundoffAt`, `isFinite_sub_of_abs_toReal_sub_le_posMaxFinite`), each alone; kernels after the first run by hand or one per harness run (B3.1) | not finished in 45 min (`ofFloat_sub`) or 2 min | "deterministic timeout" (fuel limit) in 16–87 s; harness: rejected | stack overflow in 15–20 s; harness: rejected | accepts (20–30 s) | accepts (33–38 s) | not finished in 7–28 min | — |
  | `float_sub_eq_add_neg` route alone (B3.3) | accepts | accepts | accepts | accepts | accepts | accepts | 33 s |
  | the route with the `+` and negation lemmas that FP-1b(−) and FP-1c(−) use (20,978 declarations) | accepts (32 s) | accepts (38 s) | accepts (9 s) | accepts (20 s) | accepts (30 s) | accepts (32 s) | 184 s |

  The comparator runs the kernels one after another, so a kernel that does not finish keeps the later ones from
  running; the B3 runs therefore ran each kernel alone (`build-record/fp1-spike/README.md`, *B3 diagnostics*). One
  FloatLib declaration causes every failure on the `−` lemmas: the private theorem `NativeBinary64.addComponents_same_equal`
  (`FloatLib/Floats/ExecFloat/Backends/Compiled/Word/Full/Subtraction/Proof.lean:503`, outside `Formats/`), a `rw` chain closed by `rfl` that
  identifies the rounded zero dyadic with a packed zero word for a free exponent. All three `−` exports contain it.
  Without it, an export checks in 18 s (`leanchecker-paranoid`) and 16 s (Lean default); with it, neither finishes in
  20 minutes (7.0 GB and 8.9 GB); with only it replaced by an axiom, the full export checks in 32 s and 25 s. During the
  FloatLib build the whole module took 5.7 s, so only the replay from the export is slow, and not because of large
  numbers. The cause of the slower replay is not determined; the in-build check and the export replay can differ in
unfolding strategy (reducibility hints, cached definitional-equality results). `nanoda` and `lean4lean` fail on it too, and the harness reports both as rejections, so the pre-approved
  exception below could not cover these lemmas (its condition 2 fails). **Conclusion:** FP-1 does not compose FloatLib's
  `−` lemmas. It takes `−` through `float_sub_eq_add_neg` (*Route for `−`*), whose closure has no declaration from FloatLib's
  compiled-word subtraction and passes all six kernels. With this route the statements-only replay is shown achievable
  for every FP-1 part in the spike: `+`, `−`, `×`, `÷`, the decoder, negation and the controls. The decision rule and
  the exception stay in force for the implementation, which states the remaining FP-1d parts (order, `abs`, `max`) and
  may hit other declarations. Their replay is not yet shown; the FloatLib order and negation lemmas they compose
  each pass all six kernels alone (log `68`).
- **Decision rule if a kernel cannot check the closure.** FP-1 acceptance requires a green hosted `fp-comparator`
  run of every configuration in `fp/comparator/`, with all five external kernels and Lean's default kernel. A
  **rejection** by any kernel blocks acceptance, without exception. If a kernel **cannot finish** (crash, time limit,
  memory), the remaining kernels are first run on the same exported set outside the harness (each kernel alone, on the
  harness's export and with the harness's own kernel configuration), and their verdicts, times and peak memory are
  recorded before any further step. Then, in order:
  1. shrink the exported surface: state FP-1 so that it uses the smallest FloatLib lemma that suffices; for `−`, try a
     smaller FloatLib route and a proof of `x − y = x + (−y)` on finite core values;
  2. raise the `fp-comparator` time limit, up to 6 hours (`timeout-minutes: 360`), the GitHub-hosted maximum. This
     never changes the 40-minute limit of `fp-build`;
  3. if a kernel still cannot finish, acceptance is blocked, except under the one pre-approved exception below.
- **Pre-approved exception (maintainer decision, only this one).** It replaces an open-ended reviewer-granted exception.
  - *Kernel:* `leanchecker-paranoid` only, and only for "cannot finish" (time limit or memory). A rejection by any
    kernel still blocks acceptance.
  - *Declaration set:* only FP-1 obligations whose exported closure contains the slow declaration(s) found by the
    bisection in the spike record (`build-record/fp1-spike/`). The record names them. The spike found one,
    `NativeBinary64.addComponents_same_equal`, in FloatLib's `−` lemmas; with the `float_sub_eq_add_neg` route no FP-1
    configuration contains it, so the exception is not expected to be needed. The slow declaration is reported upstream as
    [lean-dojo/FloatLib#4](https://github.com/lean-dojo/FloatLib/issues/4).
  - *Conditions, all required:*
    1. the `x − y = x + (−y)` route and any smaller FloatLib route were tried first and are recorded as failing, or as
       not avoiding the slow declaration;
    2. Lean's default kernel and the other four external kernels (`lean4lean`, `nanoda`, `con-leche`, `con-ron`)
       accept the same set, run outside the harness if needed, with verdicts, times and peak memory recorded;
    3. `leanchecker-paranoid` was given at least the raised limit of step 2 on a hosted runner, and the run is linked;
    4. the slow declaration(s) are named with their module, with a short diagnosis of why the check is slow;
    5. an upstream issue is filed against `leanchecker-paranoid`, or against FloatLib if the cause is a proof that can
       be restructured, and it is linked.
  - *Recording:* the exception, with the links for conditions 1–5, goes in the FP-1 acceptance record and in
    `FP1-results.json`, as a field `paranoidException` on each affected result ID. The independent acceptance reviewer
    confirms that every condition holds; the reviewer checks the conditions and does not re-decide the policy.
  - *Lapse:* the exception lapses, and the full replay is required again, when the upstream issue is fixed in our
    toolchain or a FloatLib pin move makes the closure checkable. The first `fp-comparator` run after such a change
    records this.
  - Any other kernel failure, or this case without all five conditions, falls back to the rule above: acceptance is
    blocked.
- **No partial acceptance without `−`.** If `−` cannot be replay-checked and the exception does not apply, FP-1 is not
  accepted. Acceptance of FP-1 without the `−` parts of FP-1b and FP-1c is excluded, because FP-2a needs `uR − uL`.

## Controls

Each control is one small closed `decide +kernel` check in `CFDLeanFP/Binary64/Controls.lean` (LEAN_PERFORMANCE rules
1, 6 and 9). In the spike, the eight checks build in 0.4 s (whole command 2.0 s, peak 0.8 GB) (`62-fp1-controls.summary.log`).

| ID | Check | Purpose |
| --- | --- | --- |
| C1 | `(ofBits 0x3FB999999999999A + ofBits 0x3FC999999999999A).toBits = 0x3FD3333333333334` | 0.1 + 0.2 rounds to nearest even, not to the word of 0.3 |
| C2 | `value (ofBits 1 + ofBits 1) = some (2^-1073)` | subnormal addition is exact (`eta = 0` for `+`) |
| C3 | `value (ofBits 3 * ofBits 0x3FE0000000000000) = some (2^-1073)` | `3·2^-1074 · 1/2` ties to even: error `2^-1075 = eta`, relative error 1/3 > `u` |
| C4 | `value (ofBits 3 / ofBits 0x4000000000000000) = some (2^-1073)` | the same for `÷`: `eta` is needed and attained |
| C5 | `(ofBits 0x7FE0000000000000 + ofBits 0x7FE0000000000000).isFinite = false` | negative: `abs (a + b) = 2^1024 > maxFinite`, the FP-1c hypothesis fails and the sum is infinite |
| C6 | `value (2 : Float) = some 2` | the kernel literal |
| C7 | `value (if ofBits 0x8000000000000000 ≤ ofBits 0 then ofBits 0 else ofBits 0x8000000000000000) = some 0` | the kernel `max` on signed zeros |
| C8 | `value (if ofBits 0x4000000000000000 ≤ ofBits 0x3FF0000000000000 then ofBits 0x3FF0000000000000 else ofBits 0x4000000000000000) = some 2` | the kernel `max` with `a ≤ b` false and distinct values (2 and 1) |

Here `ofBits` is `Float.ofBits` and `value` is `CFDLean.Exec.E1.value`. The axiom audit is a CI step (see CI).
The implementation adds the instances of C3–C5 to the FP-1b and FP-1c statements, so each control is also checked
against the theorem it illustrates.

## Out of scope

- Any kernel-level, step or trajectory bound: FP-2a, FP-2b and FP-3.
- `sqrt`, `fma`, transcendental functions, and the SSPRK3 coefficient words (`1/3`, `2/3`, `3/4`, `1/4`), which belong
  to E1S-1 and FP-3.
- `Float32`; parsing and printing; NaN payloads and signs beyond what FP-1a needs (FP-1 claims nothing for non-finite
  values).
- Native execution. Applying FP-1 to a compiled run assumes faithful execution of the compiled operations and
  faithful word recovery, with the same wording as E1. FP-1 is a statement about Lean's logical `Float`.

## Downstream interface

FP-2a (local Forward Euler bound for `eulerStepArray`) will consume exactly:

- FP-1b for `+`, `−`, `×`, `÷` in rational form;
- FP-1c for the four operations, to keep every intermediate finite;
- FP-1d `neg`, `abs`, `max`, the order lemma and the literal `two`;
- the constants `u`, `eta`, `maxFinite`;
- FP-1a only through the real corollaries, if FP-2a states a real form.

FP-3 will consume the E1S-1 and E1S-2 declarations by name. E1S is now [accepted](../reviews/E1S/Acceptance.md):
E1S-1 binds `CFDLean.Exec.E1.SSPRK3.step_words` and `local_bound`; E1S-2 binds
`CFDLean.Burgers.Rusanov.ssprk3Stages_mem_sharedBox`, `ssprk3Step_mem_sharedBox`, `ssprk3Step_monotoneOn` and
`ssprk3Step_l1_contraction` ([result map](E1S-results.json)). FP-3 cites these and does not reprove them. FP-1 restates nothing from E1, E1P or
E1S: it uses `E1.value` and `value_isSome` as accepted declarations and the `Scalar Float` instance as code.

## Acceptance conditions for the implementation

Besides the obligations and controls, FP-1 acceptance requires hosted runs of `fp-verification.yml` that record, in
the acceptance record:

- `fp-build`: a cold FloatLib build (empty cache) that finishes inside the 40-minute limit, with its time, and a warm
  run (cache hit) under 5 minutes, with its time;
- `fp-comparator`: for each configuration in `fp/comparator/`, the verdict, time and peak memory of each of the five
  external kernels and of Lean's default kernel, with the job's time limit; or, for the configurations it covers, the
  pre-approved `leanchecker-paranoid` exception of the decision rule with all five conditions linked.

## Freeze decision

The reviewer should decide the packaging (`fp/` package and fork-pin policy), the two CI jobs and their failure rule, the
trust policy with the statements-only comparator replay and its decision rule, the staged `cfdlean` copy, the four statements with their constants, and the controls.
The [draft result map](FP1-results.json) assigns result IDs. The independent freeze precedes Lean implementation.

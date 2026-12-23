# F9 · Preserve the first refused face operands for diagnosis

The [cumulative F9 run](https://github.com/rois1995/CFD_Lean/actions/runs/51162051798)
on `7f2d5382fb7daa1a6556d7455899ed67546caacb`, tree
`fc77e092561d6843704c26bf23c44c21511092bb`, has 28 face-related
refusals in its first two finished affine shards. The two
[receipt jobs](https://github.com/rois1995/CFD_Lean/actions/runs/51162051798/job/158022030883)
and [graded cyclic job](https://github.com/rois1995/CFD_Lean/actions/runs/51162051798/job/158022030974)
preserve receipt artifacts 17604760300 and 17603046328, and native
archives 17604416101 and 17603166109, respectively. All 28 original
case digests were verified from those archives. Their rejected runs
preserve only the case and companion files. The audit index digest is
`8902761f7cb8caf29c03676378b1ac62df458f702eb2053bd16d4ffdcb4d31c1`.

There are 20 `positive-entropy-defect` outcomes, four
`positive-epo-subcell-entropy-defect` outcomes, and four
`ambiguous-entropy-defect` outcomes. They occur at stage label 1 or 3
of the first step. Every record has pressure exactly one in the
initial state. That initial property does not establish a sign on
the later evaluated operands. The independently reviewed feasibility
record is linked privately to this proposal. Its SHA-256 is
`c40bb6e221f3f31200b68292e530d3fefc44eafbe42b6ea17a48b735a19f4939`.
Neither a successful trajectory nor new positive selector credit is
part of this amendment.

## Principles compliance

Apply [block composition](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
at the shared checked coefficient, greedy seed selection, EPO pair
check and existing stage error propagation. Preserve the currently
computed evidence before the error is converted to a reason string.
Derive location from the actual scatter and tableau call. Reuse the
existing native rejection and the F7 isolated pair checker where
its documented parameter range covers the actual normalized pair.
The independent check must compare the exact decoded data, effective
coefficient and the signed enclosure. Do not copy the solver or
evaluate an ungated continuation beyond a failed stage.

## Block coverage

- Inventory: d54dfcdb42bc4bc4ce586681b512eaf1d8fc48ce, derive F9 capture call sites in FVMain.lean and FV2Main.lean, the periodic and physical paths, Prepared.selectSpeedUsing and NativeGreedy callers, PhysicalSpeed.physicalSpeed, the indexEnds and cellOccurrences pair checks, and the low/high stage failure paths in PhysicalStage and ReconstructionBlendExecution. Classify availability from a typed failure result, not from a guessed status string.
- Cases: affine-originals, checked-selector, euler-occurrence, blend-pass, binary-failure-binding, inherited
- Cover: affine-originals | Exactly the 28 archived cases of the two identified shards | one bounded diagnostic invocation per original after freeze, verify old refusal tuple and captured operand binding, preserve all original bytes
- Cover: checked-selector | F9 checked face pair in both drivers and compatible periodic/physical paths, including endpoints, wave-bound or greedy final seed failures | record actual attempted coefficient in original orientation and checker normalization, typed refusal and tried precisions where computed
- Cover: euler-occurrence | EPO pairing at an interior or exterior endpoint and inside a cell chain | record only the pair actually checked, with node/incidence or the actual chain position
- Cover: blend-pass | Low/high candidate handling in existing conservative blend strategies | record which existing pass raised the terminal refusal, with no change to fallback and factor choices
- Cover: binary-failure-binding | Shared F9 stage capture, original refusal and optional standalone sidecar | verify case bytes, binary identity, step, stage, clock and first failure status; reject mismatch between sidecar or compared operands and the claimed archived input
- Cover: inherited | Unrequested sidecar, no materialized pair in failure, native replay, ordinary APIs in F6–F8, nominal budget-only refusals, and existing positive controls | same original exit and stdout, successful traces and previously frozen checks, no new claim for a missing pair

## Claims and hypotheses

An opt-in report is evidence for one terminal checked refusal. It
carries the exact case and binary digests, the original refusal
tuple and terminal location, stage time and step, the existing
branch and checked pass when relevant, raw binary64 state and
coefficient words, original area and orientation, the normalized
pair (including effective speed) used by the checker, computed
precision information and native typed bounds when available.
The speed-check route identifies the axis-aligned normalization
with a unit normal, the oblique normalization with the raw area,
or the direct EPO pair check. On axis-aligned and oblique wave-based
policies record the selected wave or area seed. The seed is absent
for endpoints and legacy. The direct EPO pair check records the raw
oriented area and native rate word without reorientation. It uses
the existing reference checker, EPO logarithm terms and the actual
attempted precisions from 160, 320, 640 and 1024 bits.
Location is a tagged interior face and node, boundary face and node,
or chain cell, axis, sample, and edge. Obtain it at the check site.
Do not infer it from the historical incidence field, which may contain
a cell number in an EPO failure. Determine the real site for all four
EPO+endpoints refusals with historical incidence 1.
Use explicit absent data when a field is inapplicable or never
computed. In particular a pure wave-search refusal or a cell-budget
failure must not be reported as a checked pair. Retain the already
computed bounds and attempt sequence on the error path. Do not
retry the checks to obtain a different precision or coefficient.

A terminal refusal is the failure returned to the current driver
printer. A recoverable face earlier in a scan must not replace the
terminal error from a later check. Record only the terminal refusal.
For the same binary and input, enabling the report must leave that
refusal, exit code and stdout unchanged. For successful
captures the complete native trace must match with the flag enabled
and disabled in that same binary. Across rebuilt binaries, keep each
actual digest and compare decoded stage words and trace content
with the intentional binary binding accounted for explicitly.
The frozen raw refusal with ambiguous bounds remains byte-stable.
A new sidecar identifies its mathematical result as inconclusive
while retaining the original process outcome. Changing the
existing raw outcome mapping is outside this amendment.

## Executable crosswalk and pins

Provide an explicit F9 capture option `--f9-refusal-evidence FILE`
in the `fv1d` and `fv2d` standard capture paths and the `fv2d`
`--f9-spatial` capture path, through the shared F9 driver. Reject
combinations with `--f9-verify`, either expand mode, F7/F8 cases or
other non-F9 cases with the existing incompatible-options reason
from the shared F9 driver. When the option is absent, keep the same
parsing and outputs. A successful capture or pre-execution refusal
produces no sidecar.

Use the existing checked atomic artifact writing mechanism. Resolve
symlinks when checking that neither the sidecar destination nor
its temporary FILE.part aliases the case file or native trace
destination. Write only after the refusal tuple has been fixed,
with a separate error handler. On I/O failure report to stderr and
clean up a possible partial sidecar. Retain the original stdout and
exit status. Version the sidecar as `f9-refusal-evidence-v1` with
`guarantee:false`. It is independent of the native capture and
must never be treated as an ordinary or compact trajectory.

The typed diagnostic payload sits under the existing String API.
Keep faceReason, waveReason, probeError and greedy probe outcomes,
the replay trace refusal, F7/F8 prepareStage and existing proof
statements verbatim. Keep the existing successful path and records.
The 28 diagnostic inputs are bound by the exact original digest
map above. Root cause, access to the actual operands, and archived
positive/negative evidence are distinct. No change to a theorem
hypothesis, scientific threshold, precision budget, time schedule,
solver arithmetic, or credit rules is proposed.

## Acceptance checks

Check representative existing F9 1D and 2D capture paths and
the archived affected pairs in an isolated installation, at
existing per-case resource bounds. Reconstruct the applicable
branches from source. Check the same refusal and status with and
without the flag on the same rebuilt binary. Verify against the
already archived original refusal where the candidate is the same
apart from diagnostic production. Confirm original outputs,
package digests, replay, and existing negative controls. Check
the positive-defect and ambiguous classes without treating an
ambiguous interval as success. Use an applicable F7 pair control
and independent arithmetic after capture. If the F7 public query
does not accept an actual coefficient at that precision, retain
that distinction and use the exact same mathematical bound with an
independent control that covers the declared precision. Do not
claim a checker result for a case without sufficient evidence.
Check altered binary binding, case digest, raw/effective coefficient
and stage clock. Verify that native replay, receipt and coverage
readers, and the selector credit tools reject the sidecar and grant
no credit from it. Its inconclusive classification must not change
the old receipt status. Check that the added CLI option obeys the
incompatible-options and I/O behavior above.
Any scope outside the 28 original diagnostics
requires separate authorization as applicable and independent freeze.

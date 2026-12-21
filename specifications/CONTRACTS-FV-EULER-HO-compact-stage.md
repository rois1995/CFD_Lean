# F9 compact stage evidence resource amendment, revision 5

This amendment addresses the nine mandatory findings of the independent
read-only Opus 5.5 medium review, session 3e1e3b95-d74b-40cb-aea8-c1c2e447130b.
Revision 3 addresses the five remaining mandatory findings in Opus
session b09bbcbb-ec11-4f50-9e40-54b6e66ebd75 on revision 2.
Revision 4 addresses N1 and N2 from Opus session
da1945f9-0434-445c-9eb0-6de86c3f3a93 on revision 3.
It concerns the frozen 8×8 common-time comparison at t=1/8, not the
spatial or entropy acceptance criterion. No production code is changed
under this scope before independent FREEZE.

## Original record

The archived ordinary-profile results remain part of the campaign. Each
successful run below reached t=1/8 with 32 steps and native replay. Each
failure was a resource-exhausted capture with reason report-limit. Its
first failing zero-based step is given below. A skipped case following
the first report-limit outcome was not executed. The archived runs
used fv2d SHA-256
`84ba05eff89e32c0b7cc7d503aa9370896243bc7d44663f9c5841f51750b4b45`.
They are historical diagnostics. The v2 MUSCL boundary closure
changes the relevant transfer and update words relative to that
binary. Use none of the archived 1/256 results as a generation in
a compact comparison. Run every compact generation, all four
current FE scale replays, and their native verification using
one identical executable digest for the entire 8×8 study.

| Correction and reconstruction | dt=1/256 | dt=1/512 | dt=1/1024 |
| --- | --- | --- | --- |
| EPO MUSCL | 32 steps verified | step 50 | skipped |
| EPO WENO-JS5 | step 20 | skipped | skipped |
| Strict blend MUSCL | 32 steps verified | step 41 | skipped |
| Strict blend WENO-JS5 | step 28 | skipped | skipped |

| Archived input | SHA-256 |
| --- | --- |
| f09d-equal-2d.log | e6ef1d108280d212d84be966a0b9a6c947e1ce53b0cdc914d2eef9a350b13443 |
| f09d-equal-2d-snapshot-0519.log, intermediate snapshot | 559cb2fa99aeba8adf2fd475711f112fd51396f55b3c83ba4691408a9cb75da9 |
| f09d-original-equal-time-8x8.tar.zst | fa89d63c39b8dd79ab2460c1208a8e1ddc3778c3135fd092ceeb866cf16e3874 |
| Original projection script | eddc5f5e8f32668816fab2fb9b7ab884a4b3dad87dc500949ec3a4fa28673042 |
| Original projection log | 2dc571c729b06002832b0e894eb8c5823ff896fb280220e0a228187d7dee014a |
| Revised projection script | d472bb470291ec15b5a977fd78a7c3e5bb7c1448cfce68431fedcc5b0adbac71 |
| Revised projection log | 73ebbe84ab49b9001d559e9f13445357b4c49efef002999c7397dbef6d91c05f |
| 32-step EPO MUSCL run envelope trace_sha256 | 046f153ed2e04545f607f80b4dd588e4e12725af12dabd57b5f4522666d3a3b2 |
| 32-step strict blend MUSCL run envelope trace_sha256 | 8536b2b8b35fe6d563057e527080fc03b11be742ef7a83074c9a0fde03cc66d2 |

The separate 5×5 graded control cannot discharge this 8×8
obligation. This scope leaves all its observed outcomes intact.

## Format and exact execution contract

An explicit case `evidence.kind = "f9-stage-compact-v1"` requests a
schema-1 capture to `OUTPUT/f9-trace.json` through the usual
`--case FILE --output OUTPUT` path. Both installed drivers use the
same recorder for every previously admitted periodic, physical and
copy-owner F9 stage route. The profile is passed through the physical
and periodic adapters and their shared recorder. The default stage
profile keeps its current evidence kind, path and arithmetic. The
separate spatial profile keeps its command and limits. The compact
header keeps `schema_version`, `kind`, `guarantee: false`, the compact
run and a `trace_sha256` computed from that run by the existing
canonical-envelope rule. Case, executable, mesh, numerical method,
options, schedule and final summaries remain bound in that run.
The run object is identical to the ordinary run except for the
`steps` projection and the expected case digest for its own
input file. Cross-profile comparisons verify and then remove
that single case-identity difference.

Keep the per-step fields `step`, `time_word`, `dt_word`,
`next_time_word` and `components` word for word. The signed
component integrals remain in `components` at each step. An
executed visit has ordinal (step, zero-based position in the
step's ordered `stages` array). For every visit keep label, kind
and output words. Keep the forward evaluation clock, cell rates,
oriented integrated interior and exterior transfers in exact mesh
order, and mean entropy ledger. For each pure tableau combination
keep its `epo_stage_checks` whenever the ordinary row has that
field. Word fields use the existing bit-pattern strings
(`CaseFile.word` and `nativeWords`). These are decimal strings
representing unsigned bit patterns. There is no conversion
to decimal floating-point values. The run's existing `initial_words` supply the
first forward input. Each subsequent forward input must equal the
immediately preceding executed visit's output, including across
step boundaries and after pure tableau combinations. The compact
projection verifies this exact word link and stores no duplicate
`input_words`; successful replay checks the link on regeneration.
The two original 32-step sequences satisfy the link for every
forward visit. Test it additionally on all three supported
tableaux, all schedule forms and the other admitted stage routes.

For every row store `regenerated_stage_sha256` using SHA-256 of
the UTF-8 bytes of Lean `Json.compress` of the unchanged
`f9-stage-v1` row, with no trailing LF. For the compact format the forward visit
object has exactly the keys `label`, `kind`, `output_words`,
`time_word`, `cell_rate_words`, `mean_entropy_ledger`,
`regenerated_stage_sha256`, `interior` and `boundary`. Each
face entry in the latter arrays is only its original
`transfer_words` array. The arrays follow the corresponding
`run.mesh.inside` and `run.mesh.outside` orders, so a transfer's
orientation and owner/incidence come solely from its exact mesh
entry, with the original sign. Keep face counts, order and the
mesh digest in the verified envelope. The pure combination keys
are `label`, `kind`, `output_words` and
`regenerated_stage_sha256`, plus `epo_stage_checks` when that
field exists in the ordinary combination. The pinned v2
projection pilot implements precisely this shape. The digest includes the omitted
input words, node and orientation details, raw and applied
quadrature samples, limiter factors, F7 policy entries, EPO and
blending evidence, and all other ordinary row fields. The
digest's position is the ordinal in the unchanged ordered step
structure. Changes to any of these fields, missing or repeated
visits, or reorderings must cause a mismatch. The ordinary and
compact input files differ in their selected evidence kind; the
cross-profile control compares the complete ordinary visit
digests and projected payload after the separate case identities
have been verified.

`--case FILE --f9-verify CAPTURE_DIR` uses the ordinary shared
replay and identity guards, and regenerates the same complete
ordinary observer data for the exact initial words and schedule.
The verifier projects each regenerated visit and compares the
entire regenerated canonical compact envelope. Full records are
transient unless one ordinary step is requested. Successful
compact replay reports `status: "verified"`,
`level: "binary64-replay"`, `guarantee: false`.
It makes an execution observation.

`--case FILE --f9-verify CAPTURE_DIR --f9-expand-step INDEX --output EXPANDED_DIR`
is the only expansion spelling. INDEX must match the complete
ASCII grammar `0|[1-9][0-9]*`, then satisfy
`0 <= INDEX < step count` of the complete compact report.
The empty string, `01`, `1_0`, `+1`, negative and non-ASCII
spellings are refused. Regenerate through the same observer, retain only the
selected complete step, and write `EXPANDED_DIR/f9-expanded-step.json`
only after the whole compact report and all its visit digests
verify. This file has schema version 1, kind
`f9-stage-expanded-v1`, level `binary64-replay`, `guarantee: false`,
the compact `trace_sha256`, `case_sha256`,
`executable_sha256`, `step_index`, and the ordinary `step`
record with all its fields. A separate `step_sha256` is the
SHA-256 of `Json.compress` UTF-8 bytes of that complete step
with no LF, so it specifies the bytes covered by the expansion
output. Its verification relies on the already replayed complete
compact report and its ordered visit digests, not on comparing
with a stored step hash. Invalid index or options, inadmissible
report kind, any altered data or identity, invalid source case
and oversized output must refuse before an expansion is
written. Apply the same 64 MiB JSON plus one LF bound to the
single expansion file. Refusals after recognising a compact case
use kind `f9-stage-compact-v1`; malformed command grammar rejected
before case discrimination uses the existing ordinary failure
envelope. No output file is created on refusal.

Compact evidence feeds only the common-time pair comparison
and its execution checks. The already required degradation
counts, high-order transfer activity, active factors, cells by
effective order and first fallback reasons continue to require
ordinary-profile runs where the full data fit. The compact
common-time comparison cannot satisfy those campaign
obligations. The one-step expansion is an inspection pathway
with its own negative controls, not a way to count those
still-required full-run reports.

## Cost, acceptance and unchanged numerical rules

The revised development projection preserves the EPO
combination entry, omits redundant forward inputs, and keeps
a complete compact envelope. It measured 5,993,521 bytes for
EPO from 42,064,371 and 4,953,794 bytes for strict blend from
51,397,594. These are measurements on two prior 32-step runs,
not capacity guarantees or a product verdict. Retain the
3600-second timeout and 8 GiB no-swap cap separately for long
capture and replay, and the 600-second and 4 GiB caps for short
controls. Keep the 64 MiB JSON plus one LF cap both for ordinary
and for compact stage reports, the 256-step and 256-cell stage
bounds, ordinary case and spatial bounds, analysis precision and
all prior calibrated guards. In the compact recorder's running
guard, count the sum of canonical byte lengths of **projected**
step objects, plus the same one-byte allowance as the ordinary
running guard. A running breach reports the zero-based index
of the first projected step whose addition exceeds the bound.
Then apply the exact canonical envelope byte count including
the single LF before writing any file; a final-envelope breach
reports `report-limit` as a final resource failure and no
successful run. An expansion uses its own exact encoded file
length. The ordinary recorder still counts full ordinary steps
with its existing running and final rules.

Before long runs, overlap the ordinary and compact profiles
on small installed cases in both binaries. Exercise every
admitted adapter family, all tableaux, all time policies, both
high-order methods, compatible first order and historical choices.
Derive axes from the independent F9 census and the actual
`scripts/f9_executed_keys.py` tuple recovered from the ordinary
replay. Bind the compact counterpart by its independently checked
canonical projection and visit digests to the same tuple with the
new evidence kind. Require executed ordinary/compact overlap
for each applicable value on every axis **in each installed driver
where that value is admitted**. Include legacy/endpoints/wave-bound/
greedy speed routes, absent correction, explicit `check`, `epo`
and `blend`, and the accepted spelling `invariant_domain.mode`.
Include each named MUSCL limiter, with the separate periodic
2D `none` path and relevant `none` paths in other adapters.
Exercise periodic uniform, explicit-equal and graded line,
periodic Cartesian and sheared plane, bounded uniform and graded
line, indexed rectangles and sheared quadrilaterals, and
copy-owner variants. Use all three tableaux and all four time
schedule forms and every eligible realized physical branch,
including both walls, symmetry, the four open regimes
and far-field. First order has no independent correction or
limiter; retain the explicit refusal controls.

In each driver check a successful ordinary/compact overlap
for plain forward, EPO forward and blended forward rows.
In each driver, for **both** SSPRK2 and SSPRK3, exercise pure combination
rows with `epo_stage_checks` (an EPO run) and without that field
(a non-EPO run). Check those exact keys and values in each
regenerated row. Exercise periodic MUSCL separately in the
plane, including its `none` path. Covering individual axis
values alone cannot discharge these shape controls.

On triangular and nonaffine polygonal copy-owner inputs the
current ordinary F9 stage adapter refuses first-order input in
the shared mesh decoder, before stage execution. Use
`legacy-shape-triangle` and `legacy-shape-trapezoid` from
`scripts/check_f9_boundary_routes.py`, requesting first order
explicitly. Run each with ordinary and compact evidence in `fv2d`.
Require exit code 2, `status: "refused"`, the selected profile
`kind`, no `f9-trace.json`, and the exact per-fixture reason:
`shape` for the triangle and `invalid-boundary-cell` for
the trapezoid, under both profiles. Require these exact
negative overlaps until the shared first-order adapter is
available. Keep the first-order
keys open in the independently derived composition inventory.
They require positive overlap on both profiles once the shared
adapter lands, before cumulative F9 ACCEPT. Geometry-dependent
nonstructured high-order and F8 physical closures use their
already frozen F12 prerequisite rules. Keep the historical
first-order copy-owner run and its preservation controls distinct
from F9 stage evidence. A resource format change cannot move
or remove any of these obligations. Independently compare every digest,
canonical projection and preserved field. Verify an expansion
bit-for-bit including raw and applied records. A changed
retained output word, clipped or reordered visit, changed
clock, altered omitted-record digest, changed oriented face,
wrong mesh/case/binary identity, invalid expansion grammar
and bounds, or a mismatched report kind must refuse. Include
exact-limit/one-over controls with a smaller injected bound.
A failure or inconclusive result retains its exact status
and records the applicable first stage. No automatic fallback
to ordinary capture or to another calculation.

For the compact common-time reruns use the frozen 8×8 unit
square states, exact time-dependent exterior data, t=1/8, and
dyadic steps 1/256, 1/512 and 1/1024 with the original stop rule.
Use the admissible CFL and halve only within the original
scope. Both error norms are volume-normalized L1 of decoded
density. Pin the spatial comparison scale per method and
correction from its own first independently verified FE
visit on that same chart, dt=1/256 at t=0. Form each density
residual as minus the signed sum of the actual integrated
mass transfers divided by the verified cell volume and
compare with the analytic cell-average time derivative.
The scale is T × that volume-normalized L1 difference with
T=1/8. Compare the independently decoded final densities
of successive verified runs at t=1/8 and require their
normalized L1 difference to be strictly less than one tenth
of the pinned scale. Rerun the single FE visits on the compact
implementation binary and establish word equality of their
initial and applied transfers against the pinned source visits
before using the fixed scales. A mismatch is an open result
requiring review, not a reason to recalibrate the threshold.
The comparison analyzer must bind the native verified envelope
and the scale inputs; it cannot accept an arbitrary threshold
argument for this grading decision.

The source of the four scale values is the bound native
one-step evidence listed below. No numerical input, arithmetic
order, Euler guard, time method or time threshold may change
for any mode. This includes all previously approved EPO
checks and budgets, zero direct allowance, strict blend
budgets, spatial slope cutoffs (MUSCL 1.75 interior and 1.5
boundary, WENO-JS5 3.5 interior and 3.0 boundary), the
greater-than-90-percent active transfer threshold and
all byte, cell and step limits. This resource proposal
cannot resolve the strict blend accuracy obstruction.

Scale receipt SHA-256: a10398839849bd0a4f5c7bba34c174252c77773af8ca60b039a1c242ad0432a3
Source fv2d SHA-256: 2cecc177cd800fa18a2f1f062d81ef1d81cfb99a2a36d1f0bb8a3358f91bd6b4

| Correction | Method | Scale | Strict upper threshold |
| --- | --- | ---: | ---: |
| epo | muscl | 0.012822841765934007 | 0.0012822841765934008 |
| epo | weno-js5 | 0.003236961408584897 | 0.0003236961408584897 |
| blend | muscl | 0.059071627522112105 | 0.0059071627522112105 |
| blend | weno-js5 | 0.05885248584361908 | 0.005885248584361908 |

| Correction | Method | Case SHA-256 | Verified payload SHA-256 | Ordinary visit SHA-256 |
| --- | --- | --- | --- | --- |
| epo | muscl | `4663bc89ddc9bc4566138542e564ede014f0a56b7375ec16068bcf09119982f4` | `f02a805e7e2e72afe10df4946dd7e6d00896f735e71399dd4452e6c93c038f28` | `121d28318e21825c77393fe9fafdb16ebb4cfe67572c32d7910d1db9d4dda243` |
| epo | weno-js5 | `68ff84e1da1d9cd55d6a0ee25488ac96c6967867ba9ac4e20c54327af03f1808` | `1ef5df4152799d3c34eb9affd96fd9f97e14d622eb5f7ff92ecb0f64589756b1` | `c6d8d583c53fd2d511a638aede9c5f21a91cedf4f559e0ab2f7a059d8e33a00b` |
| blend | muscl | `4ec4889275ba5d83312a57ee35b162d169f19e83b0c0d68c4ae8aa5fdedf7c24` | `6928ea729a819dd24da9eeb5a5d6f8cf017c3fd409156a52fb76e4fc8befe556` | `13240a631f194bae573f9d385f944d481b95d0eba40138ec3efae5e4dccf4a40` |
| blend | weno-js5 | `3270cb93ead134fda7009fa52a611aceed91d397fb560512226e4fd2cf882267` | `a0ef7a03d2104ca55b5254587c1b146347fa0cbd5ad70f51884fb57f82ccd09a` | `1145807802582ab5a1405d4aeee8cc6dd5fa7b07c7b7aa1598ad9f3df9fd80ab` |

The archived scales, cases, raw captured outputs and successful native
replay status receipts are in f09d-8x8-spatial-scale-with-status.tar.zst,
SHA-256 875072857bf186175283bec9eb20d358161050dc5068859491d2d6168bed4968.
For an additional shape and input-chain diagnostic, the same private
projection script ran on 446 installed ordinary traces from the
published F9D evidence union. Its log f09d-compact-ledger-composed-projection.log
has SHA-256 c8f889258b3987c25d5ce099f5513a0f03388ff85bb251066d928d3eaee89e04.
These are development measurements, with no successful compact
product replay claimed. The diagnostic included 232 installed
line traces and 214 installed planar traces on the two recorded
executable digests. The planned planar periodic MUSCL controls
still need their native ordinary/compact overlaps.

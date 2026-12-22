# F9 · Preserve the frozen temporal scale across EPO receipt metadata

The [exact cumulative candidate](https://github.com/rois1995/CFD_Lean/pull/426)
at `7f2d5382fb7daa1a6556d7455899ed67546caacb`, tree
`fc77e092561d6843704c26bf23c44c21511092bb`, rejected the WENO-JS5 EPO
8×8 comparison at the frozen forward Euler scale digest check.
[Job 158022018748](https://github.com/rois1995/CFD_Lean/actions/runs/51162051798/job/158022018748)
successfully captured and natively replayed the scale stage. Its archive
17592551714 has SHA-256
`346016b2fe5bb210137084cb9bf82251568a5dd281fc723f368f50e1c459ade8`.
The historical archive `f09d-8x8-spatial-scale-with-status.tar.zst`
has the frozen SHA-256
`875072857bf186175283bec9eb20d358161050dc5068859491d2d6168bed4968`.

Comparing those decoded stages found exactly three added fields on
`epo_stage_checks.cells[i].budget_residual` for each of the 64 cells:
`precision_bits`, `witness`, and `identity_id`. Each current record
reports an outward interval at the existing row precision of 160 bits
with a null identity. All other fields, including residual bounds,
raw and applied samples, transfers, and output words, are identical.
All 64 cells pass the independent EPO audit with the complete receipt.
The current full stage digest is
`0102ef560052a4b2b04d35b30628122421cc8ee397da157ecef05ac873499a92`.
Projecting these three fields away gives byte-identical canonical
stage data with the original digest
`c6d8d583c53fd2d511a638aede9c5f21a91cedf4f559e0ab2f7a059d8e33a00b`.

## Principles compliance

The [block-composition rule](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
applies to the shared compact temporal scale verifier
`scripts/f9_temporal_contact.py:compact_scale`, used by the standalone
summary and the installed temporal campaign. Reuse
`scripts/check_f9_epo.py:inspect` on the full modern receipt. Apply one
projection at this frozen evidence boundary and retain full native
replay and full witness verification. Keep the solver, report writer,
raw report schemas, and all other callers on their shared paths.

## Block coverage

- Inventory: 7f2d5382fb7daa1a6556d7455899ed67546caacb, derive the four scale pairs from COMPACT_SCALES, both callers of compact_scale and the installed time convergence matrix in .github/workflows/f9-samples.yml.
- Cases: epo-muscl-scale, epo-weno-scale, blend-muscl-scale, blend-weno-scale, legacy-epo-scale, invalid-modern-scale, reconstruction-budget
- Cover: epo-muscl-scale | Existing FE witness before MUSCL EPO compact common-time comparison | full native replay, independently audited modern EPO metadata, equality to the frozen stage after the exact projection
- Cover: epo-weno-scale | Existing FE witness before WENO-JS5 EPO compact common-time comparison | same shared verification, exact archived WENO observation and installed time campaign
- Cover: blend-muscl-scale | Existing original blend MUSCL FE witness | exact current full-stage hash against the original pin
- Cover: blend-weno-scale | Existing original blend WENO-JS5 FE witness | exact current full-stage hash against the original pin
- Cover: legacy-epo-scale | Previously supported saved EPO receipts with exact full-stage digest | original replay and digest requirements retained
- Cover: invalid-modern-scale | Changed stage bounds, state, transfers or invalid metadata and missing immutable bindings | full and projected paths reject
- Cover: reconstruction-budget | MUSCL and WENO-JS5 with --correction blend-reconstruction, via new_scale | preserve existing dynamic scale and controls

## Claims and hypotheses

Let `S` be the complete replayed forward Euler witness and
`π(S)` the stage with exactly the three validated annotations
removed from each EPO cell's budget residual. Every other field is
copied unchanged. The projection applies only to a full EPO stage
that passed the existing replay, schema, case hash, trace hash,
identity, executable, mesh, initialization, dimension, tableau
and step checks. Require the exact declared field sets and reuse
the independent EPO audit to validate bounds, precision and witness
hypotheses on the complete native stage before projection. The projection
accepts only an outward-interval witness with a null identity and a
precision equal to the cell precision. Check the original
full-stage digest first, so an exact saved legacy record does not enter
the modern EPO audit.
A partial modern annotation set, unknown key, altered residual
bound, invalid identity or inconsistent precision must fail. Never
use a projected stage as a native replay input or replace the
full saved receipt or its digest.

Compare the canonical bytes of `π(S)` with the original stage through
the same historical SHA-256 binding. For the archived WENO pair,
confirm exact bytes directly as well. If a surviving numerical field
differs from the frozen stage, the existing hard failure applies.
Use the same frozen scale and strict tenth-of-scale time threshold.
The original blend continues to require exact full-stage equality.
The [compact scope](CONTRACTS-FV-EULER-HO-compact-stage.md) fixes
the scales, inputs and clocks. Report current/exact and historical
digest identities separately.

## Executable crosswalk and pins

The shared scale verifier feeds both the installed campaign and the
offline development summarizer. Keep the original `COMPACT_SCALES`
binding for all four pairs, as well as native replay, case bytes,
binary/mesh bindings and the 256, 512, and 1024 step denominators
and common final time. The drivers' native `--f9-verify` operation
retains the full report check. No new tests use modified scientific input
or confer trajectory credit on a different case. The in-flight
candidate's artifacts and archived refusal remain evidence for that
candidate. The next candidate requires exact CI and cumulative
acceptance.

## Acceptance checks

Check the archived WENO-JS5 and any available original-case MUSCL
evidence before rerunning a fixture. Recompute the frozen digest
and check the new full raw digest separately. Assert both public
verification call paths still use the same check and old receipts
retain their original semantics. Test mutations of one residual
endpoint, a numerical stage field, an unknown/partial metadata
field, a forged identity, and a mismatched precision. Confirm both
original blend code paths and the separate reconstruction-budget
path still use their original bindings. After independent FREEZE
and focused review, rerun installed comparisons with the exact
new candidate and record the time and artifacts. No resource cap,
threshold, accuracy target, solver arithmetic, or scientific
guarantee changes.

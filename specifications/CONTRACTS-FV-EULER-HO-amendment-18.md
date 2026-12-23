# F9 · Diagnose two terminal Euler mean-budget checks

Freeze the diagnostic payload, inherited behavior checks and four archived
inputs below before implementing or invoking the extension. Baseline
`607daaf8e063f4465966e6d0c3abf6e59fa1974f`. The
[F9 contract](CONTRACTS-FV-EULER-HO-proposal.md) and
[refused-face evidence](CONTRACTS-FV-EULER-HO-amendment-15.md) remain the
scientific and executable baselines. This amendment gives no selector
credit and introduces no entropy allowance, replacement input or method.

## Principles compliance

Use the shared weak mean checker, the existing interval evaluation and
the atomic refusal publisher. Attach operands to an already selected
failure at the two caller sites. Reuse typed states, ordered incidences
and the actual boundary projection of `weakBudgetAt`. Carry the extension
through the existing executable paths for both dimensions. Respect the
[block composition rule](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
and keep the exact-real mathematics and arithmetic backend separate.

## Block coverage

- Inventory: 607daaf8e063f4465966e6d0c3abf6e59fa1974f, enumerate `f9_compiled_amendment_routes.installed_rows` with `f9_amendment_inventory.profile_keys`, restrict correction to `epo` or `blend`, then cross-check `Driver.execute`, `runPhysical`, `PeriodicRun` and `PhysicalRun.runScheduled`, and expand grading recipes and affine variants with the existing producer census
- Cases: epo-forward, blend-low, alternate-profiles, boundary-projection, control-retention, pair-retention, no-checked-residual
- Cover: epo-forward | all compatible periodic and physical paths using `advanceEpoLedger` with positive stage step and available radial samples | diagnostic on the refused mean with exact sample weights and actual stage identity
- Cover: blend-low | all compatible periodic and physical paths using `prepareBlendStage` with a realized step after the low transfer update | diagnostic at the low mean before searching the correction factor
- Cover: alternate-profiles | ordinary and compact in both dimensions, spatial for an admissible indexed physical chart with one prescribed FE step | identical projection from the checked operands, reject an altered profile or branch
- Cover: boundary-projection | same ordered internal, periodic and external incident terms and south/north or endpoint sign as the weak mean budget | verify single accounting, prescribed and exterior transfer classification, and an altered patch or incidence
- Cover: control-retention | all inherited stages and schedules that reach either caller | successful trace parity and no sidecar on success, failed publish preserves the original refusal
- Cover: pair-retention | A15 face, subcell and other existing reports | byte-identical pair schema and data, no means attached to an unrelated failure
- Exclude: no-checked-residual | first-order mode with either correction fails dispatch, stage preparation without a step and inadmissible inputs can fail before the mean check, EPO tableau combination and reconstruction blend use different caller sites | original format and outcome, no projection from another site

Before producer and affine refinements, the shared census has 14,976
ordinary, 14,976 compact and 512 spatial selectors for each correction.
These are applicability counts, conditional on reaching the terminal
check. They do not characterize the sign of a concrete trajectory.
For spatial, the decoder also requires `euler-physical-v2` and excludes
copy-owner. Retain the applicability distinctions for non-affine and
degenerate charts. The first independent review must reconstruct these
rules without treating the listed counts as input.

## Claims and hypotheses

- **F9-P1-EPO.** Bind the rejection in `checkWeakSeedEvidenceWithCache`,
  called by `advanceEpoLedger`, to the actual forward update and its
  already constructed budget. The weak mean identity branch uses the
  actual exact weights.
- **F9-P1-CLASSIC.** Bind the rejection in `checkWeakMeans` to the low
  candidate from `advanceFromTransfers`. This caller passes no exact
  weights to the identity test. Preserve its refusal prefix and stage
  location.
- **F9-P1-STATUS.** The new typed optional payload observes the terminal
  path only. It records binary and case digests, step, FE label, cell,
  time, weights, volumes, gamma, binary64 sample and state words,
  actual internal and external transfers, incidence order and sign,
  the boundary projection and the exact-identity branch. Its
  precision and dyadic interval are the ones used by the original
  checker. Keep the sequence 160, 320, 640, 1024 and its stopping
  rules. Identify separately a strictly positive lower endpoint,
  an interval that intersects zero and a failed interval evaluation.
  If no enclosure exists, record that fact without manufacturing bounds.

Principles for all three result bindings are block composition, arithmetic
refinement and executable evidence traceability. The instrumented check
must preserve the projection to the old decision, including error
reason, and preserve the existing soundness theorem on the accepted
branch. Output metadata on a rejection grants no result about a
trajectory, an unvisited cell or the PDE.

For an admissible terminal output and a well-defined budget, independently
reconstruct the signed residual `H(U64) - C` on the decoded words.
Here `C` is the weighted entropy of the same sampled states minus
`dt / volume` times the outward scattered entropy transfer. Reconstruct
`UQ = Uin - (dt / volume) * outwardSum(decodedTransfers)` exactly in
rational arithmetic. Compare `H(UQ) - C` using the same `C`;
`weakBudgetAt_output_irrelevant` justifies keeping the budget fixed
for this change. Enclose the entropy terms with independent outward
logarithms. Keep update rounding, incident internal flux and incident
external terms distinct. For face-level attribution, use the same
shared factorization of `weakBudgetAt` for the diagnostic and checker
and preserve its output-irrelevance proof. When terms cannot be
separated or the relevant comparison encloses zero, report the
corresponding classification as inconclusive.

## Executable crosswalk and pins

Use `fv1d` and `fv2d` through the existing
`--case FILE --output DIRECTORY --f9-refusal-evidence PATH` command.
For the spatial profile use the existing `--f9-spatial` modifier.
Use the atomic publication path in `EulerHO.Driver.writeRefusalEvidence`.
Retain A15's pair-only bytes. Give the optional mean payload a distinct
typed variant with the original exit and stdout, and `guarantee:false`.
Only produce that variant through the two named callers.
Mark the actual time with `atTime`, and preserve the diagnostic in
existing error-prefix and location conversions. Attach the failure
payload from values already computed by the original comparator, with
no second interval pass or new precision branch. An explicit accepted
source-pin set for the subsequently reviewed exact bytes may be added
to `EPO_MEAN_SOURCE`; preserve all existing exact alternatives.

Use only the following archived inputs in the first experiment. Check
their input bytes against the SHA-256 values before invocation. Keep
the original artifact identities in the evidence record.

| Role | Expected observation | SHA-256 |
| --- | --- | --- |
| EPO uniform pressure wall, Superbee and legacy, fixed FE | Original mean-budget refusal at step 0, label 0, cell 1 | `61b015cb89c1862d0f6fb20ca44152681a70a90d9402b778f3d5f6a197b3ad3d` |
| EPO matched graded control | Complete and verify | `d9f3a34a3b0e33b9e3a6ff3728a428a4f01e27fd3951e2bea517672af503d7bb` |
| Classic blend geometric-one, supersonic, Barth–Jespersen and greedy, fixed FE | Original low mean-budget refusal at step 0, label 0, cell 0 | `88f04b671fbaaeadb26ee4849391969b07c840f1253c423959e2a21ac30fe20e` |
| Classic blend matched endpoints control | Complete and verify with the preserved endpoints policy | `2cb43dd0cd64095e221783b3a11bc5adf5bb3af43fd3c83ceb47955851a6d09c` |

## Acceptance checks

Require an independent FREEZE on the exact proposal head before
implementation. Build and install the implementation candidate in
isolation. For each frozen input use one native capture with the
diagnostic flag and one with it absent, as a parity control. The
positive controls also use the existing native replay. Do not retry
a terminal or inconclusive acquisition and do not substitute another
scientific input. The first experiment uses the existing 600-second
per-case command cap, 4 GiB and one Lean thread. Retain all original
archive bytes and report the two actual stage results and their
resource costs with content digests.

Require parity of the original exit and stdout, and successful trace
parity with and without the flag on the same installed executable.
Compare archived successful controls on matching runtime assumptions
and verify that the numerical words, order and effective paths agree.
Independently check the two disclosed residuals. Use bound recorded
outputs and synthetic mutations for cell, time, order, weight, transfer
word, patch, profile and binary identity. Rehash mutated envelopes
where necessary. Test destination collision and non-writable destination on an already
captured or synthetic typed error in the shared publisher. Test that `--f9-verify` rejects the
mean sidecar as a trajectory, and that absent, partial and malformed
sidecars grant no coverage. Preserve stage behaviors for callers
outside the two named sites.

A reported classification applies to the actual case and operands.
The 777 reconstruction-blend refusals, A15 inconclusive outcomes,
all A16 cases and the A17 rejected companion data are outside this
experiment. There is no method, threshold, availability or selector
credit amendment. Cumulative F9 acceptance on the exact candidate
and green CI remain mandatory.

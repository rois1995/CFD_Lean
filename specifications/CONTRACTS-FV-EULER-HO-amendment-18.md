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
- **F9-P1-STATUS.** The typed optional payload observes only the terminal
  path. It records binary and case digests, step, FE label, typed site,
  cell, time word, step word, gamma, native and exact cell volumes and
  admissibility of inputs and output. It includes binary64 sample and
  state words and their decoded values, sample weights and the exact
  state transfer words in native incidence order with sign. Separately
  it records the nodal terms of the entropy flux used in the budget,
  with owner and neighbor or realized exterior words, effective
  coefficient, area, quadrature weight, orientation and node order.
  Each external face identifies patch, regime and the actual
  `weakOutside` branch (nodal entropy flux, `zeroDirect`, or
  `direct.boundary`). The direct branch retains the owner state,
  oriented area and applied state transfer from which its entropy
  contribution was evaluated.
- **F9-P1-IDENTITY.** For EPO, factor the existing exact equality
  test into its four predicates and show that their conjunction is
  the original test. Preserve the output-equals-mean predicate,
  sample count, sample multiplier and scattered flux multiplier.
  Expose the first failing predicate and the values of all predicates
  available from the original decision. CLASSIC reports `not-tested`,
  distinct from `false`. If the output is inadmissible
  (`infeasible-epo-mean`), return admissibility status alone with
  the failure binding. Such a record contains no residual or rung.
- **F9-P1-LADDER.** Use one interval evaluation ladder with a
  theorem that projects to the original `checkNonpositive`
  decision. Preserve all accepting witnesses, the same precision
  sequence (160, 320, 640, 1024) and all stopping rules. For a terminal
  result keep every visited rung: error, interval whose upper
  endpoint is positive and lower endpoint nonpositive, interval
  with positive lower endpoint, or interval with nonpositive upper
  endpoint. Preserve the type and original reason of a budget
  construction error before `budgetCell` projects it to `.shape`.
  A failed evaluation has no box. Do not invent a selected interval
  for an inconclusive trace. `BlendCellCheck`,
  `checkRadialTrial` and `blendEpoLedger` retain the old
  decision and serialized results.

Principles for all five result bindings are block composition, arithmetic
refinement and executable evidence traceability. The instrumented check
must preserve the projection to the old decision, including error
reason, and preserve the existing soundness theorem on the accepted
branch. Output metadata on a rejection grants no result about a
trajectory, an unvisited cell or the PDE.

For the conditional sign claim, the independent checker verifies
admissibility of all input means as required by the existing soundness
theorems, admissibility of the output under evaluation and well-defined
entropy terms. EPO checks input mean admissibility in the native cache
consumer. CLASSIC does not perform that same whole-array precheck:
the independent checker must supply it before making the sign claim.

Independently reconstruct the signed residual `H(U64) - C` on the
decoded words. Here `C` is the weighted entropy of the same sampled
states minus `dt / exact_volume` times the outward scattered
**entropy flux**. At the same recorded step word reconstruct
`UQ = Uin - (dt / native_volume) * outwardSum(decodedStateTransfers)`
exactly in rational arithmetic. The **state transfers**, not the entropy
flux terms, construct this reference. Independently reconstruct the
same arithmetic expression with the exact geometric volume and report
the volume-induced difference as a separate geometry contribution.
Keep `C` fixed in either replacement:
`weakBudgetAt_output_irrelevant` justifies that substitution.

Evaluate the identical rational equality predicates for `UQ` with
that state substituted as output when the EPO weight branch applies.
A satisfied identity gives exact zero under the existing theorem.
The classic branch continues to distinguish the disabled native
identity from any independently proved simplification. Enclose the
remaining entropy terms using an independent outward rational log
enclosure with at most 1024 bits in the first experiment. Reuse the
same shared factorization of `weakBudgetAt` for term separation in
the checker and diagnostic and preserve the output-irrelevance proof.
If a comparison includes zero without an exact identity, or if an
operand for a component is unavailable, report that component as
inconclusive. Keep update rounding, geometry, internal flux and
external terms separate.

## Executable crosswalk and pins

Use `fv1d` and `fv2d` through the existing
`--case FILE --output DIRECTORY --f9-refusal-evidence PATH` command.
For the spatial profile use the existing `--f9-spatial` modifier.
Use the atomic publication path in `EulerHO.Driver.writeRefusalEvidence`.
Retain A15's pair-only bytes. The mean sidecar uses JSON kind
`f9-mean-budget-refusal-evidence-v1`, schema version 1 and
`guarantee:false`. The A15 report omits the mean key entirely,
preserving `refusal_evidence_sha256` for exactly the same payload.
Reuse atomic publication for both kinds, with the original exit and
stdout for the rejected case.

Publication rules for the two pinned terminal observations:

| Site | Baseline B with the flag and a free PATH | Candidate with the flag and a free PATH |
| --- | --- | --- |
| EPO forward mean | No file. This failure does not reach the existing reporter with a stage time. | One mean-kind file at PATH with the actual FE time. No v1 file is emitted from this added timestamp. |
| Classic low mean | One A15 v1 file at PATH with `pair:null`, since `prepareNativeForward` carries the stage time. | The mean-kind file replaces that legacy empty-pair envelope at PATH. It does not accompany, replace or alter any existing A15 pair-bearing report. |

Both sites leave PATH absent with the flag absent or on success.
Unrelated failures retain the baseline publication rules, including
the original v1 bytes whenever the A15 pair payload is present.
The shared reporter chooses at most one variant for PATH from the
typed evidence. It does not emit v1 merely because a mean record
supplies a time. Mark the actual time with `atTime`, and preserve
the diagnostic in existing error-prefix and location conversions.
Attach the failure
payload from values already computed by the original comparator, with
no second interval pass or new precision branch. Add an exact accepted source-pin set
in `EPO_MEAN_SOURCE` for the reviewed candidate after independent
verification that the original EPO guard path is preserved. Keep
the existing exact alternatives valid.

Use only the following archived inputs in the first experiment. Check
their input bytes against the SHA-256 values before invocation. Keep
the original artifact identities in the evidence record. The
[archive pins](fixtures/f09/mean-budget-archive-pins.json) freeze
artifacts 17623880996, 17622004256, 17624343179 and 17626201795,
their group, receipt, canonical manifest-body and archive digests
and the trace and batch files of both successful controls. The
historical producer head is
`7f2d5382fb7daa1a6556d7455899ed67546caacb`, tree
`fc77e092561d6843704c26bf23c44c21511092bb`; the recorded `fv1d`
is `0069f08b63714fdc6b41be88276ee2d6a39b0745eed1c26344e609f0c9f6b42d`.
Preserve durable copies of all four checksum-verified artifacts.
The historical manifest self-hash is over the canonical compact object
with the `sha256` field removed, not over the stored file bytes.

The two historical captures preserved only their case inside the
role archives. The surrounding sealed checkpoint receipts preserve
the original exit code and stdout as the native command failure
embedded in the host error. The fixture pins the decoded tuple
from each receipt, whose SHA-256 it also records. Both refusals
have exit 2, schema version 1, kind `f9-stage-compact-v1`,
status `refused`, `guarantee:false`, `external:false`, step 0
and FE label 0. EPO records incidence 1 and
`entropy-budget-exceeded`; CLASSIC records incidence 0 and
`blend-low-order-entropy-budget-exceeded`. At these two sites
the historic incidence field denotes a cell. It must remain that
way on the original stdout even when the new payload uses a typed
cell field.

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
positive controls also use the existing native replay. In addition,
use one diagnostic-flag invocation on the exact already built B
installation for each of the two frozen refused inputs, solely to
check the baseline publication rules in the table. The two B
invocations have their own binary and input digests. Preserve the
legacy empty-pair file on the CLASSIC baseline and the observed
absence of that file on the EPO baseline. Do not retry a terminal
or inconclusive acquisition and do not substitute another
scientific input. The first experiment uses the existing 600-second
per-case command cap, 4 GiB and one Lean thread. Retain all original
archive bytes and report the two actual stage results and their
resource costs with content digests.

Require parity of the original exit and stdout, and successful trace
parity with and without the flag on the same installed executable.
Compare each new refused observation to the parsed historical receipt
tuple and require exact flag-on versus flag-off stdout parity within the
new executable. The two successful historical controls establish the provenance and
selection of those inputs. The pass/fail check for successful trace
parity is the flag-on versus flag-off comparison on the same candidate
binary, including the complete trace and its binary-bound digest. Independently check the two
disclosed residuals. Use bound recorded
outputs and synthetic mutations for cell, time, order, weight, transfer
word, patch, profile and binary identity. Rehash mutated envelopes
where necessary. Test destination collision and non-writable destination on an already
captured or synthetic typed error in the shared publisher. Test that `--f9-verify` rejects the
mean sidecar as a trajectory, and that absent, partial and malformed
sidecars grant no coverage. Test explicit exclusion of the new kind
in `f9_native_inventory.py`, and reject substitution through
`check_f9_installed.py`, `check_f9_spatial.py`,
`check_f9_reconstruction_blend.py` and native `--f9-verify`.
Use a common synthetic typed-refusal control for each applicable
dimension/profile combination (1D ordinary and compact; 2D ordinary,
compact and spatial). Check that physical and periodic dispatch reach
the same two sites, and exercise the nodal, prescribed and direct-zero
boundary classifications in the typed projection without new
scientific inputs. Preserve stage behaviors for callers outside the
two named sites. The four installed scientific inputs are all 1D
physical compact captures. The synthetic checks establish schema and
dispatch only. They do not establish numerical operand correctness
for a real 2D, spatial or ordinary-profile run.

A reported classification applies to the actual case and operands.
The 777 reconstruction-blend refusals, A15 inconclusive outcomes,
all A16 cases and the A17 rejected companion data are outside this
experiment. There is no method, threshold, availability or selector
credit amendment. Cumulative F9 acceptance on the exact candidate
and green CI remain mandatory.

# Euler stage traces

Select `evidence.kind = "f9-stage-v1"` to save a trace of the Euler Rusanov
stages. For physical boundaries use `boundary_condition.kind =
"euler-physical-v2"`. Use the same input bytes and executable for capture
and replay. The case and binary digests in the trace identify both.

From a writable directory outside the source checkout, use the binaries
and fixtures from an isolated F9 installation.

```sh
prefix=/absolute/path/to/installation
case1="$prefix/share/cfdlean/f9/f9-physical-graded-line.json"
case2="$prefix/share/cfdlean/f9/f9-physical-graded-sheared.json"
"$prefix/bin/fv1d" --case "$case1" --output run-line
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-line
"$prefix/bin/fv2d" --case "$case2" --output run-plane
"$prefix/bin/fv2d" --case "$case2" --f9-verify run-plane
```

The distributed stage fixtures live in `cases/f9/` in the source tree.
Their integration check discovers every JSON fixture in that directory
and exercises it through its compiled driver.

The first case uses WENO-JS5 on a graded line, with a pressure wall and
far-field samples. The second uses WENO-JS5 on graded sheared
quadrilaterals with physical patches. The isolated test bundle also
includes `f9-periodic-line.json` for `fv1d` and
`f9-periodic-affine.json` for `fv2d`. Both periodic cases evaluate the
sampled reference at the final executed clock.
The F9 periodic line path supports geometric Barth–Jespersen with uniform,
explicit equal-width and graded meshes. The installed test bundle includes
`f9-barth-jespersen-periodic-line-graded-raw.json`. Use it in the `fv1d`
capture and replay commands above to inspect the reconstructed samples.
The `f9-indexed-copy-owner.json` fixture uses the owner trace as the
exterior state for the selected Rusanov flux, including the requested
wave policy. It can be captured and replayed with the `fv2d` commands above.

Capture writes `f9-trace.json` under the requested output directory.
Its versioned run record contains the selected reconstruction and
schedule, stage clocks and binary64 words, the column and row sample
groups, the signed face transfers, and the selected boundary branch at
each quadrature point. The mean entropy ledger encloses the observed
residual, boundary transport and temporal remainder on the decoded
words. Component reports include the separate balance defect. The
`sampled_reference` record is a numerical observation.

A completed replay returns an observation receipt such as

```json
{"guarantee":false,"kind":"f9-stage-v1","level":"binary64-replay","schema_version":1,"status":"verified"}
```

Exit 2 marks a refused input or mismatched replay. Exit 3 marks an
interval-inconclusive check. Exit 4 marks an exhausted configured
resource limit. The refusal object records the reason and, when
applicable, the step, Forward Euler label and incidence. Reconstruction-budget
cell refusals report the failing cell separately and leave the face
incidence empty.

The historical physical profile uses `euler-physical-v1` and
`--f8-verify`. See the [physical boundary guide](f8-euler-boundaries.md)
for its guarantees and measurement-window controls. Its empirical and
certified evidence strings retain their historical dispatch.

## Reconstruction-budget face blending

Set `scheme.correction = "blend-reconstruction"` to try the reconstructed
transfers under the entropy allowance of the raw reconstruction.
The paired entropy transfer uses the same oriented face and factor as
the conserved transfer. The cell comparator uses the full tentative
update and the signed transfer at every incident face. Its allowance
subtracts the exact decoded mean-moment correction from the entropy
gap. The piecewise-constant low endpoint must pass both the weak
face check and a zero-allowance comparison using its decoded update and
actual signed transfers before the algorithm tests any candidate factor.
For an unchanged decoded mean, the checks can certify cancellation
even when each outgoing or incoming entropy transfer is nonzero.
They require the registered constant samples, matching decoded pair
arguments and a zero sum of the signed rational multipliers. The
receipt uses the existing `same-entropy-record` identity.

Use the same native command and replay contract as other F9 selectors.
The examples from the installed F9 test package can be run outside the
source tree.

```sh
case="$prefix/share/cfdlean/f9/f9-reconstruction-blend-1d-muscl-f9-stage-v1.json"
"$prefix/bin/fv1d" --case "$case" --output run-blend
"$prefix/bin/fv1d" --case "$case" --f9-verify run-blend
```

A successful replay returns `status: "verified"` and
`level: "binary64-replay"`. The version 1 `reconstruction_blend` entry
in each forward stage records the requested and applied mode, both
endpoints, the actual factors, the checked cell bounds, the trial
comparisons and the contributions for each patch.
An all-zero selection records `status: "fallback"` and
`applied: "first-order"`, including the reason. The stage still retains
the original high-order samples for checking its reconstruction allowance.
The applied samples in a complete fallback are the piecewise-constant
endpoint samples.
The step totals include the signed patch entropy transfer and the
signed difference between each decoded SSP combination's output entropy
and the weighted entropies of its decoded inputs. These bounds apply to
the recorded states and transfers. A positive entropy upper bound permits
an increase. The `blend` selector continues to apply the original
comparison with the first-order entropy ledger. See the
[reconstruction-budget contract](../../specifications/CONTRACTS-FV-EULER-HO-blend-reconstruction.md).


The reconstruction-budget low-seed report includes two residuals.
The direct comparison reports `zero_credit_residual`. The weak mean
comparison reports `weak_mean_residual` with its independent outward
bound or checked exact identity. Both replay with the actual FE
inputs and low transfers. The label `same-entropy-record` in the
weak field requires equality of the paired arguments with the anchor,
the unchanged decoded output, normalized constant samples and an
exact signed cancellation. See the [weak-witness amendment](../../specifications/CONTRACTS-FV-EULER-HO-amendment-5.md).

## Compact stage traces

Select `evidence.kind = "f9-stage-compact-v1"` for a smaller trace
with the same Euler stage calculation. Both drivers capture and
replay it using the ordinary commands. The compact trace retains
the actual step and stage clocks, states, cell rates, oriented
transfers and signed ledgers. Every visit also binds the canonical
bytes of its full ordinary record. Replay recalculates those
records with the same executable.

```sh
case1="$prefix/share/cfdlean/f9/f9-compact-shape-1d-ssprk3-epo-compact.json"
"$prefix/bin/fv1d" --case "$case1" --output run-compact
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-compact
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-compact --f9-expand-step 0 --output view-step
```

The verifier reports `kind: "f9-stage-compact-v1"`,
`level: "binary64-replay"` and `status: "verified"`. Expansion
replays the entire compact trace and writes
`view-step/f9-expanded-step.json` only after successful verification.
It binds the complete ordinary step to the verified trace, case
and executable. Step indices start at zero and use ASCII decimal
digits without leading zeros. Trying an index equal to the step
count gives exit 2 with `f9-expand-step-out-of-range`.

To export all ordinary step records with one verified native replay,
use the batch form from either installed driver.

```sh
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-compact --f9-expand-all-steps --output view-batch
```

The command publishes `view-batch/f9-expanded-batch.json` after the
compact trace matches the regenerated run. Its ordered records bind
the full steps to the parent trace, mesh, case and executable.
The command reports the batch path and canonical payload digest.
Use both the successful replay result and the digest when consuming
the batch. A verified zero-step trace produces an empty batch.
The complete batch has a 384 MiB limit including the final newline,
with a 64 MiB limit including the final LF on each step. File publication failures return `f9-batch-write-error`. [Frozen batch scope](../../specifications/CONTRACTS-FV-EULER-HO-amendment-7.md).

The compact trace and single-step export each allow 64 MiB of JSON
plus one terminating newline. Use the ordinary profile for full-run limiter and
degradation diagnostics. Compact traces support comparing final
densities at a common physical time and inspecting a verified
individual step. [Frozen format and limits](../../specifications/CONTRACTS-FV-EULER-HO-compact-stage.md).

## EPO radial correction

Select `scheme.correction = "epo"` with MUSCL or WENO-JS5. The same
radial factor applies to all of a cell's quadrature samples. The trace
records the original and applied samples, the accepted factor, the
attempted dyadic factors, and the sample entropy before and after the
correction. Each Forward Euler visit records its subcell CFL margins and
a signed interval for the difference between the updated mean entropy
and the weak budget. The weak budget uses the nodal two-state entropy
flux and the signed direct contribution at pressure and outflow laws.
The direct contribution uses zero allowance. A direct-law result rests
on the comparison for the updated mean.

The Forward Euler receipt identifies an exact zero as
`same-entropy-record` with no interval precision. The equality checks
the decoded output, the weighted samples and the signed incident
entropy flux. Other accepted residuals carry the interval precision.
The replay regenerates the receipt, and the independent installed
check rejects an exact identity whose decoded states or fluxes fail
its premises.

At later visits, the radial comparison can reuse the previous entropy
record when all decoded samples equal the current mean, their exact
weights sum to one, and that mean matches the inherited identity.
An SSP blend can retain the identity when both parent records and
the decoded blend output refer to the same state. The identity can
then cross a step boundary, including in compact replay. The accepted
interval path remains in use when these equalities fail.

From the same isolated installation, run the pressure equality control
or the nonconstant sheared case.

```sh
case1="$prefix/share/cfdlean/f9/f9-epo-outlet-equality.json"
case2="$prefix/share/cfdlean/f9/f9-epo-physical-sheared.json"
"$prefix/bin/fv1d" --case "$case1" --output run-epo-outlet
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-epo-outlet
"$prefix/bin/fv2d" --case "$case2" --output run-epo-shear
"$prefix/bin/fv2d" --case "$case2" --f9-verify run-epo-shear
```

Changing the east pressure in the equality case to 1.125 triggers
`entropy-budget-exceeded` at cell 7. Increasing its time step to
0.015625 with `cfl_max = 0.4` triggers `epo-subcell-cfl-exceeded` at
cell 0 even though the ordinary stage CFL admits the step.

## Conservative face blending

Select `scheme.correction = "blend"` with MUSCL or WENO-JS5. The driver
checks the complete first-order candidate against its weak entropy
budget. It compares the complete high-order candidate against the
first-order candidate using each candidate's own signed mean transfer.
If that comparison fails, the factor pass visits faces in scatter order
and rechecks the full affected cell updates. The final update is checked
again for all cells. Each internal face has one stored applied transfer.

The `face_blend_checks` stage record contains the original candidates,
the factors and attempts, the signed local comparison and the
global-fallback comparison on the same entropy functional. The
global-fallback row serves as a per-stage comparison. The solver uses
the per-face transfers.

```sh
case1="$prefix/share/cfdlean/f9/f9-blend-periodic-line.json"
"$prefix/bin/fv1d" --case "$case1" --output run-face-blend
"$prefix/bin/fv1d" --case "$case1" --f9-verify run-face-blend
```

At the strict first-order entropy budget, the short moving contact
can retain the entire first-order update. The factor and effective
transfer counts in the trace give the measured result for each case.

The installed `f9-blend-overdraw-1d.json` and
`f9-blend-overdraw-2d.json` cases exercise two corrections incident
on cell 2. Run the same capture and replay with `fv1d` or `fv2d`
and a fresh output directory. In `face_blend_checks.probes`, the
first trial for the interior face from cell 2 to cell 3 has factor
1 and refusal `blend-entropy-budget-exceeded`. The stage completes
with the accepted smaller factor. The installed control separately
checks the exact signed bounds for the isolated and joint changes
and requires exit 2 with `f9-stage-ledger-mismatch` after substituting
the refused factor in the rehashed trace.

## Inspect a terminal refusal

For a case whose stage is refused, request a separate diagnostic
file using a fresh path.

```sh
"$prefix/bin/fv2d" --case "$case2" --output run-face-check \
  --f9-refusal-evidence face-refusal.json
```

The same option applies to `fv1d` and to `fv2d --f9-spatial` capture.
Put `--f9-refusal-evidence FILE` last. The driver's original refusal
and exit code remain available. The file identifies the terminal
check, stage clock, case and executable, and the actual operands
and bounds when available. A successful capture uses the ordinary
output and writes no diagnostic file. The diagnostic has
`guarantee:false`. Use `--f9-verify` with the original
trajectory directory to verify a completed run.
Use a destination on a filesystem that supports hard links. An occupied
destination or a write error leaves the existing files intact.
Face and subcell diagnostics use `f9-refusal-evidence-v1`. A
terminal forward EPO mean check or the classical blend's terminal
low-order mean check uses `f9-mean-budget-refusal-evidence-v1`.
That file contains the cell, stage time, native and exact volumes,
decoded input and output operands, and separate state transfer and
entropy flux data. For a budget decision it also records the
precision rungs visited, the identity test and each available
residual enclosure. For an inadmissible output it records the
admissibility status. `--f9-verify` requires a trajectory report
and rejects refusal receipts as trajectory input.

The archived EPO mean-refusal diagnoses bind the complete historical
guard path. The current diagnostic generation records the existing
decision and its inputs. See [the mean-budget amendment](../../specifications/CONTRACTS-FV-EULER-HO-amendment-18.md)
for the scope of the independent check.

An installed package includes the frozen cases. This example requests
the uniform-grid EPO refusal.

```sh
"$prefix/bin/fv1d" --case "$prefix/share/cfdlean/f9/f9-mean-budget-epo-uniform.json" \
  --output run-mean-check --f9-refusal-evidence mean-refusal.json
```

The example returns exit 2 with `entropy-budget-exceeded` at FE
label 0, cell 1. The classical blend case
`f9-mean-budget-blend-greedy.json` reports its low-order refusal at
cell 0.

For `blend-reconstruction`, terminal diagnostics use
`f9-reconstruction-budget-refusal-evidence-v1`. Its
`reconstruction_budget.budget_site` identifies the low weak mean,
constant baseline, high-order-unavailable check, factor-search
baseline or final selected-factor check. The checked cell records
its allowance, residual before allowance, net residual, incident
factors and the operands used for the entropy charge. A precision
limit identifies whether an interval touching zero was computed
or evaluation failed at the final rung.

```sh
"$prefix/bin/fv1d" \
  --case "$prefix/share/cfdlean/f9/f9-reconstruction-budget-map-identity-compact-companion.json" \
  --output run-reconstruction-check --f9-refusal-evidence reconstruction-refusal.json
```

This case exercises the bounded first-step refusal under the greedy
speed policy. The report binds the case and executable digests and
carries `guarantee:false`. The stage's terminal stdout and exit
status are preserved. See the [reconstruction budget
amendment](../../specifications/CONTRACTS-FV-EULER-HO-amendment-19.md)
for the scope of the independent check.

## Reconstruction mean and quadrature

For EPO and conservative face blending, the driver checks the weighted
moment of the native samples before using them in a correction. EPO
also checks the selected samples after binary64 radial scaling.
Reconstruction-budget blending uses the same moment predicate and
keeps its existing signed moment correction. Every component is
checked in exact rational arithmetic against the frozen scale
`2^-40 max(1, |mean|, Σ weight * |sample|)`. The residual stays in the
stage report. The finite-word bound does not establish exact equality
of the decoded samples or supply extra entropy allowance. The ideal
mean identity remains a hypothesis of the real-arithmetic theorems.
Layout or moment mismatches refuse the candidate rather than changing
its reconstruction or stage arithmetic.

The driver registers only its built-in reconstructions. The shared
stage can consume another compatible lift after provider selection.
A new public provider needs a registered dispatch and provenance,
its stencil and geometry checks, and a proof of the moment and trace
associations for its quadrature. The native layout admits two normal
endpoints or a Lobatto triplet, with the established midpoint and
three-point transverse Gauss rules. More interior nodes or a new
quadrature need explicit weights, trace indices and EPO incidences,
plus a compatible versioned sample record and replay.

## Checked first-order indexed polygons

Use `fv2d` with `mesh.kind = "indexed-2d"`, first-order Rusanov
and either `copy-owner` or `euler-physical-v2`. Supply simple
counter-clockwise cycles, positive cell volumes and oriented
face records. A supplied physical boundary sample must coincide
with its edge midpoint. The geometry check verifies exact decoded
volumes, matching incidences and closure before the first stage.
The polygon stage header admits at most 256 cells, 256 vertices
per cell and 4096 vertices in total.

```sh
case="$prefix/share/cfdlean/f9/f9-first-order-indexed-mixed-greedy-ssprk3-fixed-dt-subsonic-compact.json"
"$prefix/bin/fv2d" --case "$case" --output run-indexed-mixed
"$prefix/bin/fv2d" --case "$case" --f9-verify run-indexed-mixed
```

The example captures and verifies a mixed triangle and quadrilateral
with active inlet and outlet branches. In an ordinary trace or a
verified compact expansion, a polygon face owner contains its
cell and its zero-based local edge index. Geometry ambiguity,
an unmatched midpoint or a wrong oriented area refuses before
writing stage evidence. The new polygon path supplies first-order
samples. Nonstructured high-order cases require a separate
reconstruction provider.

## One-stage spatial studies

Use a 2D affine quadrilateral chart, prescribed Forward Euler with one
positive step, and `evidence.kind = "f9-spatial-v1"`. Use the separate
explicit command for this profile.

```sh
study="$prefix/share/cfdlean/f9/f9-spatial-smooth-square.json"
"$prefix/bin/fv2d" --case "$study" --f9-spatial --output run-spatial
"$prefix/bin/fv2d" --case "$study" --f9-verify run-spatial
```

Successful verification reports `kind: "f9-spatial-v1"`,
`level: "binary64-replay"` and `status: "verified"`. The packaged
case uses a smooth moving contact with MUSCL and EPO. The trace
contains the actual input, face transfers, corrected samples and
updated state for the single visit.

The chart is limited to 128 cells per axis and 16,384 cells total.
Input is limited to 64 MiB. The trace limit is 384 MiB including the
terminating newline. The ordinary stage profile retains its own limits
and selects its existing capture command. To reproduce a spatial
refinement study, compare the signed density transfers from independent
visits against the analytic cell-average derivative.

For bounded MUSCL, `run.muscl_closure` records the actual one-sided
auxiliary average plan in each reconstructed direction. It includes
source indices, exact moment weights, the interval in inward end
coordinates, and the degree selected from the available cells.
Three or more consecutive intervals admit the quadratic moment
rule. A two-cell direction uses its checked linear rule.
The boundary law still evaluates its own data at the stage point
and clock. The plan is covered by the case, binary and replay
comparison.

### Reproducing the localized discontinuity diagnostic

The `f9-causal-*` cases use the same projected Euler discontinuity for
MUSCL and WENO-JS5 in 1D and 2D. Each route includes the original and
translated pulse, removal of the pulse, and a uniform twin. To capture
and replay the WENO line case from an isolated installation, run

```sh
case="$CFDLEAN_PREFIX/share/cfdlean/f9/f9-causal-1d-weno-js5-pulse-1-of-1-initial.json"
"$CFDLEAN_PREFIX/bin/fv1d" --case "$case" --output causal-initial
"$CFDLEAN_PREFIX/bin/fv1d" --case "$case" --f9-verify causal-initial
```

The producer returns a complete stage trace and the second command
returns `status: verified` with `level: binary64-replay`. The stage
contains the tested and accepted face factors, the separate low and
high transfers, the applied transfer and the signed cell budget.
The paired independent diagnostic additionally binds the rejected
factor vector, proves a positive residual beyond the arithmetic
guard, checks the accepted budget in both incident cells and
repeats these checks after removal and translation. Its conclusion
applies to the qualifying route and the specified data. The older
48 prescribed-jump-face outcomes retain their original labels.

# F9 campaign evidence

The proposal is #421 at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The published drafts are #422 for reconstruction, #423 for EPO, #424
for conservative blending, and #425 for the campaign. These results
describe executed controls on the draft chain. Cumulative acceptance
depends on the exact integration candidate.

## Smooth line

The manufactured density is the analytic cell average of
`1 + sin(2*pi*(x-t/4))/8` with velocity `1/4`, pressure `1`
and time-dependent exact far-field states. The four FE refinements
use 16, 32, 64 and 128 cells. The residual metric compares oriented
density transfers with the exact cell-average time derivative.
The interior metric excludes the first two layers next to each
boundary. The slope uses the finest three resolved levels.

| Correction | Reconstruction | Interior slope | Boundary slope | Changed interior transfers at 128 cells |
| --- | --- | ---: | ---: | ---: |
| EPO | MUSCL van Leer | 2.020543 | 1.964383 | 125 / 127 |
| EPO | WENO-JS5 | 5.038638 | 3.994766 | 127 / 127 |
| Strict blend | MUSCL van Leer | 1.04732 | 0.05066 | 0 / 127 |
| Strict blend | WENO-JS5 | 1.04732 | 0.05066 | 2 / 127 |

The blend fails the frozen interior and boundary order criteria and
the requirement to change more than 90 percent of interior transfers.
The independently frozen bounded MUSCL closure was retested on all
four line grids. EPO kept an interior slope of 2.020543 and had a
boundary slope of 2.011343. The strict MUSCL blend still had slopes
1.047324 and 0.050661 and changed 0/127 interior transfers.
The independent tangent calculation and the replayable counterexample
are recorded in [the strict budget obstruction](FV-Euler-HO-Blend-Obstruction.md).

The separate SSPRK3 controls reached physical time `1/8` on 16
cells with 32, 64 and 128 prescribed dyadic steps for each correction
and reconstruction. The comparison uses the weighted density
difference between decoded final states. To compare it with a
spatial residual in the same units, multiply the volume-weighted
initial residual by the elapsed physical time. This is a scale for
the measurement.

| Correction | Reconstruction | Difference upon first halving | Difference upon second halving |
| --- | --- | ---: | ---: |
| EPO | MUSCL van Leer | 2.655e-6 | 2.150e-6 |
| EPO | WENO-JS5 | 3.272e-6 | 1.208e-6 |
| Strict blend | MUSCL van Leer | 6.473e-8 | 1.485e-8 |
| Strict blend | WENO-JS5 | 2.734e-7 | 4.450e-9 |

The trajectory comparison is reproducible with
`scripts/f9_temporal_contact.py`. The two halvings are below one
tenth of the reported spatial scale on every line control.
The spatial thresholds remain separate.

## Spatial 2D resource calibration

The positive profile controls used the isolated `fv2d` with digest
`84ba05eff89e32c0b7cc7d503aa9370896243bc7d44663f9c5841f51750b4b45`.
Each capture and replay ran in its own 8 GiB no-swap scope and hard
3600-second timeout. At 16×16, the one-step capture and replay payloads
agree between ordinary and study profiles for first order, EPO MUSCL
and EPO WENO, after removing their case digests.

| Grid | Reconstruction | Capture seconds | Replay seconds | Replay cgroup peak bytes | Trace bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| 32² | First order | 5.77 | 5.99 | 96141312 | 4046125 |
| 32² | MUSCL | 15.25 | 15.54 | 139022336 | 6657887 |
| 32² | WENO-JS5 | 53.38 | 53.76 | 268931072 | 16588285 |
| 64² | First order | 22.50 | 23.47 | 250576896 | 16100564 |
| 64² | MUSCL | 61.82 | 63.58 | 387805184 | 26523636 |
| 64² | WENO-JS5 | 219.25 | 217.93 | 907931648 | 66005400 |

The 32² and 64² calibration use `dt = 1/2048`. The WENO forecast at
128² is 900.54 seconds for capture and 883.44 seconds for replay,
with replay cgroup peak 3,631,726,592 bytes. Each predicted metric
passes the independently frozen 90 percent allocation rule.
The 128² study uses `dt = 1/8192`.
The 128² first-order and EPO MUSCL visits each captured and replayed.
EPO MUSCL met the interior slope threshold at 1.904731 and changed
every interior transfer on the finest grid. Its boundary slope of
1.159162 failed the frozen threshold 1.5. Every radial factor was
one and all applied sample groups matched the raw groups on each
grid. Replacing the physical boundary flux by the analytic integrated
mass transfer in a diagnostic still left an approximately first-order
second-layer error. The auxiliary-closure experiment keeps the actual
boundary sampling fixed and isolates the difference between degree-one
and degree-two continuation. After independent freeze, the shared quadratic auxiliary
continuation was installed and the same 2D MUSCL inputs were rerun
with EPO. Its measured slopes were 1.904731 interior and 1.748229
in the first two layers, with every interior transfer active at
128². Capture and replay verified the active 128² visit. The
outermost-layer asymptotic limitation remains documented in the
closure contract. The 128² WENO capture took 923.84 seconds for 264,119,867
bytes. Replay took 989.14 seconds with a cgroup peak of 3,253,788,672
bytes and returned verified. The observed four-grid WENO slopes
were 5.059970 interior and 4.457219 boundary, with every interior
transfer active on the finest grid.

The first SSPRK3 2D EPO MUSCL and strict MUSCL blend controls with
32 steps reached time 1/8 and replayed. Their 64-step refinements
exhausted the ordinary report limit at steps 50 and 41 respectively.
EPO WENO-JS5 and strict WENO blend exhausted the limit at steps 20
and 28 of their requested 32 steps. Later halvings following those
resource failures were not attempted in that ordinary report.
On the original 8×8 cases, the compact evidence verified both 32
and 64 steps to physical time 1/8 for every correction and reconstruction.
The differences below satisfy the previously frozen threshold.

| Correction and reconstruction | Final density pair difference | One tenth of the spatial scale | 64-step capture / replay (s) | Report bytes |
| --- | ---: | ---: | ---: | ---: |
| EPO MUSCL | 4.656901e-6 | 1.282284e-3 | 256.65 / 259.59 | 11,946,081 |
| EPO WENO-JS5 | 6.767777e-6 | 3.236961e-4 | 973.44 / 1007.54 | 11,946,811 |
| Strict blend MUSCL | 7.724544e-8 | 5.907163e-3 | 1036.08 / 1094.69 | 9,869,096 |
| Strict blend WENO-JS5 | 4.628749e-6 | 5.885249e-3 | 1221.93 / 1246.06 | 9,867,635 |

Captured and replayed on fv2d SHA-256
`608f19fc34093d4010c32dbb02b056ebf48957d90495dcece64183a69ac2c46a`
with the original frozen cases and scale visits. The separate
strict-blend spatial order requirement remains open. On the separate
5×5 graded diagnostic these ordinary-profile pairs reached
`t = 1/8` with 32 and 64 steps and verified.

| Correction and reconstruction | Final density pair difference | One tenth of the spatial scale |
| --- | ---: | ---: |
| EPO MUSCL | 1.418e-5 | 0.0034899 |
| Strict blend MUSCL | 7.703e-8 | 0.0071367 |
| Strict blend WENO-JS5 | 1.128e-5 | 0.0068692 |

EPO WENO-JS5 verified the 32-step run on this chart and reached
the report limit at step 51 of the 64-step run. These experiments
are supplementary to the frozen 8×8 comparison.

The installed compact recorder passed 39 ordinary/compact overlap
cases on the two drivers, including both EPO and non-EPO combinations
under SSPRK2 and SSPRK3. Short ordinary reports totaled 13,165,876
bytes and the corresponding compact reports totaled 2,237,313 bytes.
Verified expansion reproduced the selected ordinary step. The two
first-order polygon controls retained their exact decoder refusals.
The [frozen compact scope](../../specifications/CONTRACTS-FV-EULER-HO-compact-stage.md)
pins the original 8×8 inputs and the four spatial scales, and assigns
the compact reports to the common-time comparison.

The original strict 2D blend profiles captured and replayed at
16², 32² and 64². Both changed zero interior transfers at the
comparison tolerance on every completed grid. At 64² the interior
mean absolute residual error was 0.072332 for both, and the boundary
errors were 0.151356 for MUSCL and 0.152020 for WENO-JS5.
The frozen 3240-second allocation threshold excluded both 128²
runs. Projected capture and replay were 3324.50 and 3533.37 seconds
for MUSCL and 3396.33 and 3316.92 seconds for WENO-JS5.
The four-grid order criterion remains open for both schemes.

## Checked first-order indexed geometry

The checked polygon path captures triangular, nonaffine and mixed
meshes with copy-owner and the compatible physical-v2 laws.
An installed pilot exercised all 1,296 first-order selectors with
both ordinary and compact traces. Each overlap compared the full
regenerated visit digest. The final proof-native binary preserved the
96 archived rectangular and sheared ordinary trace bodies exactly
after substituting its executable digest and recomputing the envelope.
On the same binary, all 16 historical schedule comparisons matched
initial and step state words, dt, accumulated time and the CFL where
the historical report exports it. For the tagged triangle the
original historical benchmark is preserved at dt = 1/8. The F9 route
refuses that dt with `stage-cfl-mismatch`. The matched accepted
prescribed comparison used dt = 1/4096.

A valid cyclic quadrilateral passed with identical state words,
face transfers, face rates and schedule to its canonical counterpart.
The geometry controls distinguish patched centres, oriented
incidences, missing coverage, ambiguous edges, crossings and nested
cells. The 256-vertex and 4,096-vertex resource cases completed
capture and replay under the case deadline and memory cap. The
over-limit test rejects a different polygon budget outcome from
the predecode case byte limit.

## Physical branches and refusal controls

The installed tests cover both dimensions with MUSCL and WENO-JS5, the checked
endpoints policy and FE. Pressure and reflected walls, symmetry and
both pairs of open regimes are exercised with each of `check`,
`epo` and `blend`. Forty-two cases captured and replayed. Six
WENO/EPO cases with the pressure wall, reflected wall or supersonic
open data refused the mean entropy budget at their recorded first
stage. Their refusals are retained separately. The oracle derives the branch from the actual
owner trace, checks every used exterior sample, and recalculates
the physical flux. The subsonic outlet control requires pressure
`9/8` in the momentum term while energy retains the owner pressure.
Replacing that energy transfer invalidates replay.

Short selector receipts provide the exercised geometry, method,
correction, realized boundary branch and time controls. The CI
inventory expands expected obligations from the source separately.
The cumulative branch requires complete receipt coverage. The
15 original staged cases exercised 32 of 61,872 conditional adapter
obligations. Including the 24 physical branch controls brings the
observed positive tuple count to 107. The bounded MUSCL auxiliary oracle
and the 48 additional clock cases together bring the observed count to
179. The clock oracle covers both dimensions and methods
with FE, SSPRK2 and SSPRK3 over prescribed steps, CFL-fixed step
count or final time, and adaptive final time. It checks each evaluated
far-field sample against the input at its actual stage clock.
A mutated, rehashed stage clock is refused. The three explicit F7
speed policies are distinct on non-contact reconstructed pairs in each
dimension. The independent face oracle recalculates the integrated
transfer, the cell CFL contribution and the signed bound using the
speed actually used. It checks refusal at gamma 7/4 on the
wave-bound and greedy routes. The consolidated suite and the
periodic first-order matrix exercise 491 of 61,872 positive keys
with a common installation. All 240 periodic first-order keys pass
their transfer, clock and altered-trace controls. Cases use eight
line cells with implicit uniform, explicit equal or graded widths,
and 8×8 periodic Cartesian or sheared grids in the plane.
Each geometry exercises all four speed routes, all three tableaux
and all four time schedules. The line pilot took 240 seconds in
total for capture, positive replay and the refused clock mutation.
The planar pilot used two workers, with 932 seconds of summed
per-case wall time and a maximum of 28.2 seconds per case.
A renewed installed refusal suite exercised all 43 explicit refusal
keys. The historical shock-window refusal applies to the line and the
invalid affine chart refusal applies to the plane. In both dimensions,
the strict MUSCL fixture on the oriented faces 1→2 and 2→3 admits
each correction individually. The independent rational interval for
their joint signed residual at cell 2 has a positive lower bound of
approximately 1.90310e-6. The native factor-1 probe on 2→3 refuses
with `blend-entropy-budget-exceeded`. The accepted trace replays.
Substituting the refused factor in the rehashed trace gives refused
exit 2 with `f9-stage-ledger-mismatch`. The suite retains the exact
bounds in the receipt. [Frozen fixture](../../specifications/CONTRACTS-FV-EULER-HO-overdraw.md).
The 251 remaining executed positive keys still lack one or more
required controls. The cumulative gate refuses the incomplete matrix.

On the current compact-capable binaries, a separate indexed
copy-owner baseline verified 96 further first-order combinations
over rectangular and sheared geometry, with all four speeds,
three tableaux and four schedules. Each has native capture and
verification receipts, independent signed transfer and clock
checks, and a refused rehashed clock mutation. The ordinary run
bodies agree with the earlier pilot after separately checking the
two case and executable identities. The combined installed
matrix still needs reconciliation on an exact candidate.

The historical indexed first-order triangle is bitwise identical to
the archived mesh, diagnostics and solution snapshots. The single
nonaffine trapezoid retains its constant Euler state through the
historical copy-owner route. The explicit F9 stage requests on
these shapes refuse at the applicable checked geometry guard.
The checked F9 stage adapter still requires a quadrilateral chart
capability in these cases. No native F9 receipt is counted for
the first-order refusal.

The tagged moving-shock inputs and the near-vacuum pressure jump
are retained as attempted runs. They can refuse a mean entropy
budget or a subcell CFL guard at the initial stage. On the unchanged
F8 vortex inputs at 8×8 the F9 EPO MUSCL trajectory reached the
ordinary trace limit at step 50 with exact exterior data and step
51 with ambient data. These are resource exhaustion outcomes.

## Reconstruction-budget amendment checkpoint

The former strict blend and its Lean tangent obstruction remain
available under the original selector. Fixed budgets and accuracy
thresholds were carried into the independent amendment freeze.

| Unmapped planar method | Finest-three interior slope | Finest-three boundary slope | Finest activity against both first-order comparisons |
| --- | ---: | ---: | ---: |
| MUSCL | 1.904731 | 1.748229 | 100% |
| WENO-JS5 | 5.059970 | 4.457219 | 100% |

These measurements use the installed pilot `fv2d` with SHA-256
`46e236dc1360de49c1e023d728ca910dab930724b6624602c85f200c4ff9f925`.
The WENO 128² capture took 825.53 seconds, and a separately verified
replay took 874.13 seconds. The first replay session received SIGTERM;
the verified retry used the captured bytes and original executable.
The compact 32/64-step final density comparisons at time 1/8 passed
for MUSCL and WENO-JS5. The recovered ordered-regime suite verified
128 positive controls and retained the six original east-cell mean
refusals alongside the complementary data.

The independent preflight identified exchanged raw and applied samples
in a complete fallback. The fix binds both slots explicitly. The
isolated suite also exercises distinct sonic-only and stagnant-only
high failures and verifies the certified low endpoint. The joint tuple
gate requires an actual changed high-order transfer for positive
reconstruction-budget coverage. At the exact boundary of a checked
condition, the report distinguishes a definite signed violation from
an interval that cannot decide. All stated scientific thresholds and
the requirement to repeat the checks on the cumulative candidate
remain in force.

## Regenerate a refinement input

From a writable directory outside the checkout, set `source` to the
source tree and `prefix` to an isolated build installation. The compiler
and the generator are development tools. Capture and replay use the
installed executable.

```sh
python3 "$source/scripts/f9_smooth_contact.py" 2 32 weno-js5 --correction epo \
  --dt 0.00048828125 --spatial --output contact.json
"$prefix/bin/fv2d" --case contact.json --f9-spatial --output contact
"$prefix/bin/fv2d" --case contact.json --f9-verify contact
```

Generate matching `first-order` inputs without a correction choice to
measure active transfers. The independent `first_visit`,
`spatial_row` and `resolved_slopes` tools compare the actual
density transfers with the analytic derivative and the frozen
thresholds. For a common-time comparison they are paired with the
actual executed clocks from `f9_temporal_contact.py`.


## Nonzero uniform identity and discontinuity control

The installed tests with nonzero entropy captured and replayed all
four Euler combinations of periodic line or affine plane with MUSCL
or WENO-JS5. The recorded low endpoints use exact zero on eight line
cells and 64 planar cells, and the final words match the initial
words. The binaries of this pilot have SHA-256 digests
`d6e91070874a80d76adf22cf7af8f6d865e3462294880f17a5ee04163db23c5b`
for fv1d and
`67027121614032cdc7b3fe19885d77a2c016013ef5176044230304fc02b4efeb`
for fv2d.

Both mandatory low-endpoint checks remain active. The weak checker
encloses its own residual, and the direct comparator checks the
separately decoded update and oriented charge. The zero identity
requires coincident arguments and a zero exact signed contraction.

All six aligned periodic step controls and their six uniform twins
captured and replayed on the isolated pilot. The three MUSCL steps
kept all factors one. The three WENO steps reduced factors on nearby
faces and retained active high-order transfers, while both prescribed
jump interfaces kept factor one. The localized gate therefore found
zero qualifying aligned runs. The Gauss and overdraw controls are
retained in the same artifact family. The criteria and frozen scope
are recorded in the [discontinuity control](../../specifications/CONTRACTS-FV-EULER-HO-discontinuity-control.md).

The [cut-cell supplement](../../specifications/CONTRACTS-FV-EULER-HO-discontinuity-projection.md)
used the same 1D pilot executable. All 18 cases captured and replayed.
All 18 decoded cut-cell states matched their rational projections at
the existing tolerance. No case reduced a factor on a prescribed
jump face. The four nonzero uniform controls also passed. The full
pilot outcome ledger has SHA-256
`e71b2a92d8b7ae241709af341e2dfa57a97afc18227e68a02992fcc69c9ecf09`.
The compact-pulse scope repeated all three jump types with one, two
and three interior plateau cells. All 18 cases replayed and the
six matching method/jump twins retained unit factors. No prescribed
jump face qualified. The outcome digest is
`b360beea89557236b79a05a1c9c55ac77d8491a474f8532d385282036eb569ab`.

The prospective 2D supplement used rational cell averages of a
periodic exact Euler contact travelling obliquely to the mesh.
Each phase supplied 32 prescribed crossed faces across both directions.
All six MUSCL/WENO cases and their two matching twins captured and
replayed on the isolated fv2d above. The conservation-variable
projection matched independently. All six discontinuous runs retained
material high-order transfers. No crossed face qualified.
The outcome SHA-256 is
`1d960e141b25f62523bbe24eb8c6e0ebcbfab0740354cfc5b5b36048a61521`.
These observations cover the four specified families. The localized
limiting gate remains open.

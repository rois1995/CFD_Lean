# U2 native fv2d dispatch and driver pin amendment proposal

**Decision requested.** Freeze the two live driver replacements and their replay procedure before
changing either driver. The [U2 contract](KERNEL-UNIFY-U2-proposal.md) fixes the scope, equality
crosswalk, arithmetic profiles and baseline
`c376a0b3f3aefc415a21c23bd97d29cb7f965001`. The [component lift review](https://github.com/rois1995/CFD_Lean/pull/161#issuecomment-7453811432)
accepted the common lift and the coupled rational replay. The [indexed stepping review](https://github.com/rois1995/CFD_Lean/pull/162#issuecomment-7454327213)
supplies the periodic and fixed spatial equivalences, shared tableau and exact-real readouts.

## Principles compliance

- Apply [Principles §§3–10](../roadmap/PRINCIPLES.md#3-be-discretization-agnostic-at-the-right-level)
  and [Sequencing §§4–6](../roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry). Assemble both
  periodic models and both fixed fixtures through capabilities selected once by the case route.
  Preserve separate ordered face incidences, the component order, and the tagged fixed exterior
  traces. The common stage runner receives the resolved capabilities.
- Apply [Principles §§11 and 16–18](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims)
  and [Sequencing §§10 and 12](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy). Use the
  reviewed exact-real proofs at their original hypotheses. Preserve binary64 operation order,
  preflight and stage-local failures, and output byte ordering, and validate these with separately
  built binaries.
- Apply [Principles §§12–14](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode). Record the
  source revisions, checked driver digests, pinned input revisions, runner and commands together
  with byte-comparison results.

## Driver replacements

| Path | Frozen U2 replay baseline SHA-256 | Replacement behavior |
| --- | --- | --- |
| `FV2Main.lean` | `672391bc34d42483e5720ebc17207e68e35b5d058104816da1adc0dac20f89a7` | Select the decoder and resolved model capabilities at the case route. Bind periodic advection to the shared constructor with the frozen constant logical-speed specialization. Build indexed scalar and Euler calls with the common first-order lift, stored face transfers, ordered scatter and FV update. |
| `FV2Burgers.lean` | `92089a06ecc540da28633319b508a0236f5d9f8f11746a9e76fd5b103091c6f4` | Host the shared periodic constructor and its Burgers binding so `FV2Main.lean` can use both through its existing import. |

One periodic constructor in `FV2Burgers.lean` builds `Physics Float` from the model instance,
`ArithmeticProfile`, numerical transfer, reconstruction mode, resolved mesh and seam, and a
CFL readout. It supplies the common state check, field conversion, FE closure through the shared
indexed step, blend, and radius closure. The readout is the sole model-dependent input to the
radius. For `.periodicAdvection2D` it uses `constantCellRateMaximum` on the validated logical
speed. For periodic Burgers it applies `cellRateMaximum` with `PeriodicBurgers.faceRate` on the
lifted pairs and then multiplies the maximum by `q`. The shared validity scan preserves the first
offending face owner or cell slot and the earliest maximum. The case route evaluates
`|ax - shear * ay| + |ay|` and checks finiteness once, in the existing binary64 order, before
passing the value to the advection readout. The constructor consumes capabilities selected by
the case route. `FV2Driver.physics` and `FV2Driver.burgersPhysics` become bindings to it. Drop
their unused integrator arguments and compare the bound closures against the baseline. The
common `FV1DDriver` planner and fallible `runTableau` observation still own the schedule.

Use `CaseFile.Planar` and `CaseFile.Indexed` decoding as accepted. Keep the route error messages,
case provenance, snapshot cadence, effective CFL and result IDs. In `indexedRun`, both fixtures
use one indexed step parametrized by the model capabilities, transfer profile and exterior
trace. Fixed scalar uses prescribed exterior values and fixed Euler uses the accepted
copy-owner states. Keep the transfer arrays used for `--dump` and the signed boundary amount.

The historical [MD-BURGERS-2D freeze](../reviews/MD-BURGERS-2D/Contract_Freeze.md) reviewed
`FV2Main.lean` and `CaseFile/Planar.lean` at
`84307852031243252f4e1829253e5b3a6c758364`. The later
[implementation acceptance](../reviews/MD-BURGERS-2D/Implementation_Acceptance.md) records
the driver continuity replay and preserves the inherited active kernel pins. Record both
historical versions in the implementation ledger. Preserve the active hashes of
`PeriodicMUSCL.lean`, `PeriodicMUSCLRefinement.lean`, `FixedMesh.lean` and both decoders.
The independently reviewed implementation record will identify the concrete revision and SHA-256
of each of the two active replacements. The verifier will check the immutable U2 proposal, those
active blobs, the baseline driver blobs and the existing inherited sources. Retain all accepted
result statements, raw types, checker pins and archived review evidence.

## Required acceptance evidence

1. Compose the generic equalities through the actual fixed, advection and Burgers driver
   dispatch. Check legacy blend, FE, tableau and observed stage values over the supported
   selections, the two fixed diagnostic arrays and the advection binary64 logical-speed
   specialization. Compose the lifted-face dissipation and ordered reduction witnesses to
   establish the legacy Burgers speed on valid stage inputs. Exercise first-in-order failures
   at the native driver boundary. Compile the coupled rational control through the production
   path as required by KU2-D. Retain the accepted geometry, reconstruction, rational oracle
   and original failure regressions.
2. Build the baseline at `c376a0b3f3aefc415a21c23bd97d29cb7f965001` and the implementation
   candidate on the same runner. Replay all eight periodic advection, seven Burgers and four
   indexed fixture cases, and the synthesized three-by-three later-stage Burgers CFL stop from
   the [U2 inventory](KERNEL-UNIFY-U2-proposal.md#replay-gates). Expected stop status is 2,
   with identical saved partial output and no completion manifest. Use `--cells 16` for the
   shock in both runs and retain the separate larger study. Exercise the forbidden certification flags and the retained
   decoder preflight on the native path.
3. Compare exit status, stdout, stderr, output set and file bytes under identical paths, case
   arguments, snapshot cadence and `CFDLEAN_REVISION`. Preserve the exact commands, both source
   and executable digests, runner and pass/fail results. The separate implementation review
   verifies the exact candidate commit with Integration CI green before merge.

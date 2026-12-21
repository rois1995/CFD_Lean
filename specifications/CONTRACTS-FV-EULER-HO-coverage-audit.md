# F9 · Baseline architectural audit

Baseline `613ff99af464d836fc80233e1d79e3c9beba3ca9`. This is the initial
source and dispatch census for the proposal. The complete configuration
inventory, result map and experimental thresholds are freeze deliverables.

## Reproduce the baseline inspection

Run from the root of the clean baseline worktree.

```sh
git rev-parse HEAD
rg -n 'decodeScheme|decodeBurgersFlux|decodeInvariantDomain|integrators|limiters' CaseFile
rg -n 'F8Driver.selected|F7Driver.selection|decodeCaseSettings|runCase|runPeriodicModel' FVMain.lean FV2Main.lean
rg -n 'def |structure |inductive ' CFDLean/Exec/FV/Contracts/{LongHorizon,EulerFace,EulerBoundary}
rg -n 'ExteriorTrace|ReconstructionContract|reconstructedTransfer|runTableau|advanceFromTransfers' CFDLean/Exec/FV
rg --files specifications | rg '(LONG-HORIZON|EULER-FACE|EULER-BOUNDARY|BLK-HO|HLLX|MD64|HO64)'
```

Check the outcome through the driver, executable stage, reference stage and
result binding. The decoder is evidence of current exposure. The contracts,
instances and geometry determine whether the options can compose.

## Executable and proof coverage at the base

| Family | Actual route and evidence | Composition gaps |
| --- | --- | --- |
| Periodic line | `CaseFile.Schema` and `FVMain.runCase` dispatch cell-average Burgers and Euler with Rusanov, first order, MUSCL and WENO-JS5. The line supports uniform and fixed graded widths and FE/SSPRK2/SSPRK3. The `barth-jespersen` spelling is the existing MC alias on implicit uniform geometry. | The periodic reconstruction wraps stencils. Adapting the view for a bounded line requires one-sided closure with sufficient samples and a verified reconstruction mean. Preserve the alias and record the limiter actually used. |
| Periodic planar | `CaseFile.Planar` and `FV2Main.periodicRun` dispatch advection, Burgers and Euler into their shared Cartesian model routes. Cartesian Euler supports all three reconstruction families. Sheared periodic paths have different model, limiter and stencil capabilities. | The existing directional Cartesian WENO and quadrature may not be applied directly to an arbitrary indexed quadrilateral. Investigate structured affine adapters with a metric check separately from arbitrary cell geometry. |
| Indexed legacy | `CaseFile.Indexed` selects first order and FE. Native Euler uses a copy-owner exterior and the existing oriented-face assembly. Explicit Euler HLL selection is absent. Burgers HLL is backed by `Instances/BurgersHLL` and its own contracts. | Reuse indexed incidence and transfer assembly for physical data. A scalar HLL or HLLX proof cannot supply Euler intermediate-state hypotheses. Nodal Roe operates on a different state space and is not an existing cell-average drop-in. |
| F6 | `LongHorizon/NativeOptions` and the two driver dispatches select a fixed plan and SSPRK3. The installed journal replay binds dimension, model, method, stages and inherited enclosures. The checked high-order MUSCL member uses van Leer. | Existing replay assumptions and arithmetic bindings do not cover a new limiter, F7 policy, F8 boundary, arbitrary plan or different tableau automatically. A physical trajectory needs stage boundary inputs and transfers in the recurrence. F13 owns the cumulative combined report. Do not equate base support for a run with replay coverage. |
| F7 | `EulerFace/Driver.lineCase` and `planarCase` select first-order Euler on uniform periodic geometry, FE or SSPRK3. Per-face preparation uses endpoints, wave bound or greedy. `StageEvidence` checks the realized coefficient, CFL and reference entropy inequality. | Use the face policy on the actual pair at each quadrature node on compatible Rusanov paths, including reconstructed traces and exterior-state boundaries. At prescribed transfers the speed policy applies to interior faces and does not replace the prescribed boundary formula. The theorem on a pair needs a new chain to an updated mean. Verify speed, measure, sign and face ownership. |
| F8 | `PhysicalCase.decodePhysical` selects a bounded uniform line or oriented indexed quadrilateral cells, first-order Rusanov, fixed FE or SSPRK3. `StageExecution.nativeForward` uses `Fixed2D.firstTraces` and `advanceFromTransfers`. Native and reference paths share tableau traversal. Reference interior builds its Rusanov witness. | Replace the first-order trace choice with the common reconstruction and correction capabilities. Separate the boundary realization from the selected interior flux. Generalize the existing stage evidence through the shared tableau, including SSPRK2 where the spatial stage contract applies. The open-boundary ledger is a signed balance with transport and temporal remainder. Preserve the historical arithmetic and replay. |
| BLK and BLK-HO | `Kernel.ExteriorTrace`, `Blocks/FirstOrder`, `Blocks/HO/{Interfaces,ExecutedTransfers,Step,Tableau}` establish shared point or Gauss transfer and compositional real-valued results. | Current exterior input can supply a state. F8 additionally needs an output that prescribes a transfer, plus owner-dependent classification at the final quadrature trace. Use an adapter at the transfer owner and one scatter. Establish positive quadrature weights, conservation of reconstructed means and post-correction admissibility with actual boundary samples. |

## Physical realization to audit in both directions

- `slip-wall-pressure` inserts the pressure transfer at the final inside
  trace. Recheck mass and energy zero and the outward momentum sign.
- `slip-wall-reflected` and `symmetry` build a mirror relation. Preserve
  the frozen meaning of `reflected-rusanov` and discriminate any new
  realization explicitly. A policy or flux is usable here only with
  the required normal/tangential transformation and impermeability.
- The four open branches come from `OpenData`, with strict regime tests
  on the final trace. SV25 prescribes the realized transfer. The
  subsonic outlet uses prescribed pressure in momentum only.
- Far-field data supplies an exterior state. This is the direct test
  of substituting a flux or its face-speed policy without replacing the
  boundary policy.
- Refuse a periodic stencil at a physical patch, a MUSCL slope limiter
  with WENO, insufficient samples, exchanged face policies, ambiguous
  regimes and use of the outlet pressure in the energy transfer.

The independent checker must derive expectations from providers and
consumers and then compare against the proposal inventory and executed
test IDs separately. A check of only their mutual agreement would accept
deletion from both. The #420 proposal-format checker covers declared
rows. The additional F9 check must expand compatible tuples with joint
constraints and reject a fixture with a row absent in both places.

## Research inputs and future consumers

The three sibling repositories were inspected in read-only mode. All
report Lean v4.36.0. No repository-wide licence was identified in their
tracked filenames at these pins. Establish provenance and permission
before copying any implementation.

| Source | Required product data and first gap | Responsible milestone and control |
| --- | --- | --- |
| P1 `131e11ce89786871c2de5a9fcd4cf2c049536c56`, `docs/HANDOFF_P1_FINAL.md` | Physical time and coordinates, exact initial fields, front trajectory and separate side traces, reconstructed states, signed residual and boundary terms. The F6 shock journal has one FV field, so it cannot supply the two traces or front path. | F9 spatial reconstruction, F11 time slabs, F13 provenance, F15 side reconstruction and defect verifier. Refuse an inconsistent side trace. |
| P2 `b1f80a48cf5913cabcc534e010955f1888df2fa3`, `collab/ballistic_rates/HANDOFF_P2_FINAL.md` | Density, absolute velocity, pressure and matching temperature convention, physical fan endpoints, regular reconstructed field, entropy, residual and signed boundary flux. F8 has stage transfers, which do not by themselves establish the continuum boundary integral. | F9/F11 reconstruction and clocks, F13 quantities and units, F15 interval bounds on fan geometry and boundary terms. Refuse altered endpoint or orientation. |
| P3 `954de2062f55edc0eb44ce88afd66639ec25ca44`, `HANDOFF_P3_FINAL.md`, `c6/RELEASE.md` | Side-specific reconstructed states, gradients, trace data, initial position and front speed, characteristic quantity bounds and same-side windows. SolClass4 and continuous interval inclusions are separate from compiled AB9q inequalities. | F9/F11 reconstruction, F13 scope, F15 bridge and seven-component controls. Refuse windows crossing the jump. |
| P5 `954de2062f55edc0eb44ce88afd66639ec25ca44` | Persistence of a solution class is a research question. | No release dependency. |

For the real `e1-moving-shock-trace` case, use the stored binary64 words,
window indices and the two clocks from the F6 fixture and contract. The
physical terminal time is 1/4 and the unit terminal time is 1/128. The
stencil window controls dependence for the fixed numerical schedule.
The current record does not furnish a continuous space-time
reconstruction or a conversion from a reconstructed PDE bound to a bound
on cell means. Check exact equivalences for conservative states, gas,
temperature and entropy normalization before connecting the estimators.

## Baseline executable probe

Use the tagged v0.6.0 `bin/fv2d` and
`share/cfdlean/f8/channel-2d-ssprk3.json` from the technical test
bundle, in a writable directory outside the checkout. The driver
digest is `40998d39340d9337209ca4fd49e468fbed02f892e03f572964d99b679143cf81`.
Run the existing channel with `--output baseline`, then
`--f8-verify baseline` with the same case. Replay returned `verified`.

Change one field in each copy and rerun generation.

| Change | Actual result |
| --- | --- |
| `time.integrator = "ssprk2"` | Exit 2, physical decoder permits only FE and SSPRK3. The generic `ssprk2Tableau` already exists. |
| `scheme.reconstruction = "muscl"` | Exit 2, physical decoder permits only first order. Changing the decoder alone would leave `Fixed2D.firstTraces` in use. |
| `scheme.rusanov_speed = "greedy"` | Exit 2, physical decoder rejects the key. Setting a policy must change the coefficient used by flux, CFL and reference checks together. |

## Initial machine-readable slice

Run `python3 .github/scripts/f9_baseline_inventory.py .` to enumerate the
32 F8 selector tuples from two public mesh routes, two integrators and
eight resolved branches. The indexed route includes rectangular and
sheared cells under the same geometry checker. This count describes
selector tuples. It does not count independently exercised whole runs
or estimate the size of the joint F9 inventory.

The integration workflow already runs tests in `.github/scripts`.
The F8-slice unit test removes a subsonic outlet tuple from both supplied
lists and verifies that the check detects both gaps against the
source-derived inventory. The proposal must still bind the joint F9
inventory to the actual catalog and run receipts.

## Scientific boundaries for the proposal

- [EPO v1](https://arxiv.org/abs/2604.00301v1), §3.2 and Theorem 3.3,
  supplies the Lax–Friedrichs two-point budget under an upper Riemann
  speed. F7 direct checks and the F8 signed boundary calculation can
  supply separate face obligations. Post-update scaling about an
  unchanged mean cannot repair a budget already exceeded by that mean.
- [Liu et al. v2](https://arxiv.org/abs/2603.27478v2) gives an explicit
  DG reference for separating mean and quadrature constraints. An FV
  replay needs its own reconstruction, quadrature and time hypotheses.
- [Cui, Ding and Wu](https://doi.org/10.1137/23M1549365) treats the
  Cartesian decomposition by polynomial space. Before selecting a rule
  prove the moments for the actual executed FV data, including
  substitutions, and establish the geometry mapping on every adapter.

## Independent baseline enumeration

The initial read-only enumeration on the clean base completed
with report SHA-256 `2c9761dac00d1d12c0a731a846e7d2c26310d892e2024215072c8b8e80e9734e`. This was a baseline inventory,
before access to the proposal and distinct from FREEZE.

The reviewer identified these additional scope checks.

- `HighOrderNative.Face` currently requires an interior neighbor. Extend
  shared preparation to represent the owner-only occurrence and its
  physical quadrature point. An exterior state and a prescribed transfer
  require separate evidence.
- `HighOrderNative.Policy.scale` provides a scaling seam for Burgers.
  There is no Euler EPO instance. Apply one cell factor to the complete
  mean-reproducing sample set only after checking that identity, including
  interior samples. Audit the explicit-width MUSCL and graded WENO
  witnesses independently.
- F7's checked bar state and face entropy bound do not supply the
  one-sided split states of BLK-HO. For each admitted rate use the
  applicable split theorem or a new checked update theorem. Match the
  coefficient, area and quadrature weight used by transfer and CFL.
- `ReferenceForward.insideSound` binds F8 transfers to stage means.
  Reconstructed traces require a new binding. In particular the
  cell-mean entropy budget must use the final applied transfer, including
  corrections on all incident faces and the direct boundary contribution.
- Treat legacy endpoint selection and explicitly checked endpoints as
  separate behaviors. Include fixed, CFL-fixed and adaptive schedules
  in the applicability census. Classify them only after tracing stage
  refusal and retry behavior. An old F8 window cannot be reused with
  different stencil reach, stage count or time schedule.

These findings refine the open proposal obligations. Full positive and
refusal keys must still be derived independently of the submitted
catalog and compared with execution receipts before acceptance.

## PDE inputs to preserve and their future consumers

The units below are those of the physical variables, with nondimensional
values interpreted through the case's declared reference scales. The
existing F6 shock run uses length and time maps multiplying the unit
coordinates by 32. Match the laboratory normalization explicitly before
using a result. The columns distinguish an input stored today, an input
planned for the product, and a hypothesis supplied by the user or theorem.

| Consumer and input | Producer | Unit | Availability and gap | Test | Owner |
| --- | --- | --- | --- | --- | --- |
| P1 initial conservative field | Case, decoder and analytical side data | density, momentum density, energy density | F6 stores the sampled binary64 states. Need exact side data and an explicit bridge to the reconstruction. | Compare decoded states against the analytically projected pieces; alter the initial datum. | F13/F15 |
| P1 front position and speed | Analytic reference and separate tracked front | length and length/time | F6 reports the analytical front and one diffuse numerical field. Need separate reconstructed front and speed. | Mutate initial origin or speed and rerun Rankine–Hugoniot residual. | F15 |
| P1 left/right traces and regular side reconstructions | F9 samples, F11 clocks and F15 continuous reconstruction | conservative state and state/length or state/time derivatives | Per-side C1 reconstruction and matching conditions are absent. A diffuse FV state is not a two-trace provider. | Alter a side trace or break one-sided closure. | F9/F11/F15 |
| P1 moving-window endpoints | Case geometry and front trajectory | length over time | Fixed-schedule F6/F8 dependence checks do not prove the moving analytic window. | Reject trajectory whose window crosses an unaccounted external boundary. | F15 |
| P1 signed volume/RH defects and exterior terms | F15 interval integration from the continuous reconstruction | state/time volume defect, conservative flux defect, energy exchange in theorem units | F8 has discrete patch flow data. Continuous residual terms and the entropy normalization bridge are absent. | Recompute signed terms and alter the pressure contribution. | F13/F15 |
| P2 initial rarefaction and fan-edge speeds | Case and analytic ideal-gas branch | density, velocity, temperature; length/time | Ordinary case expressions exist. Need verified principal branch, temperature convention, fan endpoints and transcendental enclosures. | Alter a fan-edge value or gamma. | F15 |
| P2 solver panel states and time slabs | F9 verified samples, F11 clock history and F15 reconstruction | primitive variables, length, time | Saved stage states are discrete, not a C1 field. Need regular panels and exact subdivision at crossings. | Reject a discontinuity or missed moving-edge crossing. | F9/F11/F15 |
| P2 initial energy and forcing residual | F15 panel proof and interval arithmetic | relative energy integrated over length, energy production/time | No deployed producer. Need the signed continuous-time residual and compatible energy convention. | Independent rational panel oracle and altered initial energy. | F15 |
| P2 net boundary term | F8/11 sampled boundary data and F15 continuous flux enclosure | energy/time before time integration | The stage ledger supplies sampled discrete flux; need the theorem's continuous sign and full time slab. | Swap outward orientation or alter the terminal panel. | F13/F15 |
| P3 reconstructed primitive fields and gradients | F9 polynomial data, F11 temporal history and F15 verified reconstruction | density, temperature, absolute velocity and spatial/time derivatives | Need continuum inclusion at every point of the theorem's closed windows. | Alter one interval bound with an independent inclusion check. | F9/F11/F15 |
| P3 initial front, side windows and speed | Analytic initial data and a separate tracked front | length, time, length/time | Need front certification and strict same-side tests over the entire segment. | Segment crossing the shock must fail, even if an endpoint is valid. | F15 |
| P3 AB9q characteristic inputs and seven-component inequalities | F15 transformations and interval replay | normalized relative density and temperature quantities, absolute velocity and front quantities in theorem units | Compiled laboratory inequalities use external field inclusions. Need gas/entropy equivalence and audited transformations. | Force a near-threshold failure in a separate component; keep original radii when smaller radii lack a proof. | F15 |
| P3 solution class | Explicit analytic premises recorded by verifier | logical proposition, no numerical unit | `SolClass4` remains a hypothesis. A residual or observed shock cannot establish it. | Reject a report that drops the premise or calls the bound unconditional. | F13/F15 |

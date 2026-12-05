# MD-UNIFY-2D proposal for a shared periodic finite-volume kernel

**Decision requested.** Independently freeze the claims and compatibility controls below at the reviewed
proposal revision. Baseline `cb5541697f704d52139fe83e031552829be61b4c` on `develop`.
This amendment follows [MD-MUSCL-X](../reviews/MD-MUSCL-X/Acceptance.md) and
[MD-BURGERS-2D](../reviews/MD-BURGERS-2D/Implementation_Acceptance.md). It is a prerequisite for the
periodic Euler proposal. Euler physics, admissibility and fallback, non-periodic boundaries, unstructured
meshes, and machine-arithmetic certificates are outside the amendment.

## Representation and arithmetic

Use the accepted [MD-MESH family](../reviews/MD-MESH/Acceptance.md), including periodic seam data,
the existing oriented interiors, the four incident records per cell, and the empty boundary. Let `N ≥ 2`,
`q = 1/N`, `Vₖ = q²` and `s ∈ ℝ`. Reuse the accepted cell and oriented-face indices. Opposite
incidences at `N = 2` may reference the same cell and keep separate slots and offsets.

Use a state with a finite component count `d ≥ 1`, represented as `Fin d → α`. The singleton embedding
`pack u = fun _ => u` and reading at `0 : Fin 1` identify a scalar with a one-component state. Use
`Scalar α` and the existing comparisons for reconstruction. The state uses componentwise zero, addition
and subtraction. The physics record supplies three operations:

| Operation | Contract |
| --- | --- |
| `transfer S l r` | One numerical transfer for the ordered owner and neighbor states on the full oriented area `S`. It returns an area-integrated state vector. It can couple the components. |
| `dissipation S l r` | An area-integrated scalar speed for that same ordered pair. For a Rusanov instance the flux and the rate calculation use the same coefficient. |
| `scale a u` | Scalar multiplication of the state. The accepted scalar instances use the existing multiplication in its existing operand order. The real compatibility law is `scale a u j = a * u j`. |

An instance chooses its transfer expression. Upwind advection retains `Mesh2D.upwind`, including its
`0 ≤ a · S` test. Its face dissipation is `|a · S|`. The native advection planner continues to use
`|aₓ − s aᵧ| + |aᵧ|` with the same floating-point expression. Burgers uses
`PeriodicBurgers.dissipation` and `PeriodicBurgers.flux`, including the existing operation order
in the projected central term and the dissipation term. The native Burgers planner and stage check
continue to aggregate that coefficient over the same face records and use the accepted
`localRates` and `speed` conventions. This includes the earliest maximizing cell and the initial
`(0, 0)` accumulator. The stage-local dissipation input is built from the generic ordered traces.

## Shared reconstruction and stepping

Use the existing `PeriodicMUSCL.Mode`. Project onto each component and use the same LR-A1
raw gradient and accepted Barth–Jespersen calculation on its scalar values. First order reads the
incident means. Unlimited MUSCL uses factor one, and limited MUSCL uses one factor per cell and
component. Provide the Burgers-style explicit-factor view with a supplied scalar per cell and
component. In both MUSCL modes each side adds the dot product of its scaled gradient and its own
seam offset to its mean. Reuse the accepted scalar gradient and factor helpers and preserve scaling
before the dot product. The components form one ordered pair of states per face before evaluating the
physics. Compute the transfer once for scatter, add at its owner and subtract at its neighbor.

Use the accepted [fixed-mesh scatter and update](../CFDLean/Exec/FixedMesh.lean). Forward Euler
is `uₖ − scale(dt / Vₖ, Rₖ)`. Define the existing Shu–Osher FE compositions over these states, using
the same `Scalar` coefficients, ordered sums and single timestep. The SSPRK2 result is
`u/2 + E(E(u))/2`. For SSPRK3 use `w = 3u/4 + E(E(u))/4` and return `u/3 + 2E(w)/3`.
Every FE call reconstructs from that call's input. The supplied-factor SSP form uses the given field
at every FE call. The native stage-checking path keeps the existing clock and checks, using the
same state blend and the generic FE and SSP operators.

## Claims and legacy bindings

The exact-real field is `Cell N → Fin d → ℝ`. Its spatial reference uses the accepted mathematical
LR-A1 and Barth–Jespersen definitions componentwise and the mathematical fixed-mesh residual and
update on these states. Its time reference uses [Time.SSP](../CFDLean/Time/SSP.lean). Relate the
indexed and mathematical transfer and dissipation operations by equality under the accepted
`areaVector` conversion for every relevant area and state pair. The generic correspondence
assumes those instance laws and exact-real scalar scaling. It imposes no sign or wave-speed
assumption, and holds for arbitrary real fields and real timesteps. The
[result map](MD-unify-2d-results.json) reserves the following IDs.

| ID | Binding requirements |
| --- | --- |
| MD-UNIFY-2D-P | On every accepted indexed input, singleton read-back of generic raw gradients, factors, traces, transfers, residual, FE, SSPRK2 and SSPRK3 equals the corresponding legacy scalar result for advection and Burgers. State equality at the legacy arithmetic assumptions and operation order, before restricting to ℝ. Cover all three modes. Also bridge the Burgers explicit-factor traces, transfers, residual/FE and SSP composition with supplied factors, and the trace/dissipation inputs to its existing CFL helpers. |
| MD-UNIFY-2D-E | One generic indexed-to-real correspondence for raw gradients, factors, ordered traces, face dissipation and transfers at `faceIndex` where face-indexed, and residual and FE at `cellIndex`. Include the supplied-factor form and its zero-factor reduction. Reuse periodic mesh and seam refinement, scalar reconstruction correspondence and scatter refinement. Scale and compare amounts componentwise if a proof reads the state through its projections. |
| MD-UNIFY-2D-S | One generic reading theorem for each indexed SSP map against `Time.SSP` with the same mathematical FE operator and timestep. Cover the supplied-factor form by the same lifting argument. |
| MD-UNIFY-2D-L | Derive the specialized advection and Burgers indexed refinement conclusions as corollaries of P/E/S and the instance flux correspondences. Record the proof routes from the singleton equalities to the existing limiter, invariance, conservation, relabeling and zero-factor claims, at their original hypotheses. |

Under L, cover MD-MUSCL-F/B/Z/K/C/R/A, MD-MUSCL-X-I/E/S, and MD-BURGERS-2D-C/K/R/Z/E/S at
their existing proof surfaces. Claims on a wider mathematical mesh or a different boundary setting
keep that domain and specialize to the periodic instances where applicable. Add public specialized
corollaries for the same indexed refinement conclusions. Keep the existing named declarations and
their proofs as the accepted reference and equality witnesses. An equality only over ℝ, a copy of
each accepted indexed refinement proof, or a driver that still dispatches to separate legacy stage
kernels does not satisfy this amendment.

## Protected sources and production integration

Add new modules for the shared kernel, instances, refinement and equality bridges.
Keep these accepted sources byte-identical to the baseline:

- MD-MESH and LR-A1 geometry, indexing, gradients and seam sources.
- The MD-MUSCL mathematical sources and `CFDLean/Exec/PeriodicMUSCL.lean` and
  `CFDLean/Exec/PeriodicMUSCLRefinement.lean`.
- `CFDLean/Exec/PeriodicBurgers.lean`, `CFDLean/Exec/PeriodicBurgersRefinement.lean`,
  `CFDLean/Exec/FixedMesh.lean`, the shared stage clock `FV1DUnifiedDriver.lean`, and the case reader
  `CaseFile/Planar.lean`.
- The accepted contracts, result maps, oracle sources, review bundles, and all prior raw theorem entries.

Change only the periodic numerical adapter in `FV2Main.lean` and the numerical adapter in
`FV2Burgers.lean` to route native advection and Burgers through the generic FE, blend and SSP maps.
Both adapters retain the scalar driver boundary. The Burgers adapter uses the generic
dissipation pairs and the accepted rate and maximum helpers. The fixture route, case files, public options,
output schema, diagnostics, stop behavior and manifest IDs are preserved. Evidence and
catalog projections may gain new entries through their normal generators. The implementation
records its inherited source hashes from the reviewed baseline and verifies byte identity and the
existing raw theorem entries against that baseline.

## Exact controls and hosted compatibility replay

Run the [proposal oracle](../benchmarks/ReviewCases/md_unify_2d_oracle.py) with
`python3 benchmarks/ReviewCases/md_unify_2d_oracle.py`. It replays the accepted advection and Burgers
oracles and uses their independent geometry and scalar reconstruction for a two-component
fixture on Cartesian and sheared `N = 2` meshes. Its artificial transfer couples the two states'
components, so separate scalar runs cannot replace a vector transfer. The control checks the
component-specific factors, ordered traces, transfers, residuals, FE, both SSP updates, and
amount and zero-factor reduction. Replay these expectations through the production indexed ℚ kernel,
and replay the inherited scalar controls against the generic instances, including fresh versus stale
factors, seam records, and the Burgers dissipation, rate and CFL controls.

At implementation, build baseline and candidate `fv2d` independently with the same pinned toolchain
and runner. Extend the [native continuity harness](../scripts/replay_fv2d_continuity.py) to compare
all 19 baseline 2D cases (eight advection, seven Burgers, four indexed fixtures). Use the same
case paths, arguments (including `--dump` and `--snapshot-every 1`), output paths and
`CFDLEAN_REVISION` override on both binaries. Compare exit status, stdout, stderr, output file sets,
and every saved byte including manifests, meshes, diagnostics, references and snapshots.
Use the committed case defaults. Add a later-stage Burgers CFL stop control from the existing
native suite and compare its exit status, diagnostics and partial output. Keep the existing case
and driver regressions, and record the hosted run, executable digests, toolchain and exact
baseline and candidate revisions. This replay measures native compatibility for the selected inputs.

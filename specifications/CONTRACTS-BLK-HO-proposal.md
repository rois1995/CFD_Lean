# CONTRACTS BLK-HO · Invariant domains for reconstructed FV steps

**Decision requested.** Freeze a reconstruction contract and a high-order
invariant-domain proof for the shared finite-volume kernel. This batch covers
MUSCL and WENO-JS5 on uniform periodic 1D meshes and periodic Cartesian
2D grids. Use
conservative Zhang–Shu scaling for scalar Burgers WENO and conditional checks
for Euler. The baseline is `develop` at `ceff2a932eea11eedc6077ef891e4969882df914`, the merge of PR #325.
[Result map](CONTRACTS-BLK-HO-results.json) ·
[Accepted first-order and time contracts](../references/CONTRACTS-BLK.md)

The Zhang–Shu construction expresses the cell mean through boundary and
interior quadrature values, then preserves the domain through a convex
combination of first-order-type subcell updates. The boundary quadrature
weights restrict the timestep. For Euler the convex set consists of conserved
states with positive density and pressure. The choice of executable
reconstruction and the proof that its evaluated samples have the required
weights are obligations of this proposal.
[Zhang and Shu, J. Comput. Phys. 229 (2010), 3091–3120](https://doi.org/10.1016/j.jcp.2009.12.030) ·
[Zhang and Shu, Proc. R. Soc. A 467 (2011), 2752–2776](https://doi.org/10.1098/rspa.2011.0153)

## Principles compliance

Keep the existing `ModelContract`, `FluxContract`, `MeshContract`,
`BoundaryContract` and `TimeContract`. Add `ReconstructionContract` beside
the existing interfaces. Bind it to the traces actually used by `lift`,
`facePair`, `fvResidual` and `advanceFV`. For integrated Cartesian WENO
use the existing face samples and quadrature, with a proof relating that
sampled sum to the shared scatter. One spatial proof handles the realizations
below. Subcell balances are proof data explaining the existing residual.
This applies principles 3–10, 16 and 17.
[Principles](../roadmap/PRINCIPLES.md) ·
[Positivity and admissibility](../roadmap/SEQUENCING.md#7-positivity--admissibility-framework) ·
[Geometry-aware reconstruction](../roadmap/SEQUENCING.md#8-geometry-aware-multidimensional-gradients-and-reconstruction) ·
[CFL policy](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy)

The proposed design change is a shared finite-sample scaling adapter around
the existing reconstruction, plus an opt-in stage check over its evaluated
data. Keep algebra generic and put numeric validation and diagnostics in
the driver. Exact-real Lean results, native Float observations, and measured
convergence have distinct evidence and uses. New paths report Float
certificates as `unavailable`. The current `CertificateSelection.Witness`
scope remains in force. This applies principles 1, 2, 11, 12, 14, 15 and 18.
[Principles](../roadmap/PRINCIPLES.md) ·
[Machine arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic) ·
[Run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode) ·
[Convergence](../roadmap/SEQUENCING.md#23-accuracy-convergence-and-error-estimates)

## Claims and hypotheses

### BLK-HO-RECON

For an actual stage input, each cell has finitely many conserved samples
`X_j` with weights `ω_j ≥ 0`, `Σ_j ω_j = 1` and
`Σ_j ω_j • X_j = mean(c)`. Every `X_j` lies in the same convex set
`K`. Assign every external oriented occurrence `k ∈ contrib c` to its
actual boundary sample. In an integrated face rule retain the additional
face quadrature index, its nonnegative transfer weight `q`, and the matching
neighbor sample or boundary value. Optional interior samples carry the rest
of the mean. Every occurrence contributes its own term even when distinct
occurrences reference the same trace value. Use the actual conserved
states after coordinate conversion and the selection performed by the chosen
execution path.

Pair this sample contract with a subcell partition of the cell's oriented
occurrences. Each external contribution appears once with its actual oriented
weighted transfer. Each auxiliary interface contributes that same transfer
with opposite signs. The partition supplies a geometry-only balance at each
positive-weight sample. In this batch, use groups of incidences whose
transfer multiplier `q` is constant within the group and whose signed
full-face areas sum to zero. This yields central-flux cancellation by
`ModelContract.fluxAdd` at the single state `X_j` of that subcell. It
requires no real homogeneity premise for the physical flux under quadrature
scaling. Zero-weight samples carry no residual. On a directional auxiliary chain the
orientation and full area are those of the corresponding direction's
positive physical face. All endpoints carry its transverse multiplier
`q = w_τ` in 2D WENO and `q = 1` in MUSCL and 1D WENO. Use the same
multiplier on every auxiliary interface of that chain. The kernel still
advances the original cell mean through its existing scatter.

### BLK-HO-LOCAL and BLK-HO-FE

Prove a local convex-average rule from the nonnegative weights summing to
one, the mean identity, the auxiliary-cancelling residual identity, and
membership of the local subcell updates. The sample membership,
`ReconstructionContract`, and central cancellation enter the flux-contract
specialization. There each positive-weight sample is updated on
volume `ω_j * V_c`. Use the owner or neighbor side of `FluxContract` on
the actual sample pair and the matching side of the auxiliary transfers.
The central part cancels at that sample. The remaining update is a convex
combination of its original sample and admissible flux witnesses.

State the computable sufficient CFL **at every positive-weight sample** as

```text
dt * Σ_{k incident to j} q_k * ρ(a_k, L_k, R_k) ≤ ω_j * V_c .
```

Here `dt ≥ 0`, `V_c > 0`, `ρ` is the area-integrated
`FluxContract` rate, and the sum counts every external occurrence and every
auxiliary term of that subcell. Use `q_k = 1` on unsampled faces. If
expressed using a rate per unit area, multiply by the corresponding measure
once. Planning and stage validation use the maximum over `(c,j)` of the full
rate sum divided by `ω_j * V_c`, including auxiliary rates. The active
endpoint volume is `V_c/6` in 1D WENO and `w_τ * V_c/12` in 2D WENO,
which gives `V_c/12` per line after cancelling the common transverse
multiplier in the CFL. The geometry balance used here is per subcell at one
sample state.

Use `ModelContract` for convexity and state operations, the mesh and the
partition for positive subvolumes and cancellation, and `BoundaryContract`
for exterior traces. Conclude that the actual reconstructed FE update lies
in `K`. This is a sufficient invariant-domain condition, separate from a
method-specific convergence or timestep optimality claim.
[Shared scatter](../CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean) ·
[Kernel](../CFDLean/Exec/FV/Kernel.lean)

### BLK-HO-RECOVER

Recover `advance_reconstructed_mem` at its original name and raw type.
Instantiate the local convex-average rule with two weights of `1/2` and
the two pre-established half-step membership premises. The right and
left subcell use the same internal transfer, so it cancels. Use the existing
`advance_reconstructed_halves` equality or prove its instantiation of the
new local identity. The recovery uses the theorem's existing premises,
which already assert membership of the two half-updates.
[Reconstructed update](../CFDLean/Exec/FV/Contracts/ReconstructedUpdate.lean)

### BLK-HO-PATH

Instantiate `runTableau_preserves` with the reconstructed FE step and
the kernel blend. With valid initial means and the existing time contracts
for FE, SSPRK2 and SSPRK3, check the reconstruction, boundary and sample CFL
hypotheses at each actual stage label, time, timestep and input read from the
evaluated prefix. The convex blend preserves `K`. The claim is for the pure
exact-real interpreter and applies only where those hypotheses hold.
[Shared stage guards](../CFDLean/Exec/FV/Contracts/Blocks/Tableau.lean)

### BLK-HO-MUSCL

On uniform periodic lines, opposite linear traces have the mean as their
average. The existing uniform 1D Barth–Jespersen selector maps to MC.
For Cartesian 2D use this equality separately in each coordinate direction.
Weight each direction by `1/2`, giving `1/4` per face in the
four-trace decomposition. Pair the opposite face traces through auxiliary
transfers in the corresponding direction. Prove the mean identities for the
actual executed reconstruction.

For scalar interval data on these meshes, prove the neighbor bounds using
the actual `limiterSlope` formulas with `instScalarSignReal` for
minmod, MC, superbee, van Leer and
van Albada. Handle the signed slope and denominator branches. Include
Barth–Jespersen for the available midpoint paths by proving the single
limited gradient obeys the local extrema constraints and the opposite
offsets give the mean identity. Unlimited `none` satisfies the linear
mean identity and can leave the interval. Use the Euler conditional rule
below for conserved-state membership, independent of the slope limiter.
[1D reconstruction](../CFDLean/Exec/FV/Reconstruction1D.lean) ·
[2D reconstruction](../CFDLean/Exec/FV/Reconstruction2D.lean) ·
[Limiter formulas](../CFDLean/Exec/LimiterKernel.lean)

### BLK-HO-WENO

Choose conservative Zhang–Shu scaling for scalar Burgers. WENO-JS5 supplies
its actual endpoint traces. On each normal line use the Gauss–Lobatto
endpoints and midpoint with normalized weights `(1/6, 2/3, 1/6)`. Define
the midpoint as the value at the center of the auxiliary quadratic matching
both endpoint traces and the line mean. Prove the weighted mean identity,
including the midpoint, before scaling. The endpoint computation remains
the existing WENO reconstruction. The auxiliary quadratic supplies proof and
limiter samples at the Gauss–Lobatto nodes.

In Cartesian 2D, retain the shared transverse three-node Gauss–Legendre
face rule, with exact-real nodes `0, ±sqrt(3/5)/2` and normalized
weights `4/9, 5/18, 5/18` assigned by node. The exact quadrature identities
use these real constants. Pair the actual opposite face samples at the
same transverse node. Use the existing transverse polynomial representation on cell means
to obtain each directional line's mean with the same `epsilon` and nodes
as the face samples. The nonconstant basis has zero mean, and the rule is
exact through degree four. Prove that the weighted directional
line means each recover the cell mean. Use the one-dimensional
Gauss–Lobatto construction along each line. The final weights are the
products of direction weight `1/2`, transverse weight and normal
Gauss–Lobatto weight. The boundary term for a face sample retains the
existing transverse transfer weight and oriented full-face area. The
subcell chain along each line gives the auxiliary cancellation.

For scalar Burgers, scale all samples belonging to a cell by one factor
`θ ∈ [0,1]` about its mean `m`. With prescribed bounds `lo ≤ m ≤ hi`,
take the minimum of `1` and the ratios `(hi-m)/(max_j X_j-m)` and
`(m-lo)/(m-min_j X_j)` for the violated bounds. A ratio is used only
when its bound is violated. Clamp the executable factor to `[0,1]` and
prove the clamp is redundant under the real premises. Prove that the same
factor puts all output
samples in `[lo,hi]` and preserves the weighted mean. Feed the scaled
boundary samples to the actual transfers. Measure the behavior on smooth
cases as specified below. [Cartesian WENO](../CFDLean/Exec/FV/CartesianWeno.lean)

### BLK-HO-EULER and BLK-HO-DRIVER

Choose conditional Euler high order in this batch. The real Euler claims
assume all conserved trace and interior states satisfy `ρ > 0` and
`p > 0` for the case's `γ > 1`. Reuse the accepted Euler convex domains
and split-flux facts, supplying any missing area-generic model or flux
adapter as an additive lemma. Prove the mean and quadrature identities in
conserved components. Componentwise limiting alone supplies no
Euler admissibility hypothesis.

Select the new paths through an optional `scheme.invariant_domain` block.
Propose `mode = "scale"` with finite ordered `bounds = [lo, hi]` for
Burgers WENO, `mode = "check"` with the same bounds for Burgers MUSCL
with a listed bounded limiter, and `mode = "check"` with the strict
physical predicate for Euler MUSCL/WENO. The opt-in 1D paths require the
uniform mesh option. The 2D paths require zero shear. Decode errors name
the invalid path, including unlimited MUSCL with Burgers check mode.

For every opt-in run, evaluate all boundary and interior candidates and
check the values that the step will consume. The selected Euler path is
strict. Its actual trace provider returns the raw candidates on a successful
guard, and a failed guard stops before any fallback or flux evaluation.
For the exact-real provider use the strict Euler domain predicate and fix
the raw sample mode to return the same candidates for the guard and update.
The old provider continues to apply its legacy fallback on the default
path. Burgers scaling checks the scaled values and Burgers MUSCL checks its
selected linear traces. Reuse shared stage validation and stop on failure
with step, stage, cell and trace or interior node. The diagnostic
distinguishes inadmissibility and sample CFL failure.

The opt-in Burgers WENO path also uses the raw sample provider in both
dimensions. Its exact-real instance feeds the raw WENO candidates directly
to the scaling adapter. A nonfinite raw candidate on the Float path stops
the stage with the same diagnostic before scaling.
Use the same sample layout and rate calculation for planning and the actual
stage guard. Normalize the rate by the sample volume once, and use unit
scheduler scale for the normalized rate. Require `0 < cfl ≤ cfl_max ≤ 1`
in the opt-in mode. For Burgers validate ordered finite bounds and every
initial mean at startup, and check each actual stage mean against the
bounds before reconstructing. Check the resulting samples and
rates before consumption so a failed Float computation has a stage
diagnostic.

Report Float certificates as `unavailable` for each new path. Gate the
legacy collector and the direct interval, stage and trajectory emitters
at dispatch, since their current coverage carries no high-order
invariant-domain mode. Use reason `"unsupported-invariant-domain-reconstruction"`
and exercise explicit certificate requests in the native manifest controls.
The exact-real refinement IDs are `BLK-HO-FE` and `BLK-HO-PATH` plus
`BLK-HO-WENO` for Burgers scaling, `BLK-HO-MUSCL` for Burgers checking,
or `BLK-HO-EULER` for strict Euler checking. Reserve legacy IDs for the
default reconstruction and scheduling paths.

Existing case files retain their default reconstructors, fallback behavior,
profiles and serialization. High-order fixed indexed 2D, positivity limiting
for Euler, and new Float certificates are outside this batch. Package B's driver
acceptance is scoped to the existing Rusanov transfer and is independent of
Package A's opt-in dispatch.

## Executable crosswalk and pins

| Result | Existing binding point |
|---|---|
| Local theorem and recovery | `advance_reconstructed_cell` and `advance_reconstructed_halves`, and the kernel's signed occurrence sum. No accepted theorem type changes. |
| MUSCL | `Periodic1D.muscl`, `Reconstruction2D.directional`, and the existing Barth–Jespersen reconstruction paths. |
| WENO | `Periodic1D.wenoJS5`, `CartesianWeno.faceSamples` and `CartesianWeno.integrate`. Expose the shared transverse evaluator where needed for the quadrature identity. |
| Time and diagnostics | `runTableau_preserves`, `FV1DUnifiedDriver`, `FV2Main`, and the current case schema and manifest paths. |

Bind new declarations to the result map and theorem catalog. Compare original
pretty and raw types byte for byte and append only the newly promised types.
Preserve existing case output and audit its byte comparison by replaying the
baseline and candidate with the same toolchain and case inputs. Record
build-identifying fields separately in the CI comparison.
[1D driver](../FV1DUnifiedDriver.lean) · [2D driver](../FV2Main.lean) ·
[Case-file guide](../docs/guides/case-files.md)

## Acceptance checks

- Use an independent exact-rational oracle and Lean replays of the same
  inputs. Use `K=[0,1]` for the weighted-CFL control, with unit cell measure, unit
  positive upwind speed, a zero incoming trace, and local line samples
  `(0,0,1)` with weights `(1/6,2/3,1/6)`. At `dt=3/8` the local
  incident rate bound `2` passes with a fictitious weight one and fails
  at the true boundary weight. The mean moves from `1/6` to `-5/24`.
- Use the unit-width periodic field `(0,0,0,0,1,1,1,1)` with interval
  `[0,1]` and regularization `1/100`. The stencil on zero-based cell
  two is `(0,0,0,0,1)`. The unscaled JS5 right trace is
  `-9/2273780`. Record both traces, the positive-weight sample set, and
  the scaling factor. The lower bound forces factor zero in this cell,
  so the scaled samples are zero and their weighted mean stays zero. Also
  check the guarded Rusanov FE step at `dt=1/16`. Both transfers at this
  cell vanish and the updated mean is zero. The oracle independently
  evaluates the WENO stencil, scaling and step.
- Check the linear mean identity with mean `1/2` and traces
  `(-1/4,5/4)` for `K=[0,1]`. The contract rejects the trace despite
  the exact mean identity. For the Euler rejection use `γ=2` and the
  conserved traces `(1,2,1)` and `(1,0,1)` in 1D. Their mean
  `(1,1,1)` has pressure `1/2` while the first trace has pressure
  `-1`. The stage check rejects that trace.
- Repeat the two boundary faces three times on a unit cell using upwind
  speed of magnitude one, outgoing trace `1`, incoming trace and exterior
  `0`, and two subcell weights `1/2`. Include the three auxiliary
  transfers that close each subcell. Counting each geometric face once
  gives local rate `2` and admits `dt=1/4`. Counting all occurrences
  gives rate `6` and rejects it. The actual unguarded update is `-1/4`.
  At `dt=1/12` the occurrence CFL holds and the mean becomes `1/4`.
- Measure convergence on the smooth Burgers and Euler cases from
  `tools/fv_parity_study.py`. Compare existing and opt-in
  paths on levels `32,64,128,256` in 1D and `12,24,48` cells per
  direction in 2D. Use the parity study's times `0.055` and `0.040`
  for Burgers and `0.125` and `0.120` for Euler, respectively.
  The Burgers comparison stays before shock formation. Report volume-weighted
  L1 errors for Burgers and Euler density both globally and at centers where
  the exact field's gradient magnitude at the measurement time is at least
  `0.1`, together with guard outcomes and limiter activation. Target spatial order near two
  for MUSCL and five for WENO away from extrema. Control temporal error
  through a spatial residual measurement and full runs with target CFLs
  `1/4`, `1/8`, and `1/16`. Publish the method and achieved slopes
  separately for spatial and full-run measures. The measurements and any
  difference from the targets are required evidence, with no numerical
  slope threshold for theorem acceptance. The result map records this as
  measured evidence. [Parity study](../tools/fv_parity_study.py)

The independent freeze applies to the exact proposal-and-result-map
revision and records the Principles and no-copy disposition. After Package A,
implement in separate PRs for the interface, general theorem and recovery,
instances, and driver and evidence. Each PR receives independent statement
review and green Integration CI before merge. Send the integrated revision,
exact bindings and evidence to the independent acceptance reviewer.
[Milestone workflow](../CONTRIBUTING.md#milestone-workflow)

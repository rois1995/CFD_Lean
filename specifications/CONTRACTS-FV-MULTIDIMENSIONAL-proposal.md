# Binary64 trajectories for Cartesian Burgers and Euler and exact Euler entropy

Request an independent freeze of workstream 4 on develop
`cdb77305a63c9221f4708a3e59f3194253ca7d6a`. The paired
[result map](CONTRACTS-FV-MULTIDIMENSIONAL-results.json) states the four
implementation packages. The [standing authorization](../reviews/Standing_Authorization.md)
permits work after the scientific freeze. The independent cumulative verdict
and exact hosted checks govern integration.

The preceding [C5 acceptance](../reviews/CONTRACTS/C5-Entropy-Acceptance.md)
covers exact uniform periodic Burgers in 1D. Reuse its conservative energy
identity and the [HO64 accepted](../reviews/CONTRACTS/HO-BINARY64-Acceptance.md)
interval and trace evidence design. The existing [BLK-HO acceptance](../reviews/CONTRACTS/BLK-HO-Acceptance.md)
proves conservation and conditional admissibility in the shared blocks. Use
its hypotheses exactly where the new path audits them.

## Principles compliance

Use `CFDLean.Exec.FV.Kernel`, `Mesh`, `Tableau`, `TableauRelation`,
`Contracts/Blocks` and the existing model, reconstruction and geometry
instances. A shared concrete profile composes the lift, selected
reconstruction and limiter, orientation, paired transfer, scatter and time
integrator. The interval shadow changes the scalar and state representation,
while calling the same profile or a relationally equivalent implementation
with identical consumed arithmetic and stage structure. Bind real, interval
and native use at the level where the existing code selects the profile.

The result map cites the affected [principles](../roadmap/PRINCIPLES.md).
Use sequencing on [geometry](../roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry),
[reconstruction](../roadmap/SEQUENCING.md#8-geometry-aware-multidimensional-gradients-and-reconstruction),
[timestep](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy),
[machine arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic),
[provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode)
and [error assessment](../roadmap/SEQUENCING.md#23-accuracy-convergence-and-error-estimates).
The review must dispose of the following design choices:

- Generalize the existing interval relation from scalar states to ordered
  conserved components and geometric weights. The model stays a capability
  instance and the line and Cartesian views remain the existing mesh instances.
- Expose the pure profiles consumed by native preparation and the trace
  hook if a current `private` definition hides the needed binding. Any such
  extraction requires evidence that old entry points retain their order,
  native states and outputs. Numerical formulas remain in their shared
  blocks. A guarded shadow may materialize evaluations through the shared
  operators, and its relation must be checked.
- Extend the exact periodic face entropy relation to signed incidences and
  cell measures. Use the already common time blend and geometric scatter.
- Issue a dedicated method-scoped record from the successful observed
  native run. Model choice, geometry, words, proofs and provenance are
  explicit. The qualification path reuses general arithmetic checks rather
  than adding a second parser for solver semantics.

No copy of the limiter, reconstruction, lift, transfer, scatter or time
implementation is requested. The independent small-case oracle is an
acceptance control outside the proof and production boundaries. A route may be explicitly unsupported or a
step refused. Successful records pin a theorem and a compiled binary
separately. Changing accepted source or a pinned arithmetic path requires an
independent amendment for that scope. The archive and raw types of accepted
results are preserved. Update the catalog, result map, audit, capability map
and import graphs for the bindings introduced here.

## MD64-B, Cartesian Burgers and the scalar entropy criterion

Certify nine profiles in this workstream. In Cartesian Burgers certify first
order, directional MUSCL with van Leer and Cartesian WENO with SSPRK3. Use
the zero-shear periodic Rusanov routes of `fv2d` on the existing `n×n` grid.
No alternate route selection, HLL, gradient MUSCL or invariant-domain mode
is required. Preserve and test them as regressions where applicable. Axis
neighbors wrap separately. Each periodic face retains its orientation,
incident cells, normal area and multiplicity, including the two distinct
faces between a pair of cells when an axis has only two cells.

For exact Cartesian scalar Burgers, write the area-integrated transfer
`G_f = |A_f| Σ_j w_{f,j} F_{f,j}` once for each oriented face, using unit
normal numerical flux `F`. Existing code that passes the full area vector to
`F` must apply only the quadrature weights afterward. Let `D_i` be the
signed sum of incident `G_f` from tail to head, `V_i > 0`, and
`u_i⁺ = u_i − dt D_i / V_i`. Set

- `P = Σ_f (u_tail − u_head) G_f`;
- `S = Σ_i D_i² / V_i`;
- `E(u) = Σ_i V_i u_i² / 2`.

Prove the oriented conservation sum and
`E(u⁺) − E(u) = −dt P + dt² S / 2`. The sufficient guard is `dt ≥ 0`,
`P ≥ 0` and `dt S ≤ 2P`. Widths, positive volumes and periodic incidences
are checked before evaluating transfers in a checked variant. Bind the
identity to the actual advance from shared transfers for both directions,
including the WENO quadrature sum. A rectangular two-spacing Cartesian
mathematical fixture checks distinct face lengths and cell volume. The
native certificate scope is the supported zero-shear square-grid driver.

If the guard refuses, a first-order conservative fallback may accept when
the area-weighted first-order scalar condition
`dt / V_i * Σ_{f incident i} |A_f| α_f ≤ 1/3` holds on the actual input.
Prove this by extending the C5 one-sided flux bounds and weighted square
estimate to the four geometric incidences. Use scalar Burgers in the
diagonal physical direction and the existing oriented Rusanov operator.
Check local balance with oriented face entropy flux and global cancellation.
The optional checked stages compose with the existing SSPRK3 by convexity.
A certificate of the original binary64 scheme has a discrete error bound.
The machine scheme obtains an entropy claim only through a separately
specified and audited machine theorem.

## MD64-E1 and MD64-E2, Euler binary64 trajectories

Certify Rusanov with first order, directional/componentwise van Leer MUSCL
and WENO-JS5 with SSPRK3 in the periodic uniform `fv1d` path and in the
zero-shear Cartesian `fv2d` path. The 1D ordering is density, momentum,
energy. The 2D ordering is density, x and y momenta, energy. Use existing
Euler kinds and their component projections. Record `γ` and all geometric
and case parameters from their saved binary64 words. The real reference
uses the exact embedding of those physical parameters, per-cell measures
and oriented face areas. Prove the comparison with exact `γ > 1`, including
when `7/5` is represented by a nearby word. The real SSPRK3 coefficients
are exact rationals. The Cartesian reconstruction and quadrature comparison
uses the exact reference abscissae `(−√(3/5)/2, 0, √(3/5)/2)` and weights
`(5/18,4/9,5/18)`. The native replay uses the table words and order of
operations actually consumed by the prepared profile, and the interval
reference encloses the exact quadrature constants separately.

For exact weighted state error use
`Σ_i V_i Σ_k |u_native[i,k] − u_ref[i,k]| / s_k`, with scales `s=1` for
scalar Burgers, `s=(1,1,1)` for Euler 1D and `s=(1,1,1,1)` for Euler 2D in
the nondimensional test cases. The checker may accept other positive
explicit scales if they are pinned and audited. Also report the maximum
cell/component error and enclosure width. The frozen public fixtures use
weighted absolute error limit `2^-26`, maximum absolute component error
`2^-22` and maximum component enclosure width `2^-24`, for each saved
Euler stage and each blend/output slot, including every prefix. The bounds
are finite and include the actual represented binary64 word. No assumption
of contractive MUSCL or WENO is made.

Audit `ρ ≥ 2^-24`, `p ≥ 2^-24`, positive geometry, finite native words and
real inclusion in each required stage input, every used trace and
quadrature point, intermediate thermodynamic operation and blend output.
At a valid fallback trace, record where the original candidate refused and
verify the final trace used by the flux. Audit the unselected raw candidate
only as far as the existing branch requires for an admissibility decision.
Its rejected pressure or density does not have to meet the margin of the
selected state. Audit the nonnegative square-root
argument and nonzero division denominators in the interval computation,
Rusanov normal area scaling and the actual directional per-cell rate and
SSPRK stage guard. Reuse `E1.Interval` primitives, `EulerInterval` margins
and square-root enclosure, and `SharedIntervalLimiter`. If the existing
function needs to be generalized, prove equality of the old entry point
before adopting it. A branch straddled by the interval must be covered by
proved branch enclosures or cause a stable refusal. In particular Euler
WENO’s admissibility fallback compares the actual used point state or a
checked hull. A positivity result for the full high-order update is claimed
through a BLK-HO theorem only where the corresponding reconstruction,
subcell partition and CFL hypotheses are actually checked. A direct positive
interval enclosure of a saved state is a separate admissibility witness.

The accepted reference evaluates shared exact FE on the same initial real
embedding of the binary64 inputs and on the saved timestep words, then
composes the shared exact SSPRK3. The native trace consists of exactly
captured accepted output rows with input, output, step number and `dt`
words. Where a stage is regenerated rather than captured, bind the native
pure tableau to the real driver, compare the recomputed output bitwise,
and record its exact method/geometry and guard identity. Check the stage
sequence `1,2,4` for Euler callbacks and all five instruction outputs. The
proof follows across all prefixes, including the recorded start, and does
not require the two arithmetic profiles to choose the same adaptive steps.
The priority is the fixed-to-final-time native scheduler. Verify that the
whole native run reaches the requested target and record the precise sum of
saved words, including any rounding difference from the nominal target.
No continuum PDE accuracy, machine positivity beyond audited states, or
machine entropy inequality follows from this trajectory certificate.

The shadow uses directed dyadic rounding, with positive branch tests and
checked denominators. Use p=160 initial and p=320 retry for first order and
MUSCL. Use p=1024 initial and p=1536 retry for WENO. The retry is a new
certificate over the same trace and parameters, only after an inconclusive
width/branch result. The first successful supported precision is recorded.
A third precision or relaxed budget requires an independent amendment.
Record work and width at each resolution. Refuse on unfinished output or
mismatch in count, stage, mesh, method, parameters, trace words or running
binary digest. Keep FP3 and HO64 records and native selectors independent
and require the installed binary provenance to match the exact scientific
revision and replay artifacts. Workstream 5 will qualify actual distribution.

## MD64-E-ENT, exact physical Euler entropy in 1D and 2D

For `γ > 1`, admissible `ρ,p > 0`, use the convex sign and normalization
`η(U) = −ρ(log p − γ log ρ)` and directional entropy flux
`q_n(U) = η(U) v·n`. This is the physical mathematical entropy up to a
positive factor. Show convexity as a function of conserved variables. Set
`I = E − |m|²/(2ρ)`. Express `η` as the perspective of `−log` evaluated at
`I/ρ`, plus `(γ−1)ρ log ρ − ρ log(γ−1)`. Prove the perspective inequality
with density-weighted coefficients, using concavity of `I` on positive
`ρ`, the monotonicity of `−log` and convexity of `ρ log ρ`. Reuse the
accepted Euler domain convexity and log facts or prove a shared dimension
independent lemma. Use the existing pressure and physical flux refinement
for the executable 1D and 2D profile.

At each oriented unit-normal face, put `a > 0` equal to the selected
Rusanov speed and define

`B(L,R;n) = (L+R)/2 − (F_n(R)−F_n(L))/(2a)`.

Assume `B` is admissible and satisfies the two-state inequality
`η(B) ≤ (η(L)+η(R))/2 − (q_n(R)−q_n(L))/(2a)`. This is an independently
checkable sufficient hypothesis. The maximum endpoint characteristic speed
alone is not asserted to prove it for all data. Show nonvacuity on
nonconstant density contacts of constant velocity and pressure. There
`B` is the convex mixture of the two density states with coefficients
`(1 ± (v·n)/a)/2`, since the physical flux difference equals `(v·n)(R−L)`.
The contact face condition follows from convexity. A constant-state control
is an equality case.

For each cell assume `dt ≥ 0`, `V_i > 0` and
`dt/V_i Σ_f |A_f| a_f ≤ 1`. Express first-order FE as the convex combination
of the cell mean and its incident `B` states with weights
`dt |A_f| a_f / V_i`. Prove the local entropy balance with outward numerical
entropy flux `Q_n = (q_n(L)+q_n(R))/2 − (a_f/2)(η(R)−η(L))` and the global
balance by periodic cancellation. The zero sum of a cell’s oriented area
vectors cancels its own physical entropy flux. The argument applies to the
1D periodic and 2D Cartesian first-order Rusanov routes. Compose the local
and global bounds through SSPRK3 if the same face and cell hypotheses hold
at all actual Euler inputs. Show conservation of each conserved component.

For high order the binary64 qualification above covers the discrete
trajectory with admissibility witnesses. A physical entropy extension
requires the pair/partition hypotheses on used quadrature states plus a
quantified allowance for reconstructing entropy from cell averages. The
cell-mean entropy need not dominate the reconstruction’s entropy average.
A higher-order physical entropy result may be attached only where a proved
allowance bounds this reconstruction defect. No such result is required for
closing the nine specified native trajectory certifications.

## MD64-RUN, acceptance checks and evidence

1. Run each of the nine actual `fv1d`/`fv2d` routes with a nonconstant
   periodic fixture through the fixed target `T=1/256`. Use 8 cells in 1D
   and `8×8` cells in 2D, planning CFL `1/64` and stage cap `1/2`. Record at
   least two accepted prefixes. Use `ε=2^-20` for WENO. Burgers uses a smooth
   initial wave `3/4 + sin(2π(x+2y))/16`. Euler uses `ρ=1+sin(2πx)/16` in
   1D or `ρ=1+sin(2π(x+2y))/16` in 2D, `p=1`, velocity `1/2` or `(1/2,1/4)`
   and the native value of `7/5` for `γ`. Use five-point Gauss initial
   averages in 1D and the tensor product of that rule in 2D. The certificate
   compares the exact embeddings of the resulting captured words. Verify genuine nonconstant evolution and a used
   high-order FE action distinct from first order for each MUSCL/WENO route.
2. Exercise uniform equality, density contact, a two-state discontinuity
   (`ρ,p` both `1` on one half and `1/2` on the other with zero velocity),
   and near-admissible Euler inputs. A uniform zero-velocity fixture with
   density and pressure `2^-20` exercises positive margins, while pressure
   or density `2^-25` exercises refusal. Distinguish real and machine
   admissibility guards. Negative checks include a bad stage rate,
   ambiguous thermodynamic branch, zero denominator, nonfinite word, wrong
   method/geometry/pin and a changed native trace or too-small budget.
   Include one late-stage refusal and an incomplete-run record rejection.
   For exact entropy test a nonconstant density contact satisfying the
   face condition, a constant equality and a face or stage-CFL hypothesis
   failure. For scalar 2D test an accepted nonconstant candidate and a
   synthetic transfer causing negative production or excess time remainder.
3. An independent Python oracle decodes the words, rebuilds oriented
   periodic faces and the reconstruction and checks conserved totals and
   each checked prefix. Use exact `Fraction` for small algebraic controls
   and directed high-precision interval or rigorous bracketing for Euler
   square roots and Cartesian Gaussian nodes. The oracle reports
   inconclusive if its own bracket cannot decide a comparison. The first
   bounds use 160 or 320 bits with one deterministic retry at double that
   precision. Replay a positive and negative case of each qualification
   family from the built native package. Compare mass, each momentum and
   energy for Euler and signed numerical diagnostics separately.
4. Measure cost and certified width on the fixed native fixtures. For
   empirical spatial convergence of each of the nine paths, use `n=8,16,32`
   at a common final time `1/32` with the smooth profiles in check 1. Use
   conserved cell averages for reference. Density waves advect with the
   chosen constant velocity. For Burgers use the pre-shock characteristic
   root along `x+2y` and verify the bracket and the time of smoothness.
   Both the native initial data and the empirical reference concern cell
   averages. Bound or independently converge the reference quadrature so
   its error is below 1% of the finest reported spatial difference.
   Compare time refinements at each fixed grid using successively halved
   planning CFLs and the same target. Record actual saved steps and require
   distinct native step counts for the two time levels used in the test.
   Interpret a spatial slope only where their difference is at most 5% of
   the finest run’s spatial error. Start from CFL
   `1/8`, refine at least twice and at most six times. Report any unresolved
   spatial rate as such while retaining the final-time measurements. This
   empirical test carries no Lean claim of PDE convergence.
5. Replay previously accepted graded, deformed/sheared and indexed meshes,
   and verify all historical FP3, HO64 and BLK-HO source/type and replay
   promises. Test the selectors’ unsupported geometry/refusal paths.
   Preserve the old sample cases’ arithmetic order, manifests and CSV bytes
   when no new certificate is selected. Record new qualifier output
   alongside the existing path without rewriting an older certificate.
6. Run independent comparators for the new theorem bindings and every
   affected frozen scope, plus exact hosted native, documentation and full
   Integration CI. Bind artifacts to the compiled hash, merge candidate,
   toolchain and cases. Obtain an independent cumulative **ACCEPT** on the
   exact B/H/T covering A through D after all applicable checks are green.

The implementation is staged as A Cartesian Burgers and C5 extension,
B Euler 1D, C Euler 2D and physical entropy, D native diagnostics, reference
oracles, convergence and regressions. Integrate the four stages together
after independent acceptance. Mesh motion and 3D remain future contracts.

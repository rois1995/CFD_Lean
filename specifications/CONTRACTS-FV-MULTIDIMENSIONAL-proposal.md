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
integrator. The interval shadow changes the scalar and state representation while calling the same profile. A relational wrapper can
change the layout or share evaluated values only with an equality preserving
the arithmetic and stage structure. An implementation of an operation
outside its existing shared block must be named and independently approved
as a no-copy exception before any work on it starts. This contract requests
no such exception. Bind real, interval and native use at the level where
the existing code selects the profile.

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

## Executable crosswalk and pins

The checked route uses the ordinary shared Rusanov profile. Euler routes
with `invariant_domain` are excluded from MD64 certification and retain
their current scope. Witness names here are implementation obligations and
may specialize a shared theorem.

| Native route | Existing entry point | New binding and equality evidence |
| --- | --- | --- |
| Burgers 2D first order | `FV2Driver.burgersPhysics` with the first-order `mode` through `Periodic2D.step` | `burgersCartesianForward` first-order profile and `burgersCartesian_firstOrder_eq_native` |
| Burgers 2D van Leer MUSCL | `FV2Driver.directionalBurgersPhysics` using `Reconstruction2D.directional`, `periodicScalarPhysics` and `Periodic2D.step` | `burgersCartesianForward` directional profile and `burgersCartesian_muscl_eq_native` |
| Burgers 2D WENO | `FV2Main.periodicWenoPhysics` with `Periodic2D.burgersTransfer`, `CartesianWeno.faceSamples`, `integrate` and `Fixed2D.advanceFromTransfers` | `burgersCartesianForward` WENO profile, `burgersCartesian_weno_eq_native` and prepared-versus-direct identity |
| Euler 1D first order | `FV1DDriver.eulerPhysics` with `firstOrder` and `.fv1d` arithmetic in the implicit uniform mesh | `eulerLineForward` first-order profile and `eulerLine_firstOrder_eq_native` using `eulerForwardEuler_eqGeneric` |
| Euler 1D van Leer MUSCL | `FV1DDriver.eulerPhysics` with `.muscl .vanLeer`, `EulerCompatibility.eulerMUSCLProfile` and the existing admissibility trace selection | `eulerLineForward` MUSCL profile and `eulerLine_muscl_eq_native` preserving component operations and fallback |
| Euler 1D WENO-JS5 | `FV1DDriver.eulerPhysics` with `.weno`, `EulerCompatibility.eulerProfileStep` and uniform `GradedWeno` | `eulerLineForward` WENO profile and `eulerLine_weno_eq_native` preserving ordered arithmetic, endpoints and fallback |
| Euler 2D first order | `FV2Main.eulerCellModel`, `eulerPhysics` with `reconstruction = none`, empty exterior and zero shear | `eulerCartesianForward` first-order profile and `eulerCartesian_firstOrder_eq_native` with component round trips |
| Euler 2D van Leer MUSCL | `FV2Main.eulerPhysics` with `Reconstruction2D.directional`, existing Euler component lift and fallback | `eulerCartesianForward` MUSCL profile and `eulerCartesian_muscl_eq_native` for the used traces and ordered scatter |
| Euler 2D WENO | `FV2Main.periodicWenoPhysics` with `eulerCellModel`, four conserved components, Rusanov, `faceSamples` and `integrate` | `eulerCartesianForward` WENO profile, `eulerCartesian_weno_eq_native` and prepared-versus-direct identity |

Use the existing state pack and unpack where available and prove their
component order. `FV2Main.eulerCellModel`, `eulerPhysics`,
`periodicWenoPhysics` and `FV2Driver.periodicScalarPhysics` are private today. If a delegate must be exported,
keep its old wrapper, test exact old and new FE states and preserve the
prepared rate and transfer reuse. Prove SSP result equality through
`FV1DDriver.observedStep`, `evolveWithLegacyPreparation` and the shared
state observer for both direct and prepared paths. Compare native results
and ordered trace word records, including the observed endpoint, on the
same saved words and cases. Retain `FV2Main.wenoOfNat` and its `@[csimp]`
`cachedWenoOfNat` table of 81 binary64 values and repeat its equality check.
Maintain or explicitly amend the qualification record when the executable
digest changes.

Keep the historical `evidence/raw-types.json` rows for C5, FP3, HO64,
E1E/U3-E1E/E1E-shared and BLK-HO. The audit must compare old rows byte for
byte and append the MD64 bindings. Preserve the source and build pins
named in their result maps and prior reviews, including
`EulerInterval.lean`, `EulerIntervalTrajectory.lean`, `FVMain.lean`,
`FV1DUnifiedDriver.lean`, `FV2Main.lean` and `CartesianWeno.lean` as scoped at
the historical accepted revisions. Current-source extractions must show
old-path equality and preserve legacy CSV bytes. A change to a frozen
definition, trusted statement, raw type, scientific claim or declared
precision requires an independent amendment before that edit. Existing
frozen revision pins keep their original references. Add source, statement,
proof and comparator bindings for all new results to the audit.

E1E remains the existing p80 first-order Euler 1D interval certificate with
`EulerIntervalTrajectory.eulerPrecision = 80`, the accepted scope and report
key `euler_interval_trajectory_certification` in `FVMain.lean`, and
`checkSharedEuler_sound` and its archived pins. MD64 reuses proved Euler
arithmetic and stage relations as applicable. Its p160/p320 Euler 1D
first-order witness is an additional method-scoped record. It keeps the E1E
certificate, selector, precision and output unchanged. The FP3 and HO64
schemas and proof scopes stay fixed.

## Claims and hypotheses

### MD64-B, Cartesian Burgers and the scalar entropy criterion

Certify nine profiles in this workstream. In Cartesian Burgers certify first
order, directional MUSCL with van Leer and Cartesian WENO with SSPRK3. Use
the zero-shear periodic Rusanov routes of `fv2d` on the existing `n×n` grid.
The MD64 WENO checker refuses a periodic axis with fewer than five cells.
The existing unqualified native routes keep their supported size range.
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

### MD64-E1 and MD64-E2, Euler binary64 trajectories

Certify Rusanov with first order, directional/componentwise van Leer MUSCL
and the route's WENO with SSPRK3 in the periodic uniform `fv1d` path and in
the zero-shear Cartesian `fv2d` path. Use plain Euler with no
`invariant_domain` in the input. The 1D ordering is density, momentum,
energy. The 2D ordering is density, x and y momenta, energy. The 1D WENO
is WENO-JS5. The 2D `weno-js5` selector combines the normal
`GradedWeno.edge` with transverse CWENO. Its four polynomials use positive
ideal weights `(1/2,1/6,1/6,1/6)`, minimum-denominator normalization,
and the zero-mean basis constants `1/12` and `1/80`. Each inadmissible
side falls back to the cell mean at all quadrature nodes of that side. Use existing
Euler kinds and their component projections. Record `γ` and all geometric
and case parameters from their saved binary64 words. The real reference
uses the exact embedding of those physical parameters, per-cell measures
and oriented face areas. For the certified unscaled square fixtures check
`q=1/n`, each axial face length `q` and every volume `q²` exactly from their
words. In 1D check exact `dx=1/n`. Refuse MD64 qualification if these
identities fail. This admits the specified power-of-two grids and keeps the
abstract entropy proof available for distinct-scale rectangles. Prove the
comparison with exact `γ > 1`, including
when `7/5` is represented by a nearby word. The real SSPRK3 coefficients
are exact rationals. The Cartesian reconstruction and quadrature comparison
uses the exact reference abscissae `(−√(3/5)/2, 0, √(3/5)/2)` and weights
`(5/18,4/9,5/18)`. The native replay uses the table words and order of
operations actually consumed by the prepared profile, and the interval
reference encloses the exact quadrature constants separately.

For exact weighted state error use
`Σ_i V_i Σ_k |u_native[i,k] − u_ref[i,k]| / s_k`, with scales `s=1` for
scalar Burgers, `s=(1,1,1)` for Euler 1D and `s=(1,1,1,1)` for Euler 2D in
the nondimensional test cases. The same three absolute budgets below apply to
Burgers and both Euler dimensions. The checker may accept other positive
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
SSPRK stage guard. In 1D the native CFL is `ν₁=dt max_f a_f / dx`.
The local sum `(dt/dx)(a_left+a_right) ≤ 2ν₁`, so `ν₁≤1/2` suffices
for the Euler bound 1. In 2D the shared rate is
`r_i=(Σ_f |A_f| a_f)/(2V_i)` and the native CFL is `ν₂=dt max_i r_i`.
Plain Burgers returns `q max_i r_i` with run scale `q`. WENO and Euler
use `max_i r_i` with run scale one. WENO takes the maximum of the pointwise
rates on the used quadrature states at each face. The Euler theorem cell
bound 1 corresponds to `ν₂≤1/2`. First-order Burgers fallback bound
`1/3` corresponds to `ν₂≤1/6` for the first-order rates. The checker rechecks
its exact `ν≤1/2` and each required theorem CFL without the driver's
floating `1+1e-12` tolerance. Reuse `E1.Interval` primitives, `EulerInterval` margins
and square-root enclosure, and `SharedIntervalLimiter`. If the existing
function needs to be generalized, prove equality of the old entry point
before adopting it. A branch straddled by the interval must be covered by
proved branch enclosures or cause a stable refusal. The MD64 Euler WENO
side-fallback decision refuses with `ambiguous-admissibility` when the
sign of a required raw density or pressure cannot be established. This
check precedes the qualification margin checks. On a certified branch,
compare the actual used point state to the real shadow, including a cell
mean if both ordinary evaluations take the fallback. The qualification for plain routes provides direct positive interval
enclosures of the saved states and the trace and rate hypotheses listed
here. The hypothesis table records which BLK-HO premises these audits
witness. A proof via the BLK-HO reconstructed update requires the subcell
partition, reconstructed CFL and the other premises of that theorem.

The accepted reference evaluates shared exact FE on the same initial real
embedding of the binary64 inputs and on the saved timestep words, then
composes the shared exact SSPRK3. The native trace consists of exactly
captured accepted output rows with input, output, step number and `dt`
words. Where a stage is regenerated rather than captured, bind the native
pure tableau to the real driver, compare the recomputed output bitwise,
and record its exact method/geometry and guard identity. The driver labels
FE visits 1, 2 and 3. Their shared SSPRK3 input registers are 0, 1 and 3,
and corresponding produced slots are 1, 2 and 4. Every record identifies
the visit ordinal and produced slot when relevant. Compare all five
instruction outputs, including both blends. The proof follows across all prefixes, including the recorded start, and does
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

### MD64-E-ENT, exact physical Euler entropy in 1D and 2D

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

## Acceptance checks

### MD64-RUN, native evidence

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
2. Run the fixed controls below. Use the same geometry, pressure-to-state
   conversion, epsilon, sign conventions, start schedule and target as in
   check 1 unless a row specifies a different exact stage or parameter.
   A deliberately altered trace is a checker control on a previously
   successful native run. Verify that every refusal suppresses issuance.

   | Fixture | Explicit route | Expected result |
   | --- | --- | --- |
   | Uniform Burgers `u=3/4` and Euler `ρ=p=1`, velocity zero | First-order periodic 1D Euler and first-order Cartesian 2D Burgers and Euler | Exact update equals input, zero change of periodic sums and exact entropy equality. The native trajectory certificate succeeds within its bounds. |
   | Exact nonconstant contact from the captured density words, with exact velocity, pressure one and decoded γ | Exact-real first-order Euler 1D and 2D | Construct the conserved state from those exact primitive data. Prove the contact face conditions through all applicable FE inputs, conservation and strict total physical entropy decay for the fixture. The assertion is about this exact contact initialization. |
   | The same smooth primitive contact sampled and converted by the ordinary binary64 driver | Plain native first-order Euler 1D and 2D | Certificate succeeds for the exact embedding of all the captured conserved words. Pressure and velocity of the embedded values may vary because of rounding. This trajectory is not assumed to be the exact contact of the preceding row. |
   | Left half `ρ=p=1`, right half `ρ=p=1/2`, zero velocity | Plain first-order Euler 1D and 2D, cut at `x=1/2` | Native completion, certificate accepted and conserved-component discrepancies with respect to the independent Rusanov oracle within the reported discrete bounds. |
   | Uniform `ρ=p=2^-20`, zero velocity, and respective variants `ρ=2^-25` or `p=2^-25` with other margin unchanged | Plain first-order Euler 1D and 2D | Positive case succeeds. The two variants fail qualification with `density-margin` and `pressure-margin`, respectively. Compare ordinary native admission with qualification admission. |
   | Euler WENO candidate with interval `ρ∈[2^-25,2^-23]` and pressure bounded away from zero | Cartesian Euler WENO qualification margin control | The ordinary branch is admissible throughout this interval. Direct qualification refuses `density-margin` since the interval does not establish `ρ≥2^-24`. |
   | Supply three raw Euler WENO side points with zero velocity and energy `1/(γ−1)`. The density is one at the outer points and zero at the middle native point. The middle shadow density interval is `[−2^-25,2^-25]`. The owning cell mean is strictly admissible. Use `γ=2`. | Cartesian Euler WENO side-selection control through the existing predicate and face fallback | The ordinary native predicate rejects the middle raw point and the side takes the cell mean at all nodes. The interval decision refuses `ambiguous-admissibility` on the mixed-sign density before dividing by density or evaluating a margin. If the private selection needs an entry point for this control, extract and prove equality of the existing selection, preserving the production wrapper. |
   | `ε=0`, nonfinite binary64 input, and valid trace with all error and width budgets `2^-100` | WENO regularization guard, first-order Cartesian Burgers decode, and the nonconstant Euler 1D WENO trace | Reject `invalid-regularization`, `nonfinite-word` and `budget-exceeded`, respectively. |
   | Positive 1D Euler candidate replayed with Cartesian geometry, mismatched model/method or re-bound binary digest | MD64 record verifier | Refuse the altered field with `scope-mismatch` or `unqualified-executable`. |
   | Alter a captured output word at prefix 2, produced FE slot 4; omit the last row of a completed trace | Plain Euler 1D SSPRK3 verifier with typed slot records and final trace checker | Refuse `stage-word-mismatch` at prefix 2/slot 4 and `incomplete-run` for the truncated run. If native capture publishes only step outputs, exercise the first mutation against the verifier's explicit regenerated stage record. |
   | Set the saved `dt` so the observed stage-3 rate necessarily violates cap `1/2`, holding that stage state fixed as a guard input | Cartesian Euler first-order stage-rate control | Refuse `cfl` even when the remaining state and flux inputs are admissible. |
   | C5 eight-cell positive vector `[1,5/4,3/2,7/4,3/2,5/4,1,3/4]` repeated along the other axis, `dt=q/(16·max|u|)` and `ε=2^-20` | Shared checked Cartesian van Leer MUSCL and WENO FE | Both keep the high-order candidate. Volume-weighted mass is conserved and entropy is bounded. Both accepted successors differ from first order. |
   | C5 symmetric negative bump `u_i = 1−4[x_i(1−x_i)]³`, `x_i=(2i+1)/16`, repeated rows on `8×8`, `dt=q/(16·max|u|)` | Shared checked Cartesian WENO FE | Unguarded entropy increases and the selected transfer falls back to first order. The area-weighted first-order bound still holds, with mass conserved and entropy decreased. This row uses the previously accepted 1D WENO fallback inputs with a constant transverse profile. |
   | Positive `dx=1/2`, `dy=1/3` on `2×3`, `u(x,y)=(1+x+2y)/8`, `dt=1/64` | Exact Cartesian first-order Burgers incidence fixture | Two distinct faces link neighboring cells along the two-cell axis. The sum contains all 12 oriented faces and both axis scalings. Verify the exact identity, periodic cancellation and first-order CFL. |
   | Euler contact `ρ_L=1`, `ρ_R=2`, `p=1`, `v·n=1`, `γ=7/5`, with synthetic `a=1/2` | Exact Euler face inequality, in both dimensions | The bar density is `1/2` and is strictly admissible. The face inequality fails, independently of any timestep gate. |
   | Uniform `ρ=1`, `p=1/2`, zero velocity, `γ=2`, `dt=1/2` and `dx=1/2` in 1D or `q=1/2` in 2D | Exact first-order Euler with genuine unit speed | The face inequality is an equality and the separate cell CFL fails. |

   Prove the exact constant-transverse reduction for the Cartesian MUSCL
   and WENO controls. At an x-normal face of a row-repeated state, the
   transverse stencil is constant, its CWENO polynomial vanishes for
   positive epsilon, and the weighted sum of the three exact Gaussian
   transfers equals the normal one-dimensional transfer times the face
   length. At y-normal faces the state and reconstructed transfer are
   invariant under row translation, so the two y-face contributions cancel
   in each cell. The transverse quadrature might vary along x inside a
   y-normal face. The cancellation uses equal translated transfers without
   requiring their point values to be constant. Consequently the 2D
   candidate and first-order successors in these fixtures reduce to the
   corresponding 1D rational actions, with energy differences scaled by
   the transverse measure. Use that proved reduction before evaluating the
   rational guards and mass/energy changes. Do not substitute rational
   approximations for Gaussian nodes in an exact control.

   The contact family is decided by the Lean contact theorem and checked
   independently with rigorous bounds on `log`. Use range reduction
   `x=2^k y`, `1≤y<2`, and the positive atanh series
   `log y=2 Σ_{j≥0} z^(2j+1)/(2j+1)` with `z=(y−1)/(y+1)`. For `m`
   terms, bound the remainder by `2 z^(2m+1)/((2m+1)(1−z²))`, using the
   same series at `z=1/3` to bound `log 2`. The synthetic strict failure also
   follows from `log 2>0` and the two distinct density weights.
3. An independent Python oracle decodes the words, rebuilds oriented
   periodic faces and the reconstruction and checks conserved totals and
   each checked prefix. Use exact `Fraction` for small algebraic controls
   and directed high-precision interval or rigorous bracketing for Euler
   square roots and Cartesian Gaussian nodes. The oracle reports
   inconclusive if its own bracket cannot decide a comparison. The fixed
   independent working precision is 160 bits for first order and MUSCL,
   with one deterministic retry at 320 bits. Use 1024 bits for WENO,
   with one retry at 2048 bits. An unresolved comparison after the retry
   fails the control. Use interval bracketing for WENO prefixes even in
   scalar Burgers. Exact rational arithmetic is for bounded small algebraic
   fixtures. Replay a positive and negative case of each qualification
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
   Record the exact sum of saved timestep words in every run.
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
   toolchain and cases. Publish a hypothesis table listing each certified
   route, its mesh and qualification geometry, reconstruction/limiter,
   arithmetic and budgets, periodic closure, stage rate, thermodynamic
   guards, entropy scope and evidence. Obtain an independent cumulative
   **ACCEPT** on the exact B/H/T covering A through D and all five result
   IDs after all applicable checks are green.

The implementation is staged as A Cartesian Burgers and C5 extension,
B Euler 1D, C Euler 2D and physical entropy, D native diagnostics, reference
oracles, convergence and regressions. Integrate the four stages together
after independent acceptance. Mesh motion and 3D remain future contracts.

# F9 · Experimental protocol proposed for freeze

Use Linux x86-64 SSE2, binary64 drivers and the production build. Use a
fresh directory outside the checkout for each installed invocation. Bind the
case, effective geometry, binary and replay receipt before comparing cases.
Use the verifier precision ladder 160, 320, 640, 1024 bits in this order.
Recompute a failed enclosure at the next precision from the original
decoded words. An unresolved interval at 1024 bits is inconclusive.
A proved violation, invalid configuration and expired resource budget
are separate outcomes. No precision change may alter solver arithmetic.

## State, entropy and acceptance

Use the decodable gas constant and the existing Euler entropy
`physicalEulerEntropy`, with mathematical entropy convex on the strict
admissible domain. Use volume-weighted sums, owner-to-neighbor orientation
and positive outward boundary transfer. For every update check positive
density and pressure. Cell and quadrature hypotheses use strict positive
lower interval endpoints. For balance use the exact signed cancellation
identity and outward-rounded bounds on the observed binary64 defects.
For native/reference face transfer comparison use the F7/F8 scaled norm
and existing `2^-40` scaled tolerance on the overlapping routes. A
well-conditioned smooth new route uses the same tolerance for the
recomputed stage transfer. Outside the fixed tolerance the numerical
comparison fails, with no reinterpretation as an entropy proof.

Use the F8 entropy variables and potential evaluated on stage means for
the mean budget, and report the nodal budget separately. Define for an FE
visit `H = sum V eta(U)`, `B = sum_boundary (v_owner . F - psi_owner)`,
and `D = sum_internal (psi_neighbor - psi_owner - (v_neighbor-v_owner) . F)`,
using the actually applied integrated transfer.
For the local mean-entropy ledger and blend check, define one oriented
interior entropy transfer
`G_f = ((v_left+v_right)/2).F_f - (psi_left+psi_right)/2`.
On a boundary use `G_f = v_owner.F_f - psi_owner`. Here `v` and
`psi` are evaluated on stage means, and `F_f` is the actual
integrated component transfer for the corresponding low-order or
candidate update. With opposite incidence signs on an interior face,
the domain sum of these local entropy transfers is exactly `B`.
Each area and time weight
appears once. By closure and the update, `H_new - H + dt B = R - dt D`,
where `R` is the volume-weighted Bregman remainder for that visit. The
identity uses strict admissibility and geometry; `D >= 0` is a separate
condition and cannot be inferred from a trace-pair check. When no sign
has been proved, retain the signed value in the bound. Compose FE visits
with their Shu–Osher weights and the convex entropy gaps of affine
combinations. Report exact-real identities, verified inequalities and
floating-point observations under separate statuses.

## EPO sample rule and mean budget

Use the raw conserved sample group before any legacy fallback, including
the side-wide Cartesian WENO replacement. The blend's high-order
candidate also uses the raw group. A legacy fallback run retains its own
dispatch and is a comparison case, with no transfer of the EPO proof.
Reject nonfinite samples. In the admissible-domain check require a
feasible strict mean and find a common factor about that mean before
using samples in a transfer.

| Dimension and method | Locations and normalized cell weights |
| --- | --- |
| 1D MUSCL | Endpoints of the cell with weights 1/2, 1/2. |
| 1D WENO | Endpoints and center with weights 1/6, 2/3, 1/6. Before correction the center is `(6*m-left-right)/4`, the value fixed by mean reproduction. |
| 2D MUSCL | The midpoints of the four oriented sides, each with weight 1/4. The two line means together reproduce the cell mean with direction weights 1/2 each. |
| 2D WENO | For each direction use three transverse Gauss nodes at reference coordinates `-sqrt(3/5)/2, 0, sqrt(3/5)/2`, with weights 5/18, 4/9, 5/18. Along each such line use the 1D WENO Lobatto triplet, with center derived using that line mean. Multiply the transverse and line weights by 1/2 for the direction. At each face sample evaluate its actual patch data at its point and time. |

Use the accepted BLK-HO constructions `PeriodicSamples`,
`CartesianSamples` and `lobattoMiddle`. In a graded line, use physical
cell edges and centroid with the same normalized local weights and prove
the width-dependent stencil moments. On an admissible affine chart
transport the coordinates and use the exact Jacobian separately in the
volume and face measures. For a different geometry, the same method is
available only with proved moments and nonnegative weights. Validate
mean reproduction before assigning the weights to the actual emitted
samples. A derived Lobatto center is a quadrature value, with no claim
that legacy WENO endpoint values define a unique continuum polynomial.
For the 1D polynomial receipt construct the degree-at-most-two interpolant
through the triplet on reference coordinates -1/2, 0, 1/2. Verify its
cell mean and both realized faces, including after correction. Use the
analogous affine interpolation for MUSCL.

Use the actual subcell guard
`dt * sum_{occ at j}(multiplier_occ * rate_occ) <= V * omega_j`,
with positive weights for the used samples, oriented area in the rates,
and auxiliary occurrences included. For a unit-normal 1D endpoint
with two Rusanov split contributions bounded by alpha/2 each, this
is `dt*alpha/dx <= omega_end`, with omega_end 1/2 or 1/6.
For each oriented direction in 2D it is the line guard with the allocated
direction weight 1/2 and the transverse factor on both volume and
transfer sides. Use the full subcell formula on a sheared chart or
whenever the rates differ. The smallest endpoint sample weight on
the 2D WENO rule is 5/216. The nominal planner CFL is provisional
and the actual subcell condition overrides it before considering
an accepted forward stage. At direct laws check the contribution
with a valid one-sided witness or verify the actual updated mean,
explicitly as checked-stage evidence without that subcell theorem.

For the EPO weak budget in the two-state path use its sample entropy
flux `Qhat(L,R;A,a) = (q(L;A)+q(R;A)-a*(eta(R)-eta(L)))/2`,
where `A` is the oriented area and `a` is the actual area-weighted
coefficient. Integrate exactly the same quadrature occurrences as
for the physical Rusanov transfer. Use EPO (3.10)–(3.11) in 1D
and (8.19)–(8.20) in 2D with the proved subcell hypotheses, including
the applicable speed and CFL condition. This is a separate entropy
flux from the mean-level `G_f` used for the blend and boundary sum `B`.
At the boundary integrate `Qhat` for a compatible exterior-state
realization. At a direct law substitute the mean-based signed
physical-transfer contribution already used by the F8 ledger,
and certify the weak **mean inequality by a direct check** for
the affected cell. Do not extend EPO's two-state proof to those
cells. At all interior faces the EPO entropy flux still cancels
by sharing one oriented value between owner and neighbor.

Let `A_i = sum_j omega_j eta(U_ij)` of the selected admissible old
samples. Fix the new mean's target before checking it:
`B_i = A_i - dt/V_i sum_f epsilon_if Qhat_f + C_i`.
Here the direct contribution replaces only that occurrence of
`Qhat_f`. The two-state theorem has `C_i=0`; at direct laws the
required F9 profile also sets the explicitly declared allowance
`C_i=0`, and the comparator can refuse the mean. Do not derive
a positive allowance from the candidate mean or from its residual.
A future relaxed direct-budget selection needs an amended contract
and a case-bound allowance frozen in advance. Accumulate the signed
direct-law transfers and checked allowance separately. Report
`R`, `D` and any positive measured entropy defect from the F8
ledger separately, with no promotion to a two-state proof.
An excessive requested dt cannot qualify through a direct-law
entropy diagnostic. Its failed CFL or direct admissibility check
retains its own refusal status.

**Weak-budget refusal witness.** Use eight uniform bounded cells on
[0,1], gamma 3/2, rho 1, velocity 1/4 and pressure 1, all samples constant
including their one-sided closure. Prescribe the identical state on the
left far field and a subsonic outlet on the right with pressure 9/8.
Use one FE visit with dt 1/512 and the EPO zero direct allowance.
All internal faces have equal states. Only the last cell differs
from the constant update, by a nonzero momentum decrement
`(dt/V)*(1/8)`; its mass and energy are unchanged. The actual
mean remains admissible. At that cell the linear entropy term in
the weak budget is exactly the first derivative evaluated at the
old mean, because the altered outward flux enters the momentum
pairing. Strict convexity along that momentum segment makes its
entropy exceed the fixed budget. The direct-law mean check must
refuse before attempting a nodal correction. The independent
oracle checks this inequality on the exact decoded data, separately
from any native arithmetic tolerance. Here the exact updated pressure
is `1+255/1048576` and the target entropy is `-1/4096`.
The inequality `log(1+x)<x` for `x>0` gives a strict entropy
excess greater than `1/1048576`. Use the same case with
outlet pressure 1 as the equality control.

From the actual updated mean `m_i`, a mean-reproducing reconstruction,
and `B_i` fixed before testing candidates, check `eta(m_i) <= B_i`.
For a feasible mean take trial samples `m_i + theta*(U_ij-m_i)`.
Require every node to pass the domain and local coordinate range
constraints, and require the **one weighted entropy sum**
`sum_j omega_j eta(U_ij(theta)) <= B_i`. Do not impose that entropy
bound on individual nodes. Test theta=1 first and preserve the original
arithmetic when it passes. Otherwise maintain an accepted lower endpoint
and bisect at most 24 times, retaining the lower factor. Convexity
and both endpoint constraints justify the feasible interval; an
inconclusive enclosure does not justify moving the accepted endpoint.
Record the deficit `J_i=A_i-eta(mean_i)` before and after the
correction and separate the raw rejected trial.
For the local coordinate oscillation bound use the hull of the mean
and the valid owner-side stencil means, padded each way by the largest
absolute centered second difference on a valid stencil line (using
local width rescaling). Use zero padding if there is no such triple.
This tests nodal range and does not claim updated-mean TVD.
An infeasible mean is refused unless a conservative repair with a
separate accepted witness is supplied.

For blending, build an admissible low-order complete update and the
candidate high transfer. Try all high transfers first. If that trial
fails, start at low order and process oriented faces in the same fixed
index order as scatter. At each face increase its common factor toward
one, retaining a trial only after checking the total candidate update
on all affected cells. After the pass recompute all cells and patch
ledgers in the normal execution order and check again. Do not rely on
an assumed monotone cell budget when trial feasibility is inconclusive.
Use dyadic trials with a 24-trial cap per face, retaining the last
accepted point. Record whether the procedure accepted predominantly
low-order factors. A low-order state must meet the specified weak
budget before it is used as the feasible endpoint. A demonstrated
excess is a refusal unless a separately witnessed conservative
repair is applied.

For a blend require each cell's entropy increment plus its outward
`dt * G / V` at the candidate to be at most that of its accepted
low-order update. Use the actual candidate and low-order boundary
transfers separately so changes in open transport are charged once.
If the difference is interval-inconclusive because the candidate is
identical to low order, use the exact identity only after verifying
the matching transfers, means and clocks. Sum the local comparisons
for the domain guarantee with signed outward accounting. This does
not imply that the low-order open-domain entropy decreases.

## Cases and comparisons

| Suite | Frozen inputs and observations |
| --- | --- |
| Small signed controls | Gamma 1.5, pressure 1, density 1 and 5/4, owner and neighbor normal velocity 1/4. Use dyadic widths and the existing F8 channel, oblique wall and boundary-switch geometries. Use the existing F8 face oracle for all four open branches, plus independent recomputation at distinct owner mean and trace. Keep Euler 1D transverse momentum exactly zero. |
| Smooth moving contact | On a unit line or square, density `1+sin(2*pi*(x-u*t))/8`, pressure 1, velocity `u=1/4`. In 2D take `1+sin(2*pi*(x+y-(u+v)*t))/8` with `u=v=1/4`. Every required 1D and 2D order witness uses exact time-dependent far-field data on both ends in 1D and all four sides in 2D. Periodic runs are additional controls. Integrate the density over each cell analytically to initialize and to form the independent exact average. Use the corresponding conservative momentum and energy and select van Leer for the MUSCL order witness. Use pressure slip walls in the separate tangent-flow control. Check interior and the first two layers next to physical boundaries separately. |
| Existing discontinuous inputs | Use the complete tagged F6 moving-shock fixture and the tagged shock-tube and contact initial states at their original gas constants and physical data. Keep the original tagged controls unchanged; use copies of the input fields for F9. Also use a 64-cell pressure/density jump, left `(rho,u,p)=(1,0,1)`, right `(2^-12,0,2^-12)`, jump at 1/2, gamma 1.5. Expose active factors and refusal reasons. |
| Vortex | Use the frozen F8 vortex centre, strength, gas constant, exact exterior evaluator and ambient exterior policy. Treat refinement and transport as measured. Retain the uniform-state check and the original F8 positive and negative cases. |
| Tagged regressions | Execute the 59 F6, 44 F7 and 54 F8 installed rows at the applicable integration or release level according to R3. Check native-word equality for preserved selections when step, input and binary64 arithmetic agree. |

Four refinements use 16, 32, 64 and 128 cells per sampled direction.
Compare smooth spatial residuals first, directly against the analytic
cell-average derivative, to avoid time error. Use `L1` volume-weighted
density error with normalization by measured region volume. Fit the
slope over the finest three levels when all errors exceed `2^-40`
and none has a failed run. Also run at common time 1/8 with SSPRK3
and halve the chosen time step at fixed mesh until the pair differs
by less than one tenth of the spatial error or two halvings have been
attempted. In the latter case report spatial residual and trajectory
observations separately if time contamination remains. Use trial target
CFL 1/8 and respect any stricter certified rate. The equal-time controls
use powers of two for prescribed dt after rounding the admissible
trial step down. For legacy and explicit schedule substitutions
keep their existing time control and record actual time.

Require one smooth witness per dimension, reconstruction and correction.
Require decreasing resolved finest-three residual errors and an observed
interior slope of at least 1.75 for MUSCL and 3.5 for WENO. On
boundary-adjacent cells require at least 1.5 for MUSCL and 3.0
for WENO, allowing the one-sided closure to lose at most the
explicitly budgeted rate relative to the interior acceptance threshold. These thresholds
discriminate first-order degradation and leave margin below nominal
second and fifth order at these mesh sizes. Also require an effective
transfer different from first order at more than 90 percent of interior
faces on that witness, using all interior faces as the denominator
and the face-comparison tolerance to count a changed transfer. This avoids winning the slope test
with mostly first-order updates. A failure of either predeclared slope or active-transfer criterion
leaves the required witness open. Report the first failing stage. Do not silently relax the threshold. On shock, contact and
vortex cases compare the method and correction data, component budgets
and peak density/pressure margins without imposing a smooth-solution rate.

Per short installed case use a 600-second wall limit and 4096 MiB
memory cap, the scale of the published F8 acceptance controls.
Refinement and replay jobs may use 3600 seconds and 8 GiB per
matrix worker. Report failures caused by limits, and obtain an amendment
before changing them. Geometry study runs above the historic F8 size cap
are separate versioned cases and need their own checked limits and work
allocation. Keep the historical 256-cell cap on the historical path.

## Matrix execution cost

Use short discriminating witnesses on an 8-cell line or an 8 by 8 planar
grid where the construction and stencil permit it. Use one accepted
visit sequence for the short dispatch probes, and run independent
refinement and active-correction suites with their full schedules.
Every admitted selector tuple must appear in real executed receipts.
Several receipts may reuse one run only when its stages or faces
demonstrate all the corresponding branches and option domains. Code
equality, validated parameter independence and arithmetic order are
reviewed before using such reuse. Retain the individual receipt keys.
Use deterministic partitioning of the sorted keys for CI and collect
cost per row, run, replay and report. Report the first failing group.
Pin the final shard count and replay cost bound using a production
pilot before accepting the implemented matrix. Never remove a tuple
or reduce a scientific threshold to meet a queue or budget.

The 61,872 adapter obligations specify conditional obligations and are not an execution
time estimate. The audited baseline has 32 physical selectors across
its two public mesh routes. Product cost estimates must include setup,
stage/quadrature counts and crossover with run grouping. The large
difference between these counts makes scaling F8 wall time by the
ratio alone unsuitable. The independently reviewed proposal should
use the short cases to separate dispatch cost, and the long runs to
measure replay costs. Report any resource ceiling as a blocked
acceptance obligation.

For every EPO versus blend comparison include the C5-style global
fallback on the **same mean entropy functional and signed transfer
budget**. Port only the fallback decision pattern, without reusing the
Burgers entropy theorem on Euler. Report both cases' degradation counts
and high-order transfer activity. Separately report raw and corrected
J, signed interior dissipation, outgoing patch entropy, wall clock,
peak RSS, verification precision, number of cells by effective order and
the first reason for fallback or refusal. Keep numerical values even
when a run is inconclusive.

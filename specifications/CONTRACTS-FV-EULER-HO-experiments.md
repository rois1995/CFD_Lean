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
using the actually applied integrated transfer. Each area and time weight
appears once. By closure and the update, `H_new - H + dt B = R - dt D`,
where `R` is the volume-weighted Bregman remainder for that visit. The
identity uses strict admissibility and geometry; `D >= 0` is a separate
condition and cannot be inferred from a trace-pair check. When no sign
has been proved, retain the signed value in the bound. Compose FE visits
with their Shu–Osher weights and the convex entropy gaps of affine
combinations. Report exact-real identities, verified inequalities and
floating-point observations under separate statuses.

For the local budget, use one entropy transfer for each integrated
interior face, `G = ((v_left+v_right)/2) . F -
(psi_left+psi_right)/2`, with the same area convention as `F`.
Use the owning mean expression from `B` on exterior faces. Inventory
`G` once and use opposite incidence signs on an interior face.
The starting mean-level budget for a proposed stage is the sum of
the old nodal entropy and a signed transfer allowance, with the
volume factor explicit. For a stage certified only by the F8
generalized identity, the allowance includes the independently
enclosed temporal remainder for that cell. If an EPO local theorem
applies, it may supply a stronger allowance under its checked
hypotheses and with the transferred entropy flux identified. In either
case certify the inequality on the actual proposed mean before
testing the reconstructed nodal entropy. In the measured and
certified reports include every term of the allowance, and retain
positive upper bounds, including any positive temporal remainder.

For EPO certify the underlying mean budget first. Given corrected mean
`m`, samples with weighted mean `m` and current entropy target `E`,
search for the largest accepted dyadic trial on the ray
`m + theta (sample - m)` by bracketed trial and verification. Use
`theta = 1` unchanged when admissible, then bisect at most 24 times
from an accepted zero endpoint. Require the candidate to meet the
same positivity, entropy and local oscillation interval obligations at
every used node. For the oscillation control, use each conservative
coordinate separately. In a cell use the hull of the mean and
the valid owner-side stencil means. Pad each end by the largest
absolute centered second difference of that coordinate on an admitted
stencil line, using local affine-exact width rescaling on graded data.
Use zero padding if there is no such triple. Keep external physical
transfer data separate from this stencil. Record the hull, padding and
active constraints. This is a local nodal range bound, with no claim
of updated-mean TVD or of a general order theorem. Label the factor and failed obligations including
a trial that straddles a threshold. The 24-trial cap resolves changes
in a dimensionless factor to at most `2^-24` for a monotone bracket.
The right endpoint is an upper comparison only when monotonicity has
been proved. Reject an infeasible mean for which no conservative repair
has a witness.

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
| Smooth moving contact | On a unit line or square, density `1+sin(2*pi*(x-u*t))/8`, pressure 1, normal speed `u=1/4`, transverse speed zero. Integrate the density over each cell analytically to initialize and to form the independent exact average. Use the corresponding conservative momentum and energy. On a bounded line prescribe the exact exterior field for far-field. In 2D use exact exterior fields on the normal sides and pressure slip walls on the tangent sides. Check interior and the first two layers next to physical boundaries separately. |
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

For the smooth required witness in each dimension and reconstruction,
require decreasing resolved finest-three residual errors and an observed
slope of at least 1.75 for MUSCL and 3.5 for WENO. These thresholds
discriminate first-order degradation and leave margin below nominal
second and fifth order at these mesh sizes. Also require an effective
transfer different from first order at more than 90 percent of interior
faces on that witness, using all interior faces as the denominator
and the face-comparison tolerance to count a changed transfer. This avoids winning the slope test
with mostly first-order updates. Report the boundary-adjacent rates
independently. Any loss on an applicable boundary case requires a
documented first failing stage and justification in the acceptance
report. Do not silently relax the threshold. On shock, contact and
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

The 58,212 keys specify conditional obligations and are not an execution
time estimate. The audited baseline has 32 physical selectors across
its two public mesh routes. Product cost estimates must include setup,
stage/quadrature counts and crossover with run grouping. The large
difference between these counts makes scaling F8 wall time by the
ratio alone unsuitable. The independently reviewed proposal should
use the short cases to separate dispatch cost, and the long runs to
measure replay costs. Report any resource ceiling as a blocked
acceptance obligation.

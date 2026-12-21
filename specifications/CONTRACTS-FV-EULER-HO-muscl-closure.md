# F9 stated amendment to the bounded MUSCL auxiliary average

The proposal was frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The examined implementation is `65795d3e53e41cc528af267bae26943613e5da81`,
tree `1913de84cfed3759b51d7327d659a1f21cf193f3`. The current bounded
auxiliary average extends the first or last two consecutive cell
averages via a linear moment formula. The gradients and physical
boundary law then consume the reconstructed states.

## Discriminating evidence

On the frozen manufactured 2D contact with EPO MUSCL and physical
far-field data, the measured residual at sizes 16, 32, 64 and 128 is
0.0451326310414318, 0.0157443215316315, 0.00674487830459444,
and 0.00315674220724569 in the first two layers. The finest-three
slope is 1.1591616174 against the frozen threshold 1.5. Interior
slope is 1.9047313466 and the finest level changes all interior
transfers from first order. Every radial factor is exactly one and
the applied sample groups equal the raw sample groups on all four
grids. The case and binary identities for all published measurements
remain attached to the original capability. The negative result is
retained. The 16² visit used fv2d SHA-256
`caa88401d3233e1407bdd193b90f535a7808e796fd41286b904a17407d503e8b`.
The 32², 64² and 128² visits used fv2d SHA-256
`84ba05eff89e32c0b7cc7d503aa9370896243bc7d44663f9c5841f51750b4b45`.

The independent smooth-contact scalar diagnostic uses the exact
manufactured cell-average density and the density component of the
Euler Rusanov flux at constant velocity and pressure. It reproduces
the original measured boundary residual to roundoff on all four
grids. Its alternative replaces only the degree-one auxiliary
continuation with the degree-two continuation, which yields
0.0350551793692027, 0.0104635465110931, 0.00299819022591866
and 0.0009271291730669555. The corresponding boundary slope is
1.7482288766. This is diagnostic evidence for a candidate
improvement. The driver requires its own capture, replay, stage
budget checks and measurements with the production implementation.

In the independent review, a degree-two continuation restored the
second-layer rate while the outermost layer remained asymptotically
first order. The first responsible computation in that outermost
layer is the Rusanov boundary flux comparing the exterior exact
point value with the interior trace with O(h²) face discrepancy.
Its contribution to the cell residual has a factor 1/h.
The degree-two diagnostic gives layer-zero, layer-one and
two-layer rates of 1.47, 1.93, 1.69 on 64→128, 1.22, 1.96,
1.51 on 128→256, and 1.11, 1.98, 1.34 on 256→512.
The four frozen grids are a finite-grid acceptance test and supply
no asymptotic boundary order claim. Keep the fine-grid diagnostic
and the 1D phase-shift control as separate observations.

## Required block behavior

For each boundary-adjacent direction with at least three consecutive
positive-volume intervals, construct the adjacent auxiliary average
with the first or last three available intervals, using the existing
`checkedExtensionWeights`. The adjacent auxiliary interval has the
width of the first or last cell respectively. Reproduce the mean of every polynomial of
degree at most two on the auxiliary interval, including on graded
widths. For equal widths the near-left auxiliary formula is
three times the first average minus three times the second average
plus the third average. The near-right formula reverses the cells.
The outgoing reconstruction is still the specified width-aware
MUSCL or geometric Barth–Jespersen path with its existing chosen
limiter. The auxiliary continuation is not the physical boundary
state and cannot vary according to the particular physical law.

For a supported direction of exactly two positive-width intervals,
retain the validated linear auxiliary continuation. Such a short
direction retains executable support with its actual auxiliary order
visible in the trace and has no quadratic-moment claim. Refuse an
insufficient or invalid direction before staging. For admissible
affine charts use the same normal continuation independently along
both chart axes. Use the same boundary-selected provider for the
bounded line, rectangular and sheared chart, all compatible
corrections, speed policies, time tableaux and physical laws,
including copy-owner. The periodic wrapping provider, first-order
rule, WENO formulas, boundary selectors and volume/face conventions
retain their existing bindings. The bounded linear reconstruction
continues to reproduce its mean with the frozen side-midpoint
weights. The stage admissibility and subcell and entropy guards
apply to the actual emitted values and may refuse finite inputs
that exceed their domains.

Bind both direction degrees used on the chart and the left and
right moments, ordered source indices and coefficients to the
versioned trace. On the bounded line record one direction.
Include the configured order, the actual short-direction order
and the reason determined by available stencil size.
The stored average continuation is distinct from the rate
occurrences of the unchanged subcell guard.

| Source path and consumer | Positive control | Refusal or mutation |
| --- | --- | --- |
| `BoundedReconstruction.lean` weight and continuation witness | Reproduce degrees 0, 1, 2 at both ends for equal widths and distinct graded widths, with two-cell degree-one identity | Wrong degree-two moment, corrupt coefficient, nonpositive width or insufficient cells |
| `BoundedLineLift.lean` and `BoundedTensorLift.lean` named limiter normal direction | Recompute both ends, with mixed 2- and 3-cell axes, on line, rectangular and sheared chart | Invalid stencil size, missing source and exchanged chart axis |
| `PhysicalRun.lean` and `PhysicalLift.lean` geometric line adapter, and `BoundedGeometricMUSCL.lean` line and tensor evaluation | Compare left and right Barth–Jespersen samples separately, including the low-end bound and high-end gradient uses of the auxiliary input | Changed gradient component, swapped end or unsupported stencil |
| `CoordinateStencils.lean` EPO range `lineData` | Read the identical geometry continuation when forming admissible entropy-range inputs, maintaining the rule that drops an inadmissible auxiliary state, and compare the selected factors | Mutated occurrence or inadmissible auxiliary state fails the appropriate claimed range rather than becoming an admissible input |
| `F9SampleEntropySmoke.lean` and installed sample checks | Preserve every midpoint weight and the mean of the emitted samples on equal and graded widths, for raw and corrected groups | Coefficient mutation, missing boundary sample and changed positive weights |

The independent installed oracle reconstructs raw boundary
samples from the input words and recomputes rational extension
weights from geometry, independently of the values emitted by
Lean. Its evaluated slope and endpoint tests cover both ends,
both tensor axes, all named width-aware MUSCL limiters and
Barth–Jespersen on the applicable views. The Barth–Jespersen
oracle evaluates the actual two-vector gradient and ratio,
including its asymmetric continuation use. It compares with the
decoded raw trace on unchanged tolerances and independently rejects
a mutated coefficient. Run replay negative controls in addition
to the oracle. The prospective applicability matrix treats each
law, correction, time tableau and available speed policy as
a distinct obligation; refusal evidence is separate from success.
 Check reproduction with distinct
and equal widths at both ends, including the last two boundary
layers, constant preservation, orientation, a coefficient mutation,
insufficient input, and that no periodic path calls the physical
continuation. Preserve the accepted historical native tests and
explicitly recheck the empirical comparison for all existing
limiters and correction branches using this common rule.

Repeat the unchanged four-grid 1D and 2D order campaign and the
frozen active-transfer, positivity and entropy guards. Keep both
the original measured failures and the new outcomes. All thresholds,
entropy budgets, formulas for applied transfers, time schedules
and resource caps remain at their independently frozen values.
The strict blend decision and its original independent obstruction
stay open. This source amendment authorizes no change to the
blending budget, its accuracy minimum, or the F9 numerical claim
outside the checked moment hypotheses. A missed threshold or
unsatisfied guard remains an open result.

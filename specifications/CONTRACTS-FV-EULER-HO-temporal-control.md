# F9 small 2D common-time control

This is a supplementary fixed-mesh time-contamination control under
the original F9 smooth moving-contact contract. Keep the requested
physical endpoint 1/8, integrator SSPRK3, limiters, reconstructions,
corrections, exact far-field evaluator, weighted density metric, time
contamination threshold, stage gates, and ordinary report limits.
Source `23c80865d430a651a95f7b1f1654dbd22938bb4e` tree `6f76ebf71de17ff62cbcf56e533f9ffa9b62a160`. The isolated production fv2d
has SHA-256 `2cecc177cd800fa18a2f1f062d81ef1d81cfb99a2a36d1f0bb8a3358f91bd6b4`.
Generator and analyzer `scripts/f9_temporal_graded_contact.py` were
committed at `f5a393d96301088f344e971afc27d5ed2f1fe787`
with file SHA-256 `7a7d3d37f14fb5b16674af57b4c78cf1292bf91fdebca761a48a9cf7ed874011`.
The immutable generated manifest of face words and all 32 input
digests has SHA-256
`7e271b0a516ff3dfece27dec67d386cb15f5dc4ec4b3c0b9aca0e0ee10cd28ef`.
No run of any of these inputs has occurred. Run every comparison
on the named binary and preserve the identities. A change to the
boundary closure or binary requires new capture and replay.


## Evidence and retained results

The frozen 8×8 equal-time obligation remains open as
resource-exhausted. The much smaller supplementary chart is a
distinct diagnostic result. It cannot close the 8×8 obligation,
replace that witness's temporal control or change any passing or
failing status. Its larger spatial error can make a relative
comparison easier and explains the separation.

The immutable baseline status snapshot has SHA-256
`559cb2fa99aeba8adf2fd475711f112fd51396f55b3c83ba4691408a9cb75da9`. It records the running campaign at 05:19 UTC.
A listed pending, unstarted or resource-exhausted row supplies no
trajectory. Later old-chart results are bound separately.

| Method and correction | 1/256 | 1/512 | 1/1024 |
| --- | --- | --- | --- |
| MUSCL EPO | Replayed 32 steps to 1/8 | Report-limit at step 50 | No attempt after prior report limit |
| WENO EPO | Report-limit at step 20 | No attempt after prior report limit | No attempt after prior report limit |
| MUSCL blend | Replayed 32 steps to 1/8 | Running capture on this snapshot | Pending |
| WENO blend | Pending | Pending | Pending |


At 8 by 8 on the unit square the actual EPO MUSCL 32-step run at
dt=1/256 reached t=1/8 and verified. Its 64-step refinement at 1/512
stopped at the ordinary report limit at step 50. EPO WENO-JS5 at
1/256 stopped at that limit at step 20. Both originals and their
resource status remain in the campaign. Do not extend or reinterpret
the checked horizon of those runs. Larger 2D spatial studies,
convergence thresholds and the vetoed strict blend result are separate.

## Supplementary input and acceptance

Use the smallest square bounded physical tensor chart that has the
five consecutive distinct averages required in both WENO directions.
In both axes use the dyadic faces (0, 3/16, 6/16, 10/16, 13/16, 1).
These are the positive symmetric five widths closest to equal among
positive multiples of 1/16, with the wider middle width enforcing
reflection symmetry. Use this same chart for MUSCL van Leer and
WENO-JS5 with both corrections. The unit square and analytic
time-dependent Euler contact are unchanged.

Initialize exact manufactured density averages from products of the
analytically evaluated one-dimensional sinc factors and the phase at
each center. Set pressure 1, each velocity component 1/4 and the
original gamma. Independently form those averages at t=1/8 and the
analytic spatial density derivative at t=0. Use the actual separately
verified volumes as the weights. This experiment evaluates a
trajectory at common physical time. It does not replace any of the
16/32/64/128 spatial refinements and does not produce a spatial-order
fit on the smaller chart.

This chart uses graded WENO in both reconstruction directions.
The predicted first timestep is 1/256, with comparisons against
1/512 and 1/1024. The estimated WENO report may exceed the cap at
the first halving; retain that resource result if it occurs.

For comparable time tests at each correction and method, start
from the largest positive power-of-two step no greater than the
CFL=1/8 first-step predictor. Apply the stricter decoded native
subcell bound when relevant. If the full trial refuses a CFL guard,
halve and report the first failing step, and use the accepted
prescribed step to begin the trial/halving series. Stop with the
original 600-second and 4096 MiB short-run limits if used as a
short fixture.
Use 3600 seconds and 8 GiB no swap separately for scientific
capture and replay as in the original experiment. Keep the
existing ordinary report byte and step limits. A trigger other
than CFL is recorded with its exact status. It supplies no accepted
trajectory. Attempt the original one-tenth comparison on successive
halvings, with at most two halvings of the first accepted step.
Use as scale T times the volume-weighted L1 norm of the
difference between the density residual computed by the first
native FE visit, -signed_mass_transfer/volume, and the analytic
derivative of each cell-average density at t=0. Here T=1/8.
Both the scale and the final-step pair-difference norm divide by
the sum of the measured volumes. The pair difference compares
the two actual final decoded density fields at t=1/8. Use the
initial FE visit on the same chart, binary, correction and method
as the first accepted step of the pair. Report that comparison
scale, the selected timestep and the volume-normalized estimates. The exact byte bounds and all entropy and
order thresholds are unchanged.

Produce results from a clean isolated installed binary, using the
same geometry and executable identities for the runs to compare.
Run native replay and check all actual step clocks and count, plus
at least one changed case identity or stage-time word. Report
geometry, correction, time-increment words, errors, remaining open
outcomes and actual resource measurements. This experiment requires
no production solver or report-schema change and gives no approval
of the cumulative F9 integration.

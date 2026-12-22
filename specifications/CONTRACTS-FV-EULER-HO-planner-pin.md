# F9 schedule planner source transition

The F9 scientific proposal is frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The only live source affected is `FV1DUnifiedDriver.lean` from develop
`613ff99af464d836fc80233e1d79e3c9beba3ca9`.

| Object | SHA-256 |
| --- | --- |
| Source predecessor | `5493147b8f2928a1b0950cf5fdd7044dfbe354af9f719a656c8bc1f6d4b119a1` |
| Exact preview | `38dfd7572d818b9548b2cdced61335ca06758888ad12c4fd33cc3eff50a5df90` |
| Source successor | `6ebd8623c42e57cfd43f8e6d06a966a7b9a8c9b57cb5442615cf6ef181ec3ac6` |

Extract the existing planner verbatim after first-stage rate preparation.
For historical callers `planRun` supplies the same appropriate width
and rate, including existing validation, and keeps its early check on
a zero-step schedule. Both old and separated forms use the same order of
floating-point operations, step count limit and refusal text.

A fixed-with-CFL zero-step request validates only the initial state, prepares
no stage, returns zero steps and has no timestep. Test it using a case
whose first stage would fail preparation. Each other planning route
refuses a first-stage rate that is NaN, infinite or negative before
planning, with one control for each invalid category on fixed steps,
fixed target time and adaptive target time. Zero rate remains subject
to the existing planner's branch-specific behavior.

The F9 coordinator keeps the actual first prepared faces for the
first visit. The F9 periodic line, periodic plane, indexed and physical
adapters supply a rate per unit cell measure through the common cell
rate, so the planner receives width one once, including indexed cases.
Historical FV2Main callers retain their old scales, including
`execution.scale` for its separate legacy route. Verify actual selected
rates against independent cell sums on each geometry.
After planning, every visit rechecks its realized rate. Clipping is only
for the final-time remainder. A failing later visit refuses the attempted
step before updating the state or the clock. Zero speed for a step-count
case yields the F9 case-level reason `zero-initial-speed-requires-final-time`.
An invalid CFL width product yields `invalid-planned-cfl-scale`.
The historical error strings remain byte-for-byte unchanged.
The F9 science and schedule results remain under cumulative review.

Verify the old and new interfaces by a generic binding proof and native
regressions on both sides of the floor and step cap. Keep the archived
consumers of `planRun` on their accepted statements and input order.
The new source check must bind the scope, committed bytes and ancestry,
then project the predecessor at all relevant readers before the F6,
MD64 and prior pins. Include the active entry in generated evidence.

## Source identity and consumers

Predecessor Git blob `405d23e5469c7979afa6fe7d2a31c1528145b1c0`.
Successor Git blob `8f56366e5e9c0100026eb219241176c24f9a20df`.

Direct consumers are FVMain, FV2Main, EulerFace/Driver,
FV1DDriverStageReplay and BlockHLLXDriver. Preserve the F7 retained source,
F6, MD64, HO64, width/WENO/BLK-HO/BLK-HLLX, FP3-RUN, C3, FP2-RUN,
E1E/U1 and MD-BURGERS-2D archival checks through the common reader.
The raw F7/F8 live-entry loops do not read this source. The raw manifest
and verification JSON use the active file and are regenerated from CI.

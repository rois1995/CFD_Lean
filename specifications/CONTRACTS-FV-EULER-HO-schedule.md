# F9 · Planning update at the proposal

Wall time between initial proposal and cumulative merge gives these
observed samples. It includes CI and review and does not measure work
performed before opening the proposal or all active implementation time.

| Filone | Proposal | Merge | Wall time |
| --- | --- | --- | --- |
| F6 | [#375](https://github.com/rois1995/CFD_Lean/pull/375), 15 Dec 20:43:58 UTC | [#385](https://github.com/rois1995/CFD_Lean/pull/385), 16 Dec 08:08:13 UTC | 11 h 24 |
| F7 | [#405](https://github.com/rois1995/CFD_Lean/pull/405), 17 Dec 19:34:02 UTC | [#410](https://github.com/rois1995/CFD_Lean/pull/410), 18 Dec 03:47:12 UTC | 8 h 13 |
| F8 | [#411](https://github.com/rois1995/CFD_Lean/pull/411), 18 Dec 03:57:28 UTC | [#416](https://github.com/rois1995/CFD_Lean/pull/416), 18 Dec 08:51:50 UTC | 4 h 54 |

From opening the v0.6.0 preparation PR to the verified develop alignment
took 13 h 32. The tagged installation and independent technical review
finished later. That release consumed time beyond the historical 3–8 h
reserve. [Preparation #417](https://github.com/rois1995/CFD_Lean/pull/417)
· [Promotion #418](https://github.com/rois1995/CFD_Lean/pull/418)
· [Alignment #419](https://github.com/rois1995/CFD_Lean/pull/419)

For a preliminary **agent-session** reservation from F9, use 60–180 h
for F9. The low end assumes the physical sample, rate and transfer
adapters fit the accepted generic lemmas. The upper end allows an
additional freeze and replay cycle for mean feasibility, bounded
stencils and graded/quadrilateral sample identities. It excludes
new analysis required after a counterexample. Reserve 72–192 h
across F10–F11, 80–220 h across F12–F13, and 32–96 h for F14.
These broad reservations follow the old agenda as a starting point
and add room to verify the required joint product coverage. They
are not extrapolations from the smaller F6–F8 merge intervals.

For F15 reserve 60–180 h for the original scalar and Euler-scale
work plus 60–200 h for the additional P1–P3 adapters, conditioning
and checks in 15D–H. For those increments the missing bridge is
different for each application. P2 depends on verified fan geometry,
transcendental bounds and continuum boundary integrals. P1 depends
on a reconstructed front and side traces with compatible units and
initial data. P3 depends on verifying continuous inclusions and
side windows with the hypotheses of the theorem still visible.
Raw postprocessing wall time and success on the laboratory fixture
cannot predict product feasibility. Unknown analytical premises,
refinements necessary for finite bounds and review effort dominate
the uncertainty.

For the four remaining technical releases reserve 12–20 h apiece
and an additional 12–36 h for 1.0 stabilization. The estimate
excludes private signing and delivery, interruptions, quota
exhaustion and runner wait beyond ordinary checks. Recalibrate
after F11 and F13 using the actual per-stage, per-case and packaging
measurements. If a scientific or architecture minimum remains open,
update the forecast and preserve the original acceptance obligations.

For F9 CI planning, 61,872 new executions at a hypothetical 1–10 seconds
each would use about 17–172 core-hours plus boot/build and uploads.
That calculation is a sensitivity check, not a measured cost.
Measure separate solve/replay costs on the minimal installed matrix
before selecting shard counts. Do not apply a constant-per-row
estimate across precision regimes or large refinement runs.

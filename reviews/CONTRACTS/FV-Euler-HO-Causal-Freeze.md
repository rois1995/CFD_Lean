# F9 localized discontinuity diagnostic

Claude Opus 5.5 medium gave FREEZE to the causal diagnostic after
checking the fixed read sets, exact projected inputs, independently
predicted sampler words, admissibility, all-high sign separation and
matched controls. The 16-case experiment was admitted in
[PR #421](https://github.com/rois1995/CFD_Lean/pull/421#issuecomment-7919470276).

| Pin | Value |
| --- | --- |
| B | 98f84d28d085af39997b4497ff01f4873f573c86 |
| H | a7fe13eddb10c948467f41e9136c4ac5d83d81dd |
| T | fa9ecb4c702e374ae6b237931a90c5966e794876 |
| Protocol SHA-256 | 93817aa5c634be925bb3050fd07e9c3903affd89b35d1e972c8572ea15c49676 |
| Review transcript SHA-256 | 316045152f640e7ba43a86dbcadad1359ea892b665caf3b13f855ba413f2f6fe |

The [case identities](../../specifications/fixtures/f09/causal-cases.sha256)
and [dependency masks](../../benchmarks/ReviewCases/f9_causal/influence-manifest.json)
are part of the reproducible diagnostic. The line and plane cohorts use
one periodically projected pulse, with its original and translated
placements and the corresponding removal and uniform controls. All
cases take one FE step of size 1/256 through the existing
reconstruction-budget blend, binary64 trace and native replay.

For WENO-JS5 on the line, the verified rejected probe has factor 1 on
face (1, 0), with incident cell 2 and a real lower residual bound
above 1.02894e-4. The arithmetic discrepancy is below 6.65e-16.
The applied factor is 472639/524288. The largest component change
from the all-high transfer exceeds 5.67336e-4. The accepted
recomputed residual upper bounds in both incident cells are
negative. With the pulse moved by half the periodic length the
matched rejected cell is 18 and the face is (17, 0).
The paired removal and displacement controls satisfy the fixed-vector
inequalities. The two MUSCL rows replayed without a qualifying local
probe on these data. All 16 cases passed native replay. The WENO plane
fixed-vector intervention audit exhausted the frozen 600-second
budget, so it did not establish the paired causal criterion.
The initial eligibility filter selected 1,157 native probes from
3,561 per placement for the independent interval and
counterfactual checks. These filter counts do not award causal
coverage.

The 48 archived discontinuous cases retain their negative status
under the original prescribed-jump-face criterion. The separate
candidate test repeats the accepted protocol on the installed binaries.

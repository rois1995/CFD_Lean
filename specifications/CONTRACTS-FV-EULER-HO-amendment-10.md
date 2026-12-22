# F9 · Individually diagnosed analogous refusals in historical shard 25

This proposal requests independent FREEZE for the assignment of 45
archived originals and 45 prospective positive dispatch witnesses.
The owner authorized separate amendments for individually proved
analogous refusals on 22 December 2026. Reuse
[amendment 9](CONTRACTS-FV-EULER-HO-amendment-9.md), which retains the
original as a mandatory negative and checks the positive case on its
own trajectory. Keep the two scopes disjoint. The base is the local
F9 amendment 9 implementation candidate
d62d2785ce2f8504433d1687b9ddee928913f3f6, tree
16d51f6a973a254c1f607cd549c08a9d8a3a052b, over develop
98f84d28d085af39997b4497ff01f4873f573c86. The predecessor has focused independent acceptance with exact CI pending.
The full F9 candidate still requires cumulative acceptance.

## Principles compliance

Apply [composition and coverage](../roadmap/PRINCIPLES.md#coverage-before-freeze),
[boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers)
and [provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance).
Reuse the EulerHO driver, F7 speed selector, F8 realizations, original
geometry providers, sample weights, limiting, fluxes, integration,
stage replay and independently audited paired checkpoint lifecycle.
No change to the solver, Lean result map, normative inequalities,
thresholds, accuracy obligations or existing native signatures is
requested. The scope change is only the witness assignment and
role-specific provenance. Distinct wall and speed blocks must still
execute and report their own realized visits.

## Block coverage

- Inventory: d62d2785ce2f8504433d1687b9ddee928913f3f6, reconstruct historical nominal stage ownership using f9_amendment_inventory.campaign_keys and f9_nominal_campaign.cases, derive the joint native scope through f9_compiled_amendment_routes.installed_rows, and join 45 original archived shard 25 cases and their signed diagnoses by index, full key set, input digest and native location.
- Cases: line-wall, line-open, line-supersonic, plane-far-field, plane-supersonic, unchanged-assignments
- Cover: line-wall | 14 bounded fv1d cases with original pressure or reflected wall and symmetry, MUSCL or WENO and native EulerHO tableau | pinned historical rounding refusal, realized original law and transfer, ordinary replay with independent initial and wall data checks
- Cover: line-open | 18 bounded fv1d cases with original far-field or subsonic open laws and the original solver options | pinned historical update or transfer arithmetic refusal, original physical branch set and clock, positive ordinary replay
- Cover: line-supersonic | 6 bounded fv1d cases with original supersonic in and out, original step and correction | pinned historical rounding refusal, unchanged direct transfer law and paired budget, positive ordinary replay
- Cover: plane-far-field | 3 indexed fv2d cases keeping original geometry provider, WENO, far-field, endpoints and tableau | pinned original strict pair sign, positive ordinary replay and actual geometric provider
- Cover: plane-supersonic | 4 indexed fv2d cases keeping original geometry, WENO, open and symmetry laws, endpoints and tableau | pinned original strict pair sign, positivity and boundary terms under the ordinary replay contract
- Cover: unchanged-assignments | all other compatible claims and native owners, including other archived residuals and all compact variants | preserve their current assignments, compatible contexts and checks

The cohort is selected only from the archive bytes and independently
checked individual causes. It has 45 groups and 83 required branch
occurrences, comprising 76 distinct selector keys. Seven symmetry
keys each occur under two original wall-law groups. Preserve both
runs, both realized symmetry-branch checks and both negative case
digests. Award credit for the shared symmetry key only to the group
with the first archive ordinal. The other group must verify its
symmetry branch as a condition of its positive role, but issues no
second credit for the shared key. The planner and audit must keep
full declared and per-group credited sets distinct. Require all
roles, including groups with a second instance of symmetry, and
fail on a missing full required visit or duplicate key credit.
The seven shared keys also have identical signed local diagnostic
operands. That is a mathematical reuse. It does not merge case
files, law visits, clocks, traces or role receipts.

## Claims and hypotheses

Reuse [the F9 results and replay map](CONTRACTS-FV-EULER-HO-results.json).
The 35 rounding cases have the same decoded transfers and ceiling
in the native and exact-update comparison. The exact update falls
strictly below the frozen ceiling, while the actual binary64 state
exceeds it. The seven pair cases have strictly positive Phi at
the actual stored coefficient, with endpoints selected as originally
requested. Neither argument establishes an invariant for the whole
class of possible inputs. Each original stays pinned and must
reproduce its refusal with guarantee false. The three original cases 13625, 20505 and 20537 have a separate
diagnosis. Their residual stays positive after exact update of the
decoded native transfers. It turns strictly negative when the
conserved transfers are also evaluated exactly at the same decoded
stage states, nodal weights, selected coefficients and dt. The two
direct boundary charges use the same entropy variables and the
corrected conserved flux in W(owner)·F. A paired far-field entropy
flux needs no corresponding correction. These are one-stage
comparisons with negative margins at or below 1e-20, not claims
about an entirely exact run. The native binary64 negatives are
still mandatory. A different datum earns a positive receipt only
when the unchanged binary64 method passes its own complete budget
and replay checks. The exact counterfactual supplies no margin to
the new native trajectory.

Positive datum design uses the same primitive pressure and velocities
as the original. Do not alter the geometry or time configuration.

- The bounded wall cases use rho = 1 + (x + x² + x⁴)/32 at the
  original centers. The pressure and reflected laws still see the
  original stationary normal velocity at the wall. There is no
  prescribed exterior density at these wall branches. Verify the
  actual absence of that field and the wall transfer, including
  the pressure or mirror law that is actually executed.
- The bounded far-field and subsonic cases use the same polynomial
  and prescribe its translation by x − u·t only on patches whose
  original law reads density. The pressure-only outflow remains
  pressure-only. Curvature distinguishes adjacent secants and the
  quartic distinguishes higher divided differences without changing
  the frozen clock or branch predicates.
- The bounded supersonic cases use rho = 1 in the first six cells
  and a linear increase with slope 1/4 beyond face 6 of the original
  mesh. The west side uses its original density, pressure and
  velocity. This selects nontrivial perturbations away from the
  inflow initially, while keeping the direct condition compatible
  with the initialized inflow datum. It proves no preservation
  through subsequent stages.
- The indexed far-field cases use the previously reviewed bivariate
  polynomial 1 + (x+y)/16 + (x⁴+y⁴)/32 at the original affine cell
  centers, with translation at the far-field as in amendment 9.
  The original EOS, speed policy and physical exterior branches
  are unchanged. Compute the prescribed fields at actual node
  locations and actual stage times.
- The indexed supersonic WENO cases use rho =
  1 + (y_j + y_j² + y_j⁴)/16 for y_j = (2j+1)/16. West density
  remains assigned by the original transverse row strips and
  agrees with the initialized row. This is the original quartic
  open-data recipe, and the 37394 MUSCL-only exception is not
  imported into a WENO case.

These inputs justify candidate selection and provide no prediction
of an accepted budget. Only the exact native words, guards,
actual compatible branches, independent data and transfer controls,
and matching replay can close a positive role. Require the existing
required controls for the individual scheme and report profile.
Record one preregistered positive input per group. Any refusal on
that input stays open and any later replacement needs a separate
amendment. Preserve the 90 percent refinement activity threshold,
the frozen convergence requirements and all 48 prior causal
negative outcomes. Do not rerun an already verified role with
identical candidate, binary, environment, case and contract.

## Executable crosswalk and pins

Reuse amendment 9's two-role producer, consumer and audited resume.
Bind canonical case bytes, original exit code and refusal tuple,
full declared and credited keys, report profile, implementation and
registry identifiers, revised binary identity, environment and
verified artifact. Every group uses the ordinary stage profile.
Before switching ownership, prove the exact case factory and
assigned keys against the current source-derived nominal inventory.
Perform the rejection checks on the full declared set independently
of computing the credited projection. Preserve all prior
amendment-9 role identities. Require proof of exact overlap before
any source producer or consumer is redirected.

The archived nominal coverage artifact is 17480565633 and the
run byte archive is 17480665539, independently hashed against the
archived run manifest. Both are retained locally. The individual
evidence manifest SHARD25-DIAGNOSIS-SHA256SUMS has SHA-256
db86930aecc8373affcf00ccdc22acb1a13ef4223d5641d6f361eb04c8ab9546.
Its summary has SHA-256
cb40387bfa6775dd288c775f57f9b67802312664f3e6afc375523db22e8c17d1.
The independent transfer arithmetic diagnosis is bound to
SHARD25-EXACT-FLUX-SHA256SUMS at
4accd174128076a8b678f9669002473c69d20519e3853e23b714b6561ade68f1.
The proposed registry SHA-256 is
7f71a6374162137c5ad8420e5c02201d4d5ecdfa73e258f7c04aa493dfe29302.
Its generator prepare-shard25-analogous-draft.py has SHA-256
94a43a0d3767e4eb7d2f270ce63ba1873da8343a56b52523334c6d6c7c5fb9ce.
No input in this proposed registry was executed before FREEZE.

## Acceptance checks

Check distinct original and positive case digests, wrong roles,
wrong profile, wrong candidate or executable, rehashed receipt with
changed external data, false received status, incomplete pair,
missing branch from both declaration and receipt, credit given by a
nonowner role and credit repeated for a symmetry key. A wall branch
cannot satisfy a required pressure/reflected variant merely by
reporting a symmetry visit. Test a genuine interrupted checkpoint
with only one verified role and replay only the outstanding role in
each applicable owner. Reuse the amendment 9 capacity and ownership
gates of six hours, 7,500 seconds, 4 GiB stage and unchanged command
limits. Report the exact partition, bytes and timings before any
cumulative launch. Maintain incomplete, refused and inconclusive
outcomes distinctly.

The reviewer must reconstruct this scope from the original archive,
independent signed diagnostics and live owner assignments before
FREEZE and again before acceptance. No result or diagnostic on an
unchanged group is reclassified. Keep the currently open cases and
the entire cumulative F9 acceptance protocol in force.

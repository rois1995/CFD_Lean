# F7 — Euler Rusanov face speeds and entropy

Freeze the first-order periodic Euler path on `develop` at
`7a2d615d07cfe7fc27af63d0b5497e696cf0f5b7`, tree
`739dc305f216fc0b8a7d813a0ed3f8ce752e5ff4`. This proposal extends the
[MD64 face and cell result](CONTRACTS-FV-MULTIDIMENSIONAL-proposal.md), the
[BLK contract](CONTRACTS-BLK-proposal.md), and the native runner
conventions in [F6](CONTRACTS-FV-LONG-HORIZON-proposal.md).
The [result map](CONTRACTS-FV-EULER-FACE-results.json) and
[installation matrix](CONTRACTS-FV-EULER-FACE-matrix.json) set the scope.

## Principles compliance

Reuse the ordered faces, incidence views, first-order reconstruction, lift,
Euler capabilities, Rusanov transfer arithmetic, scatter and labelled
Forward Euler and SSPRK3 tableaux. Extend the first-order face preparation so
one verified scalar speed accompanies the oriented transfer through the
existing step. Reuse the `cellRates` reduction on those coefficients. State
the bridge for the active 1D and 2D entry points and preserve legacy
defaults and pinned arithmetic. The capability remains arithmetic polymorphic.
The binary64 decoder, interval log/square-root checks and report reader
belong to execution and verification. There is no new model, mesh,
reconstruction, residual assembly or time scheme.

These choices apply [principles 1, 2, 4, 5, 7, 8, 10–12, 14, 17 and 18](../roadmap/PRINCIPLES.md)
and [sequencing sections 4, 5, 7, 10, 13 and 14](../roadmap/SEQUENCING.md).
Reuse `Physics.guarded` and `HighOrderNative.Prepared` with the existing
step interface. Save the face records separately and prove agreement with
that preparation. The Rusanov transfer is the existing transfer with the
model speed fixed to the selected face coefficient. Reuse first-order
traces, scatter, rates and the time evaluator without interface changes.

## Claims and hypotheses

### F7-THERMO and F7-PHI

Use the existing exact-real `Conservative` and `Primitive` states with
`gamma > 1`, positive density and pressure, the existing pressure formula
and gas constant normalized to one. Define `T = p/rho`, `c = sqrt(gamma*T)`
and `s = log p − gamma*log rho`, with `eta = −rho*s`. Derive positivity,
primitive round trips and the equality of `eta` and the accepted MD64
entropy in each native component order. Require an orthonormal normal and
tangent in 2D. In the 1D normal projection subtract tangential kinetic
energy, so pressure and sound speed agree with the full state. The full
state, including tangential momentum, remains in the transfer and face
entropy check. These product lemmas have no external code dependency.

For every oriented face with finite decoded data, positive `a`, admissible
endpoints `L,R`, and physical fluxes evaluated in the unit normal `n`, use
`B=(L+R)/2−(F_n(R)−F_n(L))/(2a)` and
`Phi=eta(B)−(eta(L)+eta(R))/2+(q_n(R)−q_n(L))/(2a)`, where
`q_n=eta*(m·n)/rho`. Accept only if the decoded real `B` is admissible and
the upper bound on `Phi` is at most zero. Prove that success implies
`RusanovFaceEntropy`. Reuse `eulerContact_faceEntropy` when the exact
pressures and full velocities agree and the speed condition holds.
Use exact cancellation for identical states. A transverse jump goes
through the general test unless a proved special identity applies.
GP lemmas 2.1–2.2 give the Riemann-average interpretation under cone
hypotheses. EPO theorem 3.3 gives the corresponding interface inequality.
The executable test proves its own bounds at the supplied speed.
[GP](https://arxiv.org/abs/1509.07461) · [EPO](https://arxiv.org/abs/2604.00301v1).

Use the existing dyadic interval operations, exact binary64 decoding and
outward square-root bounds. For log, reduce by integer powers of two to
`[1,2]`, use `z=(x−1)/(x+1)` and use the finite atanh series enclosure
from Mathlib. Include the outward enclosure of `log 2` and a proof of the
reduction and truncation bound. Use 64 terms at 160 bits, 128 at 320 bits,
and at most one retry, from the exact inputs. The bound `0≤z≤1/3` makes
truncation smaller than the corresponding dyadic grid before scaling.
If a positivity or sign enclosure overlaps the decision threshold at the
cap, report `inconclusive`. Proven invalid states, a positive defect, a
resource limit and an inconclusive interval have separate outcomes.

### F7-ENDPOINTS and F7-CONE

`endpoints` uses the existing native endpoint speed formula and
Rusanov face transfer for identical left and right words in the same
geometry and orientation. Their coefficient and transfer words must
match the legacy per-face evaluation. In 1D the coefficient is the
unit speed. In 2D the saved `coefficient_word` includes face length and
is exactly the output of the historical `Mesh2D.Euler.waveSpeed`
on the area vector. The recorded operative real `a` is the exact
quotient of that decoded coefficient by the decoded length word. An
optional diagnostic unit endpoint word has no authority over the
transfer. The explicit `endpoints` run uses the checked local-rate
controller and can produce different timestep and solution words
from the normal driver. The cases without the opt-in key must match
the legacy words. This policy may pass
or fail the direct entropy condition and supplies no assertion that its
speed bounds the Riemann cone. Include the counterexample from SPEED
appendix B and a supplied-speed probe with positive `Phi` despite
admissible `B`. Both drivers expose `--f7-face-check FILE`. It checks
one face using explicit conservative binary64 words, a unit normal
and a supplied speed word. It calls the same face check and does not
run a time step or set the speed of a solver run. The positive-defect
probe uses rational primitive data `(1,0,1)` and `(1,0,2)` with
`gamma=3/2` and `a=1/4`. The 2D control adds zero tangential momentum.

`wave-bound` supplies a verified upper wave estimate on the domain of
SPEED §4, with ideal-gas law, `1 < gamma <= 5/3`, admissible states,
unit normal and strict no-vacuum condition
`u_R−u_L < 2(c_L+c_R)/(gamma−1)`. To bound the pressure root, start at
`max(p_L,p_R)` and allow at most 24 doublings. Use the upper-pressure
branches of (3.3)–(3.4) to verify a nonnegative pressure residual.
Prove the implication from the verified sign to the root bound using the
monotonic physical root relation, then monotonicity in (3.7) and the
outward rounded speed selection. In 2D recheck the effective `a`
after rounding the area coefficient. Give precise premises and the reference
for the wave-cone identification in (3.8). Check the gas and no-vacuum
conditions separately and include them in the reported status. Check
`Phi` directly at the selected bound when claiming the MD64 face
guarantee. [SPEED](https://arxiv.org/abs/1511.02756v2).

### F7-GREEDY

At each oriented face in the same gas domain start with a certified
`wave-bound` candidate and a direct face witness. Search in `xi=1/a` from
the seed up to four times the seed reciprocal, using at most 24
bisections after testing the right endpoint. `B(xi)` and the comparison
entropy term are affine in `xi`. Use convexity to prove the feasible
prefix property from the zero limit of `xi`. Round candidate speeds to
finite positive binary64 and test the effective speed obtained from
the coefficient word and the length. Move the
accepted endpoint only after checked positivity and entropy. A failed or
inconclusive probe is retained in the report. An inconclusive probe
can shorten the sampled search interval and establishes no infeasibility
claim. The initial candidate can
remain the selected value and the report must state it. Require evidence
of a strictly smaller selected speed on the frozen mild jump than
`wave-bound`. The search makes no global minimization claim. Reversal
swaps states and negates the normal. It leaves the chosen speed and `B`
invariant and negates the transfer. Reuse the MD64 reversal lemmas and
prove orientation independence for the computed choices or canonicalize
owner order before selection. [GREEDY §3](https://arxiv.org/abs/2310.01713v2).

### F7-STAGES and F7-CAMPAIGN

Use the same area coefficient word from the exact owner face record
for both incident cells. The real coefficient is exactly `a*length`. `cellRates` normalizes by `2*V`; the real
convex combination needs `dt*sum(a*length)/V ≤ 1`. Require the actual
per-stage mathematical CFL at most one and the native normalized limit
at most one half, including any shortened final step. Reuse
`EulerCellFaces.advance_entropy` and `eulerSSP_localBalance` with the
existing tableau. The MD64 specializations use endpoint speeds. Add
an explicit face-speed version through the same general theorem and
show agreement on the endpoint specialization. For the SSPRK3 claim,
check every real stage of the associated one-step update, initialized
from that step's decoded native input and using the selected speeds in
the recorded order. Check actual native stage inputs too. The decoded
native output and its diagnostic entropy residual have binary64 scope.
This result does not provide a bound on cumulative arithmetic error or
an error estimate against the PDE.

The first public scope is `fv1d` uniform periodic and `fv2d` square
Cartesian periodic, first-order Euler Rusanov, FE and SSPRK3. Leave
physical boundaries, arbitrary meshes, high-order reconstructions and
other integrators to their contracts. Reject an opt-in combination
with MD64 capture or F6 segment verification when their historical
interface cannot bind the selected face speeds. Runtime defaults stay
historical. Never replace a requested policy silently.

## Executable crosswalk and pins

`scheme.rusanov_speed` is optional on the existing case schemas. It
accepts `endpoints`, `wave-bound` and `greedy` on the eligible routes.
`--output DIR` writes a version-1 face report linked to the saved run.
Each driver verifies the saved report with `--f7-verify DIR` and the
original `--case FILE`, outside a checkout. The report binds the case,
binary, policy, geometry, native words, time steps, oriented `a`, rate,
`B` density/pressure margins, `Phi` bounds, branch and role of each
stage. It marks the actual FE tableau order, the exact-real stage scope,
empirical quantities, and first refusal or inconclusive operation.
Reject case and binary substitutions and missing or altered face rows.

The unchanged 1D path uses `eulerPhysics` and the historical separate
endpoint radius. That radius calls the speed on equal states and is
insufficient for the new pair-dependent policy. The 2D path uses
`CartesianEuler`, `eulerPhysics` and the rate reduction on ordered
faces. Use a shared checked face value for transfer and rate in the
new prepared path and preserve the existing paths and accepted
statement hashes. New definitions and theorem names appear in the result map. The
[native-pin amendment](CONTRACTS-FV-EULER-FACE-native-pins-proposal.md)
identifies the exact predecessors, permitted source sites and the
successor review before any pin changes. Preserve all prior raw type entries.

## Acceptance checks

Freeze the [matrix](CONTRACTS-FV-EULER-FACE-matrix.json) before final
results. Every positive run checks saved face words, rate, actual
scope and arithmetic independently. Check the maximum effective
speed and time against the old policy. Use same-time comparisons for
contact spread, shock and rarefaction profiles and smooth-wave damping.
Record elapsed verify cost, precision and first classified failure.
The expected mathematical thresholds are zero for `Phi` and one for
convex CFL. The direct-oracle transfer tolerance is `2^-40` relative to
`1+abs(reference)`, to allow the short binary64 operation sequence at
the scales of these fixtures. It is an empirical comparator tolerance.
Refuse finite invalid data even when a floating calculation happens
not to produce a NaN. Include an explicit near-vacuum test, both
orientations, tangential momentum, a no-vacuum equality guard and an
altered-face-pressures replay. The orientation and contact exact
identities use exact comparisons.

Build in production mode under 16 GiB on Linux x86_64. Run each matrix
case from an isolated installation, with one verifier worker, 4 GiB
per row and at most 300 s per row. The cases have at most 8 cells per
axis and a short physical interval. These limits reserve headroom for
native interval checks and cap unsuccessful precision searches. A complete report or face check exits 0 on acceptance. Use exit 2
for a positive defect or invalid F7 evidence, exit 3 for inconclusive
intervals and exit 4 for resource exhaustion. The matrix pins their
reason words and includes an oversized replay report as a deterministic
resource-cap control. Keep the historical case-reader error and exit 1
for a zero-density primitive case. The 12 installed studies must pass
at the common physical target. The positive-defect, near-vacuum and
no-vacuum-domain controls evaluate the more demanding jumps. Repeat
legacy defaults in 1D and 2D,
compare source pins, and include theorem, comparator, replay, matrix,
cost and pinned binary evidence in cumulative review. New claims remain
pending until independent statement review and cumulative acceptance
at the exact candidate revision. This stage is gated by independent
FREEZE on the proposal SHA, then the four stacked components and the
cumulative `feat/f07-integrate` candidate.

For time comparisons, sum the decoded recorded `dt` words and allow
absolute error `2^-50` against the common target. This permits small
rounding differences in the shortened last step while remaining far
below any planned timestep. Compare density transport using total
variation and the integrated face viscosity contribution
`sum(dt*length*a*abs(rho_R−rho_L)/2)`. Report that contribution as a
numerical diagnostic alongside the independently checked face bound.

The mild runs use physical time `1/4` in 1D and `1/8` in 2D. The four
longer 1D study fixtures use `1/8`. For greedy runs require at least two
accepted steps and face preparation at the new input and selected
timestep. Check that the selected words differ from the seed on at
least one initial jump face in each dimension. For the near-vacuum
fixture the positive density and pressure are about `2^-30`, and the
normal velocities are `−95/16` and `95/16`, with a strict initial
no-vacuum gap of `1/8`. A pressure jump prevents the contact identity.
Its accepted certificate must use interval evidence on the expansion face.

# F8 · Physical Euler boundaries and stage balances

The independent freeze covers the first-order physical-boundary route in
`fv1d` and `fv2d` on develop
`75d3cce5d4cebe28548b59f3af66fbb49c5c4daf` (F7 merge #410).
The [result map](CONTRACTS-FV-EULER-BOUNDARY-results.json) binds the
claims and the [matrix](CONTRACTS-FV-EULER-BOUNDARY-matrix.json) binds
the executable controls. Implementation proceeds in four stacked packages.

| Package | Existing basis | Extension | Gate |
| --- | --- | --- | --- |
| A · Wall and geometry | M4a pressure transfers and M4b component sums, indexed volumes and ordered faces | Physical tags, outward geometry, direct and reflected wall realizations and symmetry | Orientation, pressure force, zero mass and energy, metric closure, corner incidences |
| B · Open patches | Euler primitive conversion, physical flux and existing expression evaluator | Four SV25 regimes and a full-state Rusanov far-field choice | Real and decoded regime dispatch, rotation, sonic/stagnation refusals, momentum-only pressure mutation |
| C · Complete step | IndexedBalance, F7 face checks, FE and SSPRK3 tableaux | Stage-dependent boundary transfers, exact reference and native replay, component and entropy reports | Actual stage times, patch partition, nonzero net flux, admissible outputs, temporal entropy remainder |
| D · Cases | F6 moving-shock data, F7 installed tests and historical CLI paths | Line and channel, oblique box, and vortex crossing studies | Independent arithmetic, window controls, package commands, periodic and copy-owner regressions |

## Principles compliance

[Principles 1, 2, 5, 6, 12, 16 and 18](../roadmap/PRINCIPLES.md)
and [sequencing §6](../roadmap/SEQUENCING.md#6-boundary-condition-framework)
apply. Keep physical semantics, numerical realization, and evidence
as distinct data. An outward face carries one integrated transfer.
Assemble it with the existing ordered owner-add/neighbor-subtract
`scatterSlots` and existing boundary-owner operation. Use
`advanceFV`, `runTableau`, the shared Euler model and the first-order
lift. Extend the face-consumer entry point to accept a direct boundary
transfer in addition to the existing state-pair realization. Preserve
the old state-pair dispatch by proving the specialization. The
line is a bounded Euler mesh view, with the three conserved coordinates
embedded into the common planar formulas with zero transverse momentum.
Prove the coordinate correspondence to the existing Euler 1D model through the complete update.
The indexed route provides volumes, incidences and named patches. Keep
the existing copy-owner and periodic dispatch defaults.

Geometry is frozen during a run. F8 uses closed, fixed strip and
rectangular or sheared Cartesian indexed records for its guarantees.
F12 owns new unstructured geometry, quadrature and stencils. The theorem
layer is real and the shared flux algebra is scalar-polymorphic.
Exact rational calculations and outward logarithm enclosures are in
the replay layer. Native words, case decoding, and IO stay at the
driver boundary. Preserve every accepted native source and statement
pin through an explicit reviewed transition. There is no shared-library
dependency on the PDE research workspace.

## Sources and interpretation

- **WALL** · Hindenlang, Gassner and Kopriva,
  [arXiv:1901.04924v2](https://arxiv.org/abs/1901.04924v2), (43)–(46),
  §3.2. The entropy potential identity transfers to the FV orientation.
  Its DGSEM discretization hypotheses remain specific to that paper.
- **SV21** · Svärd,
  [JCP 426, 109947](https://www.sciencedirect.com/science/article/pii/S002199912030721X),
  §4, propositions 4.1–4.2 and compatibility definition 4.3. Reuse
  the wall identity and report compatibility of wall and opening data.
  The far-field option here is the shared Rusanov owner/exterior
  Riemann flux. SV21 uses its own weak full-state enforcement and
  affine reference entropy. The FV option has separately checked scope.
- **SV25** · Svärd,
  [JCP 521, 113543](https://www.sciencedirect.com/science/article/pii/S0021999124007915),
  (18)–(23), (29), (35), §3.3 and §4 vortex. Use the complete
  boundary flux of each regime, in area-vector form. Read (20) as
  the physical flux of the full prescribed state, consistent with
  (31) and the mass and energy balances. This also resolves the
  missing subscripts in several printed Cartesian entries of (20).
  The continuous-in-time bound requires an admissible solution and
  entropy-stable interior fluxes. F8 must account for the discrete
  time remainder and check output admissibility.
- Verified related later work from the same author,
  [Svärd and Gjesteland, JSC 108, 78 (2026)](https://link.springer.com/article/10.1007/s10915-026-03389-3).
  Its viscous normal stress modifies the outlet condition. F8
  remains within the inviscid flux identities above.

The source formulas are re-derived in project types. No external
implementation is imported. The latest PDE research handoff and
package 8 (`ae6333678dc7`) describe an explicit planar moving shock and
window restrictions. The current report also has later conditional
characteristic results with unresolved concrete V2 hypotheses. Reuse
the F6 product fixture and decoded-time representation. The window
check below is a numerical dependency statement. The research
certificates and PDE hypotheses belong to F13 and F15.

## Claims and hypotheses

### F8-GEOMETRY

Let A be the outward integrated area of a boundary incidence, V > 0
a cell volume, and n = A/|A|. Require finite records, nonzero face areas,
one owner for each external face, opposite interior incidences, and
a zero sum of all outward areas over each cell. Each boundary record has
exactly one existing patch name and one finite sample coordinate. Require
agreement with the face midpoint in the scoped strip, box and channel
geometry. Two different patch incidences at a corner remain separate.
An aggregate over each patch partitions the outward sum exactly.
Validate the decoded words against the geometric edges themselves.
For indexed cells, require counterclockwise nondegenerate quadrilaterals
in the declared rectangle or shear view. The edge from vertex P to Q
has outward area (Q_y−P_y, P_x−Q_x). Check volume by the signed polygon
area, each shared edge against the two oppositely ordered cell edges,
and each unpaired edge against exactly one external record with its
actual owner, area, and midpoint. Check that the supplied edge sets
exhaust the cell edges. Refuse wrong orientation, a missing or
duplicated incidence, and a non-closed cell. Include a mutation that
negates every interior and boundary area, preserving cell closure but
violating the geometric orientation.

The bounded line has faces x_j = lo + j dx, positive cell measure dx,
interior faces oriented to the right, and left/right exterior areas
(−1,0) and (1,0). Its source mesh is a line with area-vector coordinates,
independent of any auxiliary top/bottom edges. Bind the embedding
J(ρ,m,E)=(ρ,m,0,E) to pressure, area-scaled endpoint coefficients,
physical and Rusanov flux, boundary transfers, ordered scatter, FE
advance and the SSPRK3 blends. Inward and far-field data on this route
must have zero transverse velocity. Prove that the successive
transverse momentum coordinates remain zero.

### F8-WALL

For an admissible perfect-gas state U with γ > 1, pressure p,
density ρ and normal velocity vₙ, direct pressure realizes (0, pA, 0).
A reflected wall keeps density, pressure and energy with normal momentum
reversed. The real Rusanov realization has effective pressure
p* = p + ρ vₙ² + ρ a vₙ and integrated transfer (0, p*A, 0), where
a ≥ |vₙ|. Use the existing area-scaled endpoint coefficient at the owner
with both endpoints set to the owner. Its exact-real value equals
the coefficient on the owner and reflected pair. The native
wall path uses the area-coordinate pressure formula described below
and emits literal positive zero words for both mass and energy.
The exact-real equality concerns the reflected state-pair transfer. Require p* > 0 in
the checked reflected route. Symmetry has its own physical tag and
uses the reflected realization.

Let η = −ρ(log p − γ log ρ), w = dη and ψ_A = w·F_A − η(v·A).
For the boundary transfer F̂_A prove that w·F̂_A − ψ_A equals
(γ−1)ρ(v·A)(p*/p−1). The direct contribution vanishes and the
reflected contribution is nonnegative under the stated speed
condition. Demonstrate tangential consistency and the sign reversal
under orientation for the pressure transfer. Check walls with nonzero applied momentum and both signs of vₙ.
For inward reflection the pressure correction is strictly negative
in the frozen control and the entropy contribution is positive.

### F8-OPEN

Use owner v·A for the sign of the open-boundary flow. For inflow use
the prescribed sound speed, and for outflow use the owner sound
speed. Compare (v·A)² with |A|² γ p_up/ρ_up in decoded rational
arithmetic. Each exact equality at sonic or zero velocity yields a
classified refusal for the switching open policy. This is the
conservative F8 selection at the transition where the formula can
change. Invalid owner/data or undecidable arithmetic gives a
separate outcome. Evaluate every stage independently. A reversed
sign can select another branch when it satisfies that branch's
data contract. Supersonic inflow requires compatible supersonic
incoming prescribed velocity. An outlet ignores prescribed velocity
and density. Supersonic outflow uses the owner state alone.

| Branch | Integrated transfer |
| --- | --- |
| Supersonic inflow | Physical flux at prescribed density, velocity and pressure. |
| Subsonic inflow | Physical flux with prescribed density, pressure and tangent, and retained owner normal velocity. |
| Subsonic outflow | Owner mass and energy flux, with external pressure in normal momentum only. |
| Supersonic outflow | Owner physical flux. |
| Far-field | Rusanov transfer between owner and full exterior state with checked endpoint coefficient. |

For the mixed velocity use v_b + ((v−v_b)·A)A/(A·A). Prove its normal
and tangential identities. For subsonic outflow the difference from
the owner flux has only the momentum component (p_b−p)A. Prove uniform
compatible-state consistency, and verify the actual energy flux when
p_b differs from p. Check outgoing prescribed velocity and inward subsonic prescribed
velocity as two independent incompatible supersonic-inflow inputs.
Parse every provided expression for syntax. During execution, check
geometry and the owner state before branching on the exact decoded
owner normal sign. Exact zero refuses before any open data sampling.
For incoming flow demand density then pressure and check each
for finiteness and positivity, then decide the sonic comparison
using those data. For an accepted incoming regime demand velocity
components in axis order and check their finiteness before enforcing
the prescribed supersonic inlet condition or constructing the mixed
state. For outgoing flow classify using the owner alone. A sonic
comparison equality refuses before sampling any other field. For
subsonic outflow demand pressure only and check it. For supersonic
outflow demand no sample. A far-field patch demands density,
pressure and then velocity, in that order. A wall demands none.
A missing or invalid required field refuses at the first failing
field. An unused field has no runtime value and its expression is
not evaluated. Check unused nonfinite values in both outlet regimes
with separate installed positive runs. Pair the subsonic outlet control
with a demanded nonfinite pressure. Give an incoming control
nonfinite density, pressure and both velocity expressions. For each
negative report `nonfinite-required-boundary-sample` at FE label 0
of step 0, with eastern incidence 4 and field `p` or western
incidence 0 and field `rho`, respectively. The receipt gives the
attempted fields for the failing incidence in order, and neither
control accepts an update on that FE label.
Keep characteristic interpretation and the realized transfer scoped
to these explicitly validated branch conditions.

### F8-COMPONENTS and F8-ENTROPY

Use M(U) = Σᵢ Vᵢ Uᵢ and the outward transfer sign. For each successful
FE stage prove ΔM = −Δt Σₚ Bₚ. The Bₚ are the exact same transfers passed
to scatter and reported by patch. Lift the existing
`IndexedBalance.indexed_step_balance` and the boundary assembly
proof with this direct transfer input. For SSPRK3 use FE times t,
t+Δt and t+Δt/2 with the actual stage inputs and weights 1/6, 1/6,
2/3. Prove the weighted balance from the declared tableau. On the
machine report retain every decoded component defect with its sign
and a scaled acceptance number.

Let H(U) = Σᵢ Vᵢ η(Uᵢ). The checked semidiscrete interior condition
on each oriented pair is (w_R−w_L)·F* ≤ ψ_A(U_R)−ψ_A(U_L).
Derive it from F7's checked bar state and convexity by taking
tangents to η at both endpoints. Area scaling permits the direct
use of A and α_A = a|A| in that check. Remaining interior terms cancel
by closure. Store bₚ, the patch sum of w·F̂_A−ψ_A. For each FE stage
bind its actual rational output U⁺ and use the exact Bregman time
remainder R = Σᵢ Vᵢ[η(U⁺ᵢ)−η(Uᵢ)−wᵢ·(U⁺ᵢ−Uᵢ)].
Check positive density and pressure of inputs and actual FE and
blended outputs. Verify R ≥ 0, and prove ΔH + Δt Σₚ bₚ ≤ R with the
optional nonnegative interior dissipation exposed separately. For
SSPRK3, apply convexity at both actual blends and sum the FE inequalities
using the component weights. Use branch-specific signed intervals
for open-boundary contributions, with distinct wall zero and
nonnegative reflected-wall results. A negative patch contribution
can transport entropy into the domain. A positive upper budget
certifies a bound of that size. The paper's stronger a priori
estimates over arbitrary open-boundary runs remain conditional.

Replay one exact real tableau from each decoded native whole-step
input. Use the same decoded timestep and the FE labels of the native
tableau. Native stage times use the existing time arithmetic, and the
reference uses t, t+Δt and t+Δt/2 in exact arithmetic. The certified
fixed schedules require equality to the respective decoded native
stage words. Sample each branch-demanded exterior expression once at its actual
native stage time and face midpoint. Record the demanded field
identities and their primitive sample words. Use the decoded samples
as the exact reference data at that label in the same demand order.
Recompute the required sample words from the case during native replay.
If an exact-stage check would select a different branch or need a
different sample set, refuse branch agreement. Reconstruct the
conservative exterior state independently in each arithmetic. Each exact FE stage uses its own exact state for pressure,
reflected wall pressure, open flow signs and the sonic comparisons.
For certified replay the recorded native branch must agree with the
exact-stage branch and each must satisfy the required domain and
branch predicates. The third exact Euler stage uses the preceding
exact blends. Every native FE or blend uses its own native predecessor
and is replayed with the original operation order.

Interior and far-field Rusanov transfers use frozen binary64 area
coefficients α_A from preparation on the native FE state. Decode each
coefficient to the exact reference, pair it with the exact states and
the actual integrated area A, and check the same bar-state inequality
using (A,α_A) directly. This equals the unit-normal inequality under
positive rescaling by |A| and needs no normalization or square root
in the rational check. The checked coefficient word and area identify
the scalar multiplying the conserved jump in the transfer scattered
by the kernel. For reflected walls and symmetry use the decoded
native reflected coefficient in p* = p + ρ((v·A)²+α_A(v·A))/(A·A),
evaluated on the exact FE state in the reference. Explicitly require
α_A ≥ |v·A| and p* > 0 there and on the decoded native FE inputs.
A failed or ambiguous domain, branch, coefficient, or entropy check
cannot certify that stage.

The binary64 operation order for the new boundary arithmetic is frozen
below. Each arithmetic operator rounds as in the existing scalar
backend. Parentheses are evaluation order, and multiplications and
adds use the existing separate operations. Here mx,my,E,ρ are conserved
owner coordinates and A_x,A_y are integrated area coordinates. Use
`Mesh2D.Euler.pressure` for owner pressure p and
`Mesh2D.Euler.normalMomentum` for m_A = (mx*A_x)+(my*A_y).
Set q=m_A/ρ and d=(A_x*A_x)+(A_y*A_y). The shared endpoint routine
computes α=abs(q)+(sqrt((γ*p)/ρ)*sqrt(d)).
For reflected traction compute
p* = p + (ρ * (((q*q)+(α*q))/d)).
Form the native vector with literal +0, then p* multiplied by
A_x and A_y, then literal +0. The direct pressure wall uses p in
the same final assembly. Symmetry takes the reflected realization.

For subsonic inflow let (v_bx,v_by) be the declared velocity words.
Compute b_A=(v_bx*A_x)+(v_by*A_y), h=(q−b_A)/d and
(v_bx+(h*A_x), v_by+(h*A_y)). Convert the selected primitive
(ρ_b,v_x,v_y,p_b) to m_xb=ρ_b*v_x, m_yb=ρ_b*v_y and
E_b=(p_b/(γ−1))+(((m_xb*v_x)+(m_yb*v_y))/2), in that order.
Use the same conversion for the full prescribed incoming and
far-field states. Then use shared physical or Rusanov flux as
specified by the branch. For the subsonic outlet assemble
(m_A, (mx*q)+(p_b*A_x), (my*q)+(p_b*A_y), (E+p)*q) directly.
The superscript or unit-normal real derivation does not prescribe
binary64 wall evaluation. The standalone face oracle uses
the mathematical formula and the boxed scaled tolerance. The
word oracle for selected stage data independently uses the order
specified here.

Use one coefficient per actual incidence for the controller. Interior,
far-field and reflection use the actual prepared Rusanov coefficient.
Direct-pressure walls and both outflow regimes use the owner endpoint
area coefficient |v·A|+|A|√(γp/ρ). For subsonic inflow use the maximum
of owner and mixed-state endpoint coefficients, and for supersonic
inflow the maximum of owner and full-state endpoint coefficients.
These direct-transfer rates are diagnostic CFL restrictions. Output
admissibility is separately checked after each FE update and blend on
both routes. The normalization is Δt times the maximum over cells of
the sum of incident α_A divided by 2V, with one contribution per side.
Test the native and exact inequalities with the decoded chosen rates
and the stage cap; neither grants positivity by itself.

Bind the two input and output identities separately, including the
exact FE and final tableau output hashes over the signed reduced
rational coordinates and the exact quantities entering the signed
certified budgets. For native stages bind the binary64 FE/blend inputs
and outputs leaf for leaf in the existing F7 byte order and recompute
the native transfer and update words. The logged boundary branch,
sample words, coefficient, transfer, patch and orientation refer to
the same incidence, label and timestep as the update. Exact rational
state hashes use the existing F7 binary rational encoding in cell
order over all four coordinates. Each rational has a sign byte then
length-prefixed little-endian absolute numerator and positive
denominator, with four-byte little-endian length and one zero byte
for zero. The line's transverse coordinate in this digest is zero.
Decoded arithmetic defects and empirical vortex measurements are
separate from the per-step real certificate. An inconclusive enclosure
yields no accepted entropy interval.

### F8-WINDOW

For a fixed step schedule, iteratively take the backwards dependencies
of the measured cells, one owner/neighbor incidence per FE stage.
Blends take the union of their operands' dependencies. Start at the
requested final cells. At each backward FE visit, refuse if the
*output cells being visited* include an owner of a boundary incidence.
Otherwise add both endpoints of every interior incidence used to
update those cells. In the final initial ancestor set a boundary
owner on its own does not indicate a boundary read. If both executions
produce the measured state with the same mesh, fixed timestep words,
stage rules and locally computed interior coefficients, and the
guard passes, then equality of initial words on all ancestors
implies equality of the final measurement words. If a local rule
consults any additional preparation, require equality of that input
in the cone at its actual FE label. A global refusal can still end
either execution. The conclusion compares successful executions.

Use zero-based faces and cells, with the time exact sum of step words.
For the 128-cell fixture, cells [48,80) bounded by faces (48,80)
have initial ancestors [32,96) after 16 FE steps and no boundary
read. The wide control uses cells [4,124) and faces (4,124);
its backward traversal reads exterior on the fifth visit. Require
the F6 rational front x=t to stay strictly between the two recorded
faces for the entire [0, t_final] interval, checked at both endpoints
for the affine trajectory. At t_final=1/16 the front is at face 65.
Record the F6 rational reference gamma and conservative states apart
from the actual decoded initialization words. Expose both admitted and refused windows.
The claim concerns discrete boundary influence and the validity
metadata for a later PDE comparison. It does not assert an exact
PDE solution class, uniqueness or an error estimate.

## Executable crosswalk and pins

The opt-in selector is `boundary_condition.kind = "euler-physical-v1"`.
Use `mesh.kind = "bounded-1d"` with uniform faces and named ends in
schema 1, and `indexed-2d` with named boundary incidences and
sample coordinates in schema 2. First-order Euler uses FE or SSPRK3 with an opted-in fixed schedule
of explicit dyadic `dt` and `steps` as in the indexed benchmark, with
a checked `cfl_max` on all FE stages. The F8 physical selector rejects
adaptive time. Existing adaptive configurations on historical routes
remain part of preservation checks.
Physical tags are `slip-wall`,
`symmetry`, `open`, `far-field`; the wall realization is
`pressure` or `reflected-rusanov`. For open patches supply
a positive prescribed thermodynamic state and velocity as needed
by the selected branch. A case may supply full values for potential
inflow, and pressure-only data for outlets that are configured to
refuse backflow when full inlet data is absent. Time-dependent
samples use the existing field expression language. A missing
required datum at a switching stage is a refusal.

Expose both drivers via `--case FILE --output DIR`,
`--case FILE --f8-verify DIR` and `--f8-face-check FILE`.
Produce version-1 JSON status, executable and case digests, boundary
policy requested/used, mesh and traversal digests, first classified
failure, stage times, patch transfers and the signed entropy and
component budgets. Verify against the actual saved trace. The
moving-shock window travels as versioned case/report metadata.
Vortex studies can use a documented observation mode with a
visible empirical level. Preserve the F7 periodic endpoint,
wave-bound and greedy routes. F8's opt-in physical route uses
endpoint coefficients on interior Rusanov faces. Existing F6 and
MD64 traces keep their owners and limits.

Pin the source successors before changing dispatch. Expected pinned
entry edits are the new import and opt-in main/case dispatch in
`FVMain.lean` and `FV2Main.lean`, and exposure of unchanged read
functions plus optional sample-coordinate decoding in
`CaseFile/Indexed.lean`. The latter extension must leave the
legacy decoding entry and accepted input field sets unchanged.
Read the opt-in flag from the raw case header before invoking the
legacy parser. Keep `CaseFile.lean`, `CaseFile/Planar.lean`,
`CaseFile/Schema.lean` and `FV1DUnifiedDriver.lean` byte-pinned.
Project all three checked live successor files
(`FVMain.lean`, `FV2Main.lean`, `CaseFile/Indexed.lean`) to their
exact B predecessor bytes before the historical pin checks. For
each mapping verify the reviewed successor commit ancestry and
exact Git blob and SHA-256 of both sides. Archive the one
independently reviewed transition with permitted edits before
the live source switches. Verify the F8 successor separately
even though the F7 checks receive the archived B bytes.
Include all F7 policy selectors and their face and run verifier
paths in preservation checks. Maintain frozen theorem types,
comparator bindings and archive checks. Cover every opt-in with both native
dispatch and independent release tests. The docs describe the
migration with defaults preserved. A source build and an isolated
installation are distinct from production qualification.

## Acceptance checks

Face fixtures are defined in the matrix in outward coordinates, using
A = (3/8, 1/2) for the oblique planar controls. In the subsonic outlet
control the correct energy transfer is 97/128 in 1D and 343/512 in
2D. Substituting prescribed pressure in energy changes those values
by 1/32 and 7/256. These thresholds derive directly from (22) and
use dyadic input and output values. The one-step SSPRK3 switch control
starts with a small positive outflow velocity and a larger prescribed
outlet pressure. The first update turns the eastern owner velocity
inward, so the subsequent FE stage must take the subsonic inflow
branch with the provided full data.

The paired matrix fixes the data, target, step counts, thresholds,
platform and independent controls. Use the exact decoded balance
identity on the real reference. The empirical allowance for a
native component residual is 2⁻³⁶ times
1 + |M_old| + |M_new| + Δt Σₚ,ⱼ ωⱼ |Bₚ,ⱼ| for each conservative
component. It reserves margin for the bounded reduction and SSP
sum levels on the fixture sizes. Independently validate the
flux and updates to catch a self-consistent wrong transfer; the
balance defect alone would accept that update. Independent recomputation of selected
binary64 words uses exact equality with the documented operation
order. Outward closed-form logarithm enclosures use F7 precision
160 then 320; zero checks use proven identities. Open interval bounds
and the Bregman remainder are reported independently. An interval
overlap that prevents the required conclusion is `inconclusive`.
The time identity is exact for fixed dyadic certified cases.
Require a nonzero FE time remainder and an outward signed patch
budget in the switch run: in its first east FE evaluation each
east cell gives R_i = Δt b_i = 1/262144. The total is 1/65536.
Check these rational values are enclosed by the independently
computed global and east-patch intervals. The west and wall
contributions there are zero. Freeze the face, state, and
transfer oracle and each negative target in the matrix.

For the vortex sample the analytic primitive at each cell
centroid for initialization (t=0) and final comparison (t=1/2),
and evaluate exact boundary data at edge midpoints and actual
FE times. Use standard binary64 π = 0x400921fb54442d18.
The density metric is Σ V|ρ−ρ_ref| / Σ V. On centres x<7/4,
measure Σ V|p−p_ref| / Σ V on that subset and reflected
amplitude max|p−p_ref| there. Record native stage patch
integrals and final profiles for both data choices at both
resolutions. The analytic centre meets the eastern boundary at
t=1/4, after starting at x=7/4. The receipt binds that analytic
time, eastern patch records at that time, and the final t=1/2
numerical diagnostics. This is a timed crossing experiment with
the numerical response measured by the stated metrics. It does
not require a recovered numerical vortex position. Keep the four
vortex cases at empirical level
and impose no PDE accuracy threshold.

Use Linux x86_64, one installed verifier worker, 4 GiB no swap
per matrix row, and 16 GiB no swap for Lean build and comparator.
Freeze row deadlines at 600 s for certified short runs and 1800 s
for the vortex observation, inclusive of generation, requested replay,
mutation setup, independent oracle and receipt write for that row.
Resource exhaustion and unresolved intervals are separate failed
outcomes for required certified rows. Neither counts as a passed
negative unless that exact classified outcome was explicitly required. The common 256-cell, 256-step and
64 MiB report caps bound replay and IO cost. Alternate failed
experimental routes keep classified first rejection and any covered
prefix. All new native controls run in an isolated installation from
outside the checkout with exit status and digests retained.
An accepted nonconstant channel must have both active in- and
outflow and a wall, bound the full SSPRK3 patch balance, verify
all stages, and exercise a distinct negative mutation. Compare
zero-incidence, reversed orientation, bad pressure, wrong stage
time, inadmissibility, window contamination and the historical
periodic and copy-owner routes. The exact native revision and the
cumulative diff require independent codex-poli review.

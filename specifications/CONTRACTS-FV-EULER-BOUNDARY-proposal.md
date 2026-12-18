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
Prove the coordinate correspondence to the existing Euler 1D model.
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
Validation applies to the decoded words. Refuse inconsistent or
duplicated incidences.

### F8-WALL

For an admissible perfect-gas state U with γ > 1, pressure p,
density ρ and normal velocity vₙ, direct pressure realizes (0, pA, 0).
A reflected wall keeps density, pressure and energy with normal momentum
reversed. The real Rusanov realization has effective pressure
p* = p + ρ vₙ² + ρ a vₙ and integrated transfer (0, p*A, 0), where
a ≥ |vₙ|. Select the speed using the existing endpoint coefficient.
The implementation may use the pressure formula in area coordinates
after proving exact real equality with the state-pair transfer.
This also gives exactly zero mass and energy words. Require p* > 0 in
the checked reflected route. Symmetry has its own physical tag and
uses the reflected realization.

Let η = −ρ(log p − γ log ρ), w = dη and ψ_A = w·F_A − η(v·A).
For the boundary transfer F̂_A prove that w·F̂_A − ψ_A equals
(γ−1)ρ(v·A)(p*/p−1). The direct contribution vanishes and the
reflected contribution is nonnegative under the stated speed
condition. Demonstrate tangential consistency and the sign reversal
under orientation for the pressure transfer. Check a wall with a
nonzero applied momentum transfer.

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
p_b differs from p. Keep the boundary transfer and characteristic
or reference-state interpretations separate.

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

Replay the exact real stencil from each decoded native step input and
the recorded native timestep. Bind every stage and resolved external
state, transfer, regime, area and patch. Verify the input and output
digests with the same byte-order conventions as F7. The native
checker also recomputes the original binary64 update and compares
words. Decoded arithmetic defects and empirical vortex measurements
have separate results from the per-step real certificate. An
inconclusive enclosure yields no accepted entropy interval.

### F8-WINDOW

For a fixed step schedule, iteratively take the backwards dependencies
of the measured cells, one owner/neighbor incidence per FE stage.
Blends take the union of their operands' dependencies. If the set
touches neither external incidence at any relevant stage, equal
initial words on the ancestor cells imply equal computed window
values for any changed exterior data. Use the same step times and
preparations in the compared executions. Adaptive global rates may
change the schedule, so this independence certificate is conditional
on a fixed shared schedule. Bind the measurement faces, stored
physical time (exact sum of step words), and overlap with the explicit
moving-shock location. Expose both admitted and refused windows.
The claim concerns discrete boundary influence and the validity
metadata for a later PDE comparison. It does not assert an exact
PDE solution class, uniqueness or an error estimate.

## Executable crosswalk and pins

The opt-in selector is `boundary_condition.kind = "euler-physical-v1"`.
Use `mesh.kind = "bounded-1d"` with uniform faces and named ends in
schema 1, and `indexed-2d` with named boundary incidences and
sample coordinates in schema 2. First-order Euler uses existing
time controls with FE or SSPRK3. The opted-in fixed schedule takes
explicit dyadic `dt` and `steps` as in the indexed benchmark, with
a checked `cfl_max` on all stages. Adaptive time uses the existing
controller and excludes the independence check without a fixed schedule.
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

Pin the source successors of `FVMain.lean`, `FV2Main.lean` and the
affected case readers before changing dispatch. Maintain exact
historical source projection, frozen theorem types, comparator
bindings and archive checks. Cover every opt-in with both native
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
sum levels on the fixture sizes, while rejecting the specified
pressure and energy mutations. Independent recomputation of selected
binary64 words uses exact equality with the documented operation
order. Outward closed-form logarithm enclosures use F7 precision
160 then 320; zero checks use proven identities. Open interval bounds
and the Bregman remainder are reported independently. An interval
overlap that prevents the required conclusion is `inconclusive`.
The time identity is exact for fixed dyadic certified cases. Report
scaled L1 comparison to vortex reference at the same time and
refinements as measurements. The vortex campaign has no PDE
accuracy acceptance threshold.

Use Linux x86_64, one installed verifier worker, 4 GiB no swap
per matrix row, and 16 GiB no swap for Lean build and comparator.
Freeze row deadlines at 600 s for certified short runs and 1800 s
for the vortex observation. The common 256-cell, 256-step and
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

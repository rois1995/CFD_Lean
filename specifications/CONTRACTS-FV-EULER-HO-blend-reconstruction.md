# F9 amendment · Face blending with a reconstruction entropy budget

Status: draft for independent scientific FREEZE. Source lineage is the F9
proposal `f271122ae9506fe69ee49ac2a81943f84a1570d7` and the existing draft
chain. The attached source checkpoint is
`cdfd08943231dfa9106ecf4fadd3045ff667f47d`, tree
`39f4a1cd6298a4c34a90bf033811b59548878f3c`, over audited develop
`613ff99af464d836fc80233e1d79e3c9beba3ca9`. The review prompt binds this
payload's SHA-256. The owner authorized this amendment on 2026-12-21 UTC. Subsequent owner
steering authorizes `codex-poli` Sol 6.2 medium for the independent
review while `claude-poli` is unavailable. Use a fresh read-only session,
this exact payload and source SHA/tree, and an explicit verdict by the
reviewer. Retain the actual reviewer model, effort, session and digest.

## Result and scope

Add the opt-in correction `blend-reconstruction`. It uses one conservative
factor per oriented face with a local fully discrete entropy criterion
relative to the stage input and its reconstruction. Preserve `blend`,
`blend_global_positive_tangent`, the four-grid strict-blend counterexamples,
the simultaneous-overdraw controls and their evidence. Preserve `epo`
as the fixed-mean radial correction to reconstructed states. The variant
here limits transfers while keeping the raw reconstruction fixed during
factor selection. A separate legacy check and default selection remain
covered by their existing regressions.

Apply the variant wherever the F9 Euler high-order providers supply
admissible means and nodal samples, a positive conservative quadrature,
a complete oriented incidence view and both low and high flux records.
This includes periodic lines and planes, bounded lines and applicable
indexed tensor charts, copy-owner and compatible physical-v2 laws,
MUSCL with every applicable limiter and WENO-JS5, the four Rusanov
speed selections, the three SSP tableaux and the four existing schedules.
Ordinary and compact stage evidence use the shared recorder. The
prescribed FE spatial profile remains available on its indexed physical-v2
chart domain. First order has no independent correction selector.
An absent nonstructured high-order stencil remains an F12 dependency.
The affine-variant premises are handled by the separate F9 chart amendment.

The existing census at this source checkpoint has 63,072 ordinary source-derived
obligations, including 3,168 first-order keys and 14,976 keys per
high-order correction. The preliminary new ordinary slice therefore
contains 14,976 keys, with 3,072 on each bounded and indexed physical
geometry class and 384 on each of the seven smaller classes. These are the three line,
two plane and two
indexed copy-owner classes. The count excludes future affine variants,
whose compatible cross-product expands the same correction axis.
Recompute independently from the code. The compact projection presently
has the same 14,976 nominal keys with its own evidence profile.
The spatial slice has 512 keys from two indexed physical chart classes,
eight boundary branches, eight reconstruction choices and four speeds,
using one prescribed FE visit. Copy-owner and periodic geometries are
outside the spatial slice. Require a realized two-state interior or
state-providing boundary face to credit the speed selector in a direct-law
case. Exercise mixed-patch and time-dependent branch changes separately. A temporary missing adapter remains
an open row. Plan and test coverage from the source axes so omission
from the authored table and from the test cannot hide a tuple.

### Binding the applicability matrix to execution

The source-derived expected-set program `f09-blend-expected-keys-v6.py`
is bound at SHA-256 `1da768aa62d6dd36706bd97d2dc1c353526cd7646561f5d560cc0e5bce013e14`. Its independent deletion-control receipt
has SHA-256 `1434ae7adcc03616c1748408729c729c5e03f8b3b143a69891d9e8bb9c8ffca5`. The nominal joint keys keep the existing shape,
branch, method, selector, time and evidence axes with the new correction.
Use `expected − declared` and `expected − verified` as separate
blocking checks. Neither list defines the expected set. The acceptance
matrix records `F9-BLEND-RECON-BUDGET`, `FE`, `SSP` and `NATIVE` on each
native provider key, with the campaign row on the fixed four-level
inputs and common-time controls. The typed failures have their own
receipt categories and do not count as executed high-order positives.

The grouped grading member controls precede folding into the nominal
class. The accepted spellings for the implicit line group, the
explicit-equal group and the unequal group are explicitly listed in
the audit program. Bounded lines group implicit uniform, explicit
widths equal, geometric ratio one and map `xi` when their produced
widths are equal. Their graded group tests unequally spaced explicit
widths, geometric ratio `9/8` and map `(xi+xi²)/2`. Periodic lines
keep their separate implicit, equal and graded nominal IDs and the
same three explicit spelling witnesses in the latter groups. Use
8 cells, dyadic width fixtures, and reproduce the resolved widths and
stencil from the bound original input. Where the full decoded state,
geometry and other inputs coincide, prove the sampler's spelling is
absent from solver dispatch and the same provider consumes those
values. Where widths differ, the same provider still checks its input
premises and emits the suitable stencil. Run ordinary and compact
member controls. A periodic explicit equal receipt does not count
as the implicit spelling. A bounded implicit receipt cannot fill
the explicit-equal introduction check. This member proof makes the
assignment of the rest of the solver product independent of the raw
alias rather than duplicating every joint selector for each spelling.

Use all 16 ordered low/high pairs of the four resolved open regimes
for the bounded line, indexed rectangle and indexed shear control
families, in ordinary and compact and also spatial FE for the indexed
physical provider. Diagonal pairs may use fractional factors. Each
of the twelve off-diagonal cases admits only complete endpoints
provided the selected law and input data are valid. Add at least
one Gauss face where legal nodes resolve to distinct regimes and a
low outflow/high inflow request requiring missing primitive data.
Use explicit entropy and pressure-momentum transfer checks. Include
separate sonic and stagnant high-only unavailability, and one later
fatal high site after an early recoverable high refusal. Each realized
branch and then-active data choice has a receipt. A guessed branch,
an unprepared endpoint and an unused explicit speed do not close a
positive row. Keep scalar and nonstructured F12 bindings unchanged.

The same expected-set program emits 34 mandatory refusal controls,
separately from nominal/alias/positive transitions. The six mixed-node
Gauss cases use both indexed shapes and all three supported profiles.
The outcome of the fractional probe must be `illegal-fractional-regime`.
The complete visit can succeed only by an eligible certified endpoint.
The other 28 controls bind high-only missing primitive data and
fatal-after-recoverable precedence in each physical provider class,
ordinary and compact at planning and actual visit, and spatial at an
actual visit only. Both controls deliberately demand an absent inflow
field, so the fatal boundary reason is `missing-inflow-data`. For the
precedence case require that an earlier scoped high site independently
resolves to a recoverable refusal and that the actual returned fatal
location is the later high site. The forced missing later field must
still take precedence in planning and in the actual stage path. This
is exercised from installed inputs and checked against the exact stage
and site data. CI compares expected versus declared and verified
refusal IDs separately and validates each expected reason or scoped
probe disposition. The pinned negative test removes the same
fatal-after-recoverable ID from both lists. A positive replay can only
close the mixed-node control with the required rejected probe record.

## Sources and alternatives

| Source | Result used and difference of hypotheses |
| --- | --- |
| Guermond, Popov and Tomas (2019), §7, Theorem 7.24 and Remark 7.25 | Symmetric convex limits control a conservative correction around an invariant-domain low-order state. Our check concerns the complete cell after simultaneous face changes and an explicit transported entropy budget. A bound on specific entropy alone does not establish that budget. [Paper](https://arxiv.org/abs/1807.02563) |
| Kuzmin, Hajduk and Rupp (2022), §§4.2–4.3, equations (4.14)–(4.18) and Remark 8 | Fully discrete entropy control needs a temporal term in addition to facewise Tadmor control. The first explicit stagewise criterion may degrade smooth accuracy. The implicit alternative requires a different integrator. Here the FE cell entropy change is checked directly and the Shu–Osher clock stays fixed. [Paper](https://arxiv.org/abs/2107.11283) |
| Wu (2026), §3, Theorem 3.3 and Proposition 3.5, §7 and §8.2, Theorem 8.4 | Riemann-average and positive quadrature arguments make reconstructed nodal entropy a principled weak upper budget under their hypotheses. Reuse the entropy flux, quadrature and weak-mean bindings. The proposed face blend enforces the weak mean criterion on the complete mixed transfer and does not apply EPO's active radial correction or claim its strong nodal inequality. [PDF v1](https://arxiv.org/pdf/2604.00301v1) |
| Fanizza and Renac (2026), §2.3, iterative invariant-domain limiting | Iterative conservative transfer correction motivates rechecking all affected cells. The invariant-domain criterion does not supply our local physical-entropy inequality or the measured order on these finite-volume reconstructions. [Paper](https://arxiv.org/abs/2605.08038) |
| Liu, Guo, Jiang and Sun (2026), Theorems 3.26 and 4.5–4.6, weak cell entropy and explicit SSP multistep | Their high-order result uses the analyzed DG operator and time method. It supports separating the projected-cell entropy inequality from an order result. The DG hypotheses and multistep integrator do not transfer to the present fixed FV/SSPRK method. [Revision 2](https://arxiv.org/abs/2603.27478v2) |
| Liu, Jiang and Zhang (2026), §2.3, compact explicit single-step DG | The paper supplies a separate warning about weak mean entropy in standard SSPRK3 DG, including violations at arbitrarily small positive CFL. This is not a counterexample for this FV provider, whose FE and replay hypotheses are checked directly. [Preprint](https://arxiv.org/abs/2610.30535) |

A criterion with zero allowance relative to the stage input and a
consistent entropy flux would be stronger wherever it is feasible.
It is retained as a reported diagnostic, with the sign judged by its own
interval. Spatial Tadmor inequalities on mean pairs do not establish
that fully discrete criterion. Requiring dissipation matching the
first-order update is stronger again on the frozen moving contact.
The exact tangent obstruction remains valid for that comparison.

For a simple case illustrating the difference, take two cells, scalar
entropy `u²/2`, states `(0,1)`, a zero physical flux, no boundary transfer,
and `dt/V=1`. Rusanov with rate one gives shared conserved transfer
`-1/2`, entropy transfer `-1/4` and first-order states `(1/2,1/2)`.
The zero high-order transfer leaves both states unchanged. Each total
cell entropy residual for the high target is zero. Its total entropy is
`1/2`, while the low-order total is `1/4`. This example illustrates the
criteria and provides a discriminating exact control, independently of
any measured Euler result.

## Frozen mathematical definition

For one FE visit let `U_i` be the stage input mean, `V_i>0` the cell
volume, `A_f` the oriented physical area, `σ_if` the signed incidence,
`h>0` the actual step and `η` the existing convex mathematical Euler
entropy with `γ>1`. Let `v(U)=Dη(U)`. The unmodified reconstruction fixes
nodes `Z_ij` and the already reviewed sample weights `w_ij>0`, with
`Σ_j w_ij=1`. These data, face geometry, EOS and stage time are fixed
before the factor trials. All states entering entropy evaluations must
be admissible. Use the same reconstructed nodes and quadrature for the
budget on every trial. The allowed entropy change is

```
Dη(Z | U) = η(Z) − η(U) − v(U) ⋅ (Z − U)
J_i = Σ_j w_ij Dη(Z_ij | U_i)
```

The supporting-plane inequality gives `J_i≥0`. The registered exact
`constant-reconstruction` identity requires every component of every
decoded node to equal the corresponding component of the anchored mean
`U_i`. Constant nodes away from that mean do not establish this identity. Require the registered ideal polynomial/slice moment
witness with the exact geometry and quadrature for this dispatch. Replay
regenerates the actual words. Independently validate the decoded moment
residual componentwise against `2^-40 max(1, |U_i^k|, Σ_j w_ij |Z_ij^k|)`,
using exact rational arithmetic on the decoded values. This is the
existing comparison scale applied as a precondition for trusting the
reconstruction record. The test is fixed for all cases. It contributes
zero to the entropy allowance and does not assign a cause to the decoded residual. A failed bound or wrong registered
moment/geometry witness refuses before budget evaluation. Subtract the
full measured signed mean correction even when the residual is tiny.
A common mean displacement can contribute at quadratic order. Keep the
measured defect in the receipt instead of treating its size as an
additional allowance. For an exact conservative quadrature it equals
`Σ_j w_ij η(Z_ij)−η(U_i)` by linearity. On exact decodes of binary64
samples, let `r_i=Σ_j w_ij Z_ij−U_i`. Record the ordinary entropy gap and
`v(U_i)⋅r_i` separately. The budget is exactly their difference. This
removes the affine defect in the decoded mean without changing nodes,
accepting a new fitted coefficient or treating the mean defect as a
positive entropy credit. For states in a compact admissible set and a
bounded Hessian `0≤D²η≤M I` on the segments, Taylor's theorem gives
`J_i≤(M/2) Σ_j w_ij ||Z_ij−U_i||²`. Smooth bounded reconstructions with
`Z_ij−U_i=O(cell diameter)` therefore supply an `O(h_mesh²)` allowance
per visit. This estimate gives neither high-order activity at critical
points nor a shock-convergence theorem.

### Independent relative-entropy evaluation and provenance

`EulerBoundary.entropy_directional` supplies the directional derivative
on the product pressure and entropy definitions.
`EulerBoundary.physicalEntropy_tangent` supplies the exact supporting
plane. Reuse these bindings in the product proof. For independent
recomputation, use the laboratory's verified closed form from
`PDEResearch.Euler1D.relEntropy_closed`, `hfun_nonneg` and `gfun_nonneg`.
The report and `STATUS.md` document its scope as an algebraic identity
on two admitted states. The verified lab package is
`pde-research-pkg8-ae6333678dc7.tar.gz`, SHA-256
`15be74c883dd6d3b2c46600e2e47f36fb1734b7c75fb754e7593f08badc4d60e`.
The extracted `EulerClosedForms.lean` SHA-256 is
`e4f9683c95a6c65b0fcb983f953c670de7042f6e081415e671adc0eb8fb28dd8`.
This is mathematical provenance and a read-only reference. The product
must check equivalence of the line embedding and the domain,
pressure, entropy and tangent definitions. It adds no lab dependency.
Use the existing laboratory mathematics without copying source absent
verified license and approval for that transfer.

For the 2D reference oracle, let `a=ρ_Z/ρ_U`, `b=T_Z/T_U`,
`T=p/ρ`, `s_U=m_U/ρ_U` and `s_Z=m_Z/ρ_Z`. The corresponding product
identity uses the sum of squares in the kinetic term.

```
Dη(Z | U) = (γ−1)ρ_U (a log a−a+1) + ρ_Z (b−1−log b)
            + (γ−1) ρ_Z ||s_Z−s_U||² / (2 T_U).
```

The 1D embedding is exactly the lab formula. In the native product
interval path retain the supported tangent and exact-decoded state
entropy evaluations, or the same closed form only under a checked
identity and with the same exact bound. This independent formula
makes a wrong sign on the affine correction or a temperature ratio
observable even in near-constant sampled cases.

### Paired physical and entropy transfers

For each face compute the existing low and raw high physical transfers
`F_f^L,F_f^H`. Use the same clocks, sites and requested Rusanov policy.
For interior and state-based boundary nodes use the existing consistent
Euler Rusanov entropy pair `Q=(q_A(L)+q_A(R)−a(η(R)−η(L)))/2`, with
`q_A(U)=η(U)(m⋅A)/ρ`. Sum the actual quadrature contributions using
the registered weights and integrate the exact checked oriented area.
For direct boundary laws use `Q_B=v(U_i)⋅F_B−ψ_A(U_i)` as in the
stage ledger, with the same anchored cell mean for both endpoints.
Integrate each entropy term once, using the existing native face weight
word and the exact physical area semantics of the face record. Volume
sample weights in `J` are the independently registered exact rational
weights. Store the two weight representations separately. The direct
term in the native comparator is recomputed from the applied transfer,
so its difference from the ideal affine value is reported and never
added again. This is a numerical boundary charge. Store it separately from the
physical advective entropy reference, the pressure force and the
existing mean-level F8 diagnostic. The latter remains available with
its original entropy variables and mean-based face terms. On an
impermeable wall physical advective entropy transport is zero, while
the charge can have either sign. With unit normal, `γ=3/2`, `ρ=p=1`,
`u_n=1/2` and realized wall pressure 2, the charge is `1/4` and
mass and energy transfer are zero. At an open direct law the
reference is `q_A(U_i)` at the owner anchor. The numerical charge is
consistent when the realized transfer equals the physical flux at that
same anchor. Store the difference with its sign. There is no separate
positive direct boundary allowance, preserving the zero direct-budget
convention. The wall invariant is zero conserved mass and energy
transfer with the realized pressure force. The
subsonic outlet applies prescribed pressure only to momentum.

For one factor `θ_f∈[0,1]` set

```
F_f(θ) = (1−θ_f) F_f^L + θ_f F_f^H
Q_f(θ) = (1−θ_f) Q_f^L + θ_f Q_f^H
U_i^+(θ) = U_i − (h/V_i) Σ_f σ_if F_f(θ)
R_i(θ) = η(U_i^+(θ)) − η(U_i) + (h/V_i) Σ_f σ_if Q_f(θ)
```

Use a common node/face record at the two interior incidences. Preserve
boundary patch identities and store both low and high participating
stage-law records on any mixed face. A fractional trial is eligible
only when the law and checked regime match at every participating
node, including direct versus state-based disposition. A factor equal
to zero or one uses the corresponding complete endpoint record. On
regime disagreement, test eligible endpoints and record the reason
for refusing fractional values. A direct law is a mixture of the two
realized transfers, with no reinterpretation as that law on a newly
interpolated exterior state. With subsonic outflow, both endpoint
momentum transfers contain the same prescribed pressure sample, so
its affine mixture keeps that coefficient and leaves energy unchanged
with respect to that datum. Two same-wall endpoint records preserve
both zero transports by affinity. Signed exterior entropy transfer
enters the criterion even with inward sign.

### Planning and endpoint failures

The low trial endpoint uses piecewise-constant stage means at the
same sites, quadrature and time as the corresponding high provider.
This is the low endpoint of the existing face blending mechanism, with
its weak-budget check. A standalone first-order run can instead use a
point rule and legitimately produce a different transfer. For example,
for a unit subsonic outlet with fixed owner data and prescribed
`p(y)=1+y²`, the three-point Gauss pressure contribution is `4/3` while
the point contribution is `5/4`. The original frozen activity test
continues comparing against the actual standalone first-order capture
with the same mesh and initial words. Report separately the transferred
difference from the same-quadrature low trial endpoint, the fraction of
nonzero factors and the fraction of applied high transfers. For both baselines use all finest-grid interior faces as denominator.
The inherited gate compares the applied and standalone first-order
conserved flux words at the original `2^-40` scaled tolerance. For the
additional same-site gate count a face only when its factor is positive
and the applied words differ materially from its recorded low endpoint
at that same tolerance. Require both fractions strictly above `0.9`.
Report positive-factor fraction separately. If the two activity fractions
disagree, both still have to pass. Use the exact pressure quadrature
example and a positive-factor case whose applied words agree with the
low endpoint within tolerance as negative activity controls. The full
all-zero factor vector is an explicit zero-high-activity fallback even
when a standalone first-order comparison differs due to quadrature.

For fixed prescribed `dt`, use the actual stage path directly. For CFL
fixed and adaptive policies the existing `prepare none` is a planning
visit at its recorded planning clock and stage input. Precompute only
valid endpoint geometry, raw and rate data at that clock. A certified
high-law or high-face inequality refusal may leave the valid low rate
as a provisional planning rate, with the original high reason recorded.
The planner never claims a weak-mean inequality or spends credit before
it has a step size. At every actual visit rebind case, stage label,
input words, time and geometry, recompute or validate the cache under
those exact keys, and apply the low guard and actual blended comparator
with the actual `dt`. Adaptive planning repeats at each new step. CFL-fixed planning records
one initial call and its one cached result. A CFL-fixed request with
zero steps retains the frozen behavior and performs no preparations or
updates. It emits no high-order activity and neither produces nor
references a plan entry. A stale planning error/rate/cache, or a changed
actual clock, must fail
replay. A first-order request with the new correction and out-of-scope
spatial selection retain explicit refusals.

Use these failure dispositions in both preparation and the actual pass.

| Condition | Disposition |
| --- | --- |
| Bad schema/EOS, missing required data even if demanded only by the newly resolved high branch, present nonfinite/invalid sampled data, missing stencil, invalid raw nodes or moment witness | Invalid. Refuse the visit or planning call at its actual point, including its original law or input reason. |
| Exact high sonic/stagnant open classification, failed high effective reflected pressure, or independently resolved high face constraint such as a positive entropy defect, with a fully available low law | High unavailable. Retain the precise high reason; planning may use the low rate, and the actual visit may choose only a certified complete low endpoint. Record genuine zero-high-activity fallback. |
| Preparation interval cannot decide face data, resource limit, stale geometry/case, fatal scheduler error, or low-seed invalid/violated/inconclusive | Propagate the precise non-success outcome with stage/site and the original evidence level. |
| Prepared pair rejects a fractional regime combination, a complete tentative cell constraint is violated, or a trial residual is interval-inconclusive | Reject that factor only. Retain the reason and continue only with independently admitted factors. Abort for any fatal failure rather than mapping it to a smaller-factor success. |

Evaluate site-eligibility in original incidence order for both the
planning and realized calls. Collect the result of every independently
resolvable high site before selecting a recoverable high-only outcome.
In particular, a known sonic, stagnant or positive-entropy refusal does
not mask any later fatal missing data, invalid datum, arithmetic or
resource failure. Select the first fatal cause in original traversal
order when one exists. If all inspected failures are high-unavailable,
retain the first such location and permit only the separately validated
low path. A resource exhaustion that makes site scanning impossible
propagates immediately. `incompatible-supersonic-inflow` is a fatal
invalid boundary datum. Run all standard finite/state/boundary checks
on legacy speed as well. Its existing native coefficient has no selected
F7 defect certificate, and a high policy `positive-entropy-defect`
refusal can arise only under a selected checked policy. Do not invent
that check for historical legacy speed. A selected policy uses its
existing preconditions, wave bound and defect test on each applicable
actual pair. Abort fatal errors in the whole-vector check and in every
dyadic trial before accepting any different factor. Share the existing
face preparation and mathematical validation kernels, with verdict
collection only where both endpoints are being assessed.

Use the existing shared search and its 24 dyadic refinements. Introduce
an explicit recoverable/fatal disposition at the validator boundary so
a fatal problem stops the pass. Keep the existing strict selector's
operation order and outcome semantics. Test an all-zero feasible pass,
a valid low seed paired with an exactly sonic/stagnant or positive-entropy
high refusal, a changed open regime demanding absent data, and a Gauss
face where distinct nodes resolve conflicting regimes. A plan with a
provisional low-only rate still needs the actual zero-credit guard.

### Acceptance of one cell and composition

Admit a tentative factor vector precisely when every participating
cell satisfies `ρ(U_i^+)>0`, `p(U_i^+)>0` and `R_i(θ)≤J_i`. The
admissible ideal-gas set is convex. The map from the factor vector to
`U_i^+` is affine, so the exact-real residual is a convex function of
the factors on that domain. Independently validate the low seed using
the existing conditional weak budget and the complete comparator.
Evaluate the reconstruction and moment witness before constructing
credit. Inadmissible or nonfinite raw nodes, missing stencils, broken
moments and invalid input data refuse this correction. A mathematical
high-face preparation refusal after a valid moment and raw-node check,
such as an ineligible open regime on a reconstructed site or a
rejected reconstructed two-state entropy condition, can leave a
certifiable complete low endpoint. In that case explicitly record the
high refusal, the actual low applied method and the reason. The low
endpoint must satisfy the complete zero-direct weak and admissibility
checks without spending reconstruction credit. Count that result as a
recorded fallback, never as high-order activity. If low fails or is
interval-inconclusive, preserve the precise refusal outcome. Propagate
invalid high preparation data, resource exhaustion, and a high preparation
interval that cannot classify its law or state. During factor search an
inconclusive residual cannot authorize that factor. Preserve the trial
status even if a different factor independently passes. For a face with valid endpoints, factor zero
or one names the actual applied endpoint, even if the prior strict
metadata retained high node records. Mixed node-level regimes bar
fractional trials when any low/high site pair differs. Use actual
low/high checked native face rates, and their maximum as the planning
and conservative visit rate when both are available. When only the
certified low endpoint is used, check its native rate. Neither the CFL
nor the stage time can be waived by the entropy budget.

When eligible, try all high factors first. Otherwise follow the
existing oriented face-factor pass and its frozen dyadic probes. Each
proposal is checked against the entire tentative incident update in
both affected cells. After the pass check every cell using the same
ordered scatter. Report the first failing cell, stage, budget and
precision on each discriminating failure. The finite search does not
promise the optimal feasible factors or use individually accepted
corrections as a proof about their simultaneous sum. Fractional
boundary legality is checked in addition to the convex residual.

Multiplying the accepted inequalities by `V_i` and adding them
cancels the paired oriented interior entropy transfers exactly. Thus

```
Σ_i V_i (η(U_i^+) − η(U_i)) + h Σ_boundary Q_f(θ) ≤ Σ_i V_i J_i.
```

The same scatter gives `Σ_i V_i(U_i^+−U_i) = −h Σ_boundary F_f(θ)`
componentwise, and provides the corresponding local identities and
patch contributions. For the ideal Shu–Osher convex combinations,
Jensen gives the corresponding one-step bound using the effective FE
weights `1`, `(1/2,1/2)`, and `(1/6,1/6,2/3)` for FE, SSPRK2 and
SSPRK3. Use the existing actual stage clocks and FE step lengths.
Accumulate each FE allowance once with its tableau weight. Keep the
measured unbudgeted residual and the allowance separate. The reported
upper bound is a bound on entropy change plus the signed numerical
boundary term. To bound mean change alone, subtract a lower enclosure of
the boundary term on every physical boundary, including an impermeable
wall whose numerical charge can be nonzero. In a closed case with zero boundary charge, require a
nonpositive bound to report mean entropy nonincrease. In an open
case any claim about mean entropy alone subtracts the signed boundary
term using the corresponding outward enclosure. The passing single-face
proposal in the three-cell example increases total mean entropy by
`1/4` within local allowances. The rejected two-face proposal would
pass the global allowance alone (`3/4≤27/32`). Preserve both tests.
Under uniform smoothness bounds and `O(h_mesh^-1)` visits on a fixed
time interval, the `O(h_mesh²)` allowance per visit alone yields only
an `O(h_mesh)` cumulative upper allowance. It supplies no accuracy or
activity result for the spatial witness.

A separate exact joint-overdraw control uses three scalar unit cells,
`η(z)=z²/2`, input means `(1,1,1)`, unit time, two oriented interior
faces `0→1` and `1→2`, and no exterior transfer. The low pairs vanish.
The high conserved and entropy transfers are both `(1/2,−1/2)`.
Each cell has equal weights on the two nodes `1−3/4` and `1+3/4`,
so `J_i=9/32` and all these quantities are fixed before the probes.
One face at full strength increases the middle mean to `3/2` and
produces entropy residual `1/8` after signed transport, within budget.
Both high faces together produce middle mean `2` and residual `1/2`,
which exceeds the budget by `7/32`. All updated states are positive.
This checks the shared-cell verification algebra under arbitrary paired
scalar transfer records. Euler controls must obtain their pair records
from the actual Rusanov and boundary providers.

### Conditional compatibility with an unlimited smooth target

For a smooth exact solution with entropy equality, let `M_i(t)` be its
cell mean and let `J_i^phys(t)=avg_i η(U(t))−η(M_i(t))`. Let `Q_f^avg`
be its exact outward entropy transfer averaged over the FE interval.
Integration of the smooth entropy equality on the fixed control volume
gives

```
η(M_i(t+h)) − η(M_i(t)) + (h/V_i) Σ_f σ_if Q_f^avg
  = J_i^phys(t) − J_i^phys(t+h).
```

This explains why the proposed projection-based budget has room for a
smooth high-order target without matching the entropy reduction of a
first-order Rusanov update. For a numerical unlimited proposal define
the diagnostic discrepancies `ε_R=|R_i(1)−(J_i^phys(t)−J_i^phys(t+h))|`
and `ε_J=|J_i−J_i^phys(t)|`. An admissible unlimited proposal passes
this cell's exact comparator whenever `ε_R+ε_J ≤ J_i^phys(t+h)`.
The diagnostic does not alter `J_i` or the algorithm. It is not a
computable production requirement involving the exact PDE solution.

For the 1D smooth contact at constant pressure one,
`η(U(ρ))=γ ρ log ρ`. If density is bounded above by `ρ_max` and its
spatial derivative has fixed sign and magnitude at least `m` over
one cell of length `ℓ`, Jensen with curvature `γ/ρ_max` yields
`J_i^phys ≥ γ m² ℓ²/(24 ρ_max)`. Indeed the density variance is
`(2ℓ²)^-1 ∫∫ |ρ(x)−ρ(y)|² dxdy`, and the derivative bound controls
it from below by `m²ℓ²/12`. The exact mass integral and fixed geometry
supply the same normalization on both sides. The sufficient condition
may fail near critical points, shocks or a large FE time defect.
This conditional comparison supplies no global percentage of accepted
faces. That percentage and the order are fixed campaign gates, and
the inequality remains the separate mathematical claim.

## Native evidence and bindings

Keep finite arithmetic in the backend. The exact-real statements
speak about paired `F,Q`, the transition and the declared premises.
For executed binary64, recompute `R_i` on the decoded input and
actual output states. For a direct boundary evaluate `v(U_i)⋅F_B−ψ_A`
with the actually recorded transfer word. Separately enclose its
arithmetic deviation from the exact-affine `Q_B(θ)`. State-based
entropies use the anchored low/high face records and exact selected
dyadic factor. The comparator accepts an upper enclosure of
`R_i−J_i` only if it is nonpositive, including the arithmetic in
actual stage states. Use exact identities only when their premises
match. Coincident conserved-transfer words alone do not establish
coincident entropy budgets. For rounded RK combinations record and
bound the actual convex-combination defect, transport it with the
same tableau weights and keep it separate from `J`. Against the exact
rational intended convex coefficients, the SSPRK2 combination defect
has weight one. For SSPRK3 the intermediate and last combination
entropy defects have weights `2/3` and `1`, respectively, in the final
comparison. FE stage allowances `(1,2,4)` combine to `19/6` by the
existing weights. Report one-sided defect enclosures and the separate
componentwise rounded scatter and combination residuals. The direct
boundary arithmetic deviation is counted once in the actual native
charge used for the comparator. The native conservation identity
reports rounding residuals of the realized update. The shared transfer is still one binary64 vector at both
interior incidences, and exact-real conservation keeps its proof.

Reuse `NativeWeakBudget.NodalEntropyData.value` and its interval soundness,
`PhysicalReport.sampleWeights`, `physicalEulerEntropy_convex`, the
supporting tangent used in `BlendBalance`, the signed scatter and
`blended_advance_signed_balance`, `FaceFactorPass.faceFactorPass`,
`NativeFaceBlend.blendTransfers`, the existing patch law and clock
checkers, and the native entropy precision ladder. Inspect and preserve
the protected driver and arithmetic source transitions. Any required
change to a pinned source needs an explicit exact transition review. The new Lean
obligations are the relative-entropy/Jensen equivalence with decoded
mean correction, the joint convex constraint, common signed entropy
scatter, its FE and tableau composition, and the interval inclusion
for the actual paired face and sample residual. Reuse the sample and
entropy cache, changing only the supplied validator for the face
factor pass. Keep the strict trial functions and their accepted
statements available. Use the existing driver and replay dispatch.

Add result IDs `F9-BLEND-RECON-BUDGET`, `F9-BLEND-RECON-FE`,
`F9-BLEND-RECON-SSP`, `F9-BLEND-RECON-NATIVE` and `F9-BLEND-RECON-CAMPAIGN`.
Version the new correction record with raw sample and face-pair
identity, entropy bounds and pretrial precision, selected factors,
realized states and branch records, `J`, its affine correction,
physical transfer checks, patch entropies, local and composed
residuals and round-off terms. Use a separate FE `reconstruction_blend` record with version `1`.
Its field groups and encodings are fixed below. Keep the existing
`face_blend_checks` semantics and its predecessor regressions.

| Record fields | Meaning and encoding |
| --- | --- |
| `schema_version`, `status`, `requested`, `applied`, `failure` | Integer version 1. Requested correction `blend-reconstruction`. Applied `face-blended` or an explicit `first-order` fallback. Success or fallback status. A fallback receipt includes reason, stage and face/cell location where known. Invalid, violated, inconclusive and resource refusals use the outer exit/report convention. |
| `time_word`, `dt_word`, `gamma_word`, `sample_weights`, `raw_samples` | Current stage clock, FE dt and EOS binary64 words encoded as decimal strings of the underlying unsigned bits. Positive normalized weights are exact rational strings. `raw_samples` identifies the stage's ordinary raw columns and rows, in existing order, with contents covered by the visit digest. |
| `interior`, `boundary` | Ordered face arrays using existing IDs. Each entry binds owner, neighbor or patch, exact area/weight words, common dyadic `factor`, eligible endpoints, endpoint law and speed records, applied law or mixed disposition, endpoint/applied integrated conserved transfers and planning rate. An unavailable high endpoint remains explicit. Wire quantities are oriented from interior owner or out of domain. |
| `entropy_pair`, `physical_advective_reference`, `direct_charge`, `arithmetic_difference` | The paired entropy transfer is one shared outward scalar interval per face, in integrated flux units before multiplication by dt. At a direct law, record the mean-anchored charge on the applied native transfer and its separately enclosed exact-affine deviation. Physical advective reference is zero on wall, the anchor `q_A(U)` on direct open faces, and separate from the numerical term. Do not copy direct charge into a physical advective field or charge it twice. Interval endpoints are exact dyadic strings with stated precision. |
| `cells`, `patches` | Cell order follows mesh order. Record exact rational decoded moment residual, raw entropy gap, signed affine correction, `J`, unbudgeted residual, `R−J` and its checked margin, actual output words and positivity bounds. Store entropy terms as exact dyadic interval endpoints with precision. Patch rows preserve ownership, oriented paired entropy totals, direct numerical charge and the physical advective reference with their distinct units. |
| `combination_entropy_check`, `reconstruction_blend_total` | Separate pure-combination and completed-step fields. Exact intended tableau coefficients, actual output words, weighted input entropy, one-sided rounded convex-combination defect, component residual, weighted patch contributions and cumulative `J` and computed bound. No invented fresh sample allowance in a pure combination. |

The required keys are exact in version 1. `reconstruction_blend` is
present only on accepted FE visits with the new correction. Its required
keys are `schema_version`, `status`, `requested`, `applied`, `failure`,
`time_word`, `dt_word`, `gamma_word`, `sample_weights`, `raw_samples`,
`plan_ref`, `selection_reason`, `low_seed_check`, `interior`, `boundary`,
`cells`, `patches`, `endpoint_speed_evidence`, and `trials`. `requested` is `blend-reconstruction`. `status` is `blended`
when any selected factor is positive, or `fallback` for an all-zero
selection. Material activity is a separate transfer-difference check. `applied` is `face-blended` or `first-order`. `failure` is null
when both endpoint preparations succeeded, or
`{class,reason,label,face,node,patch}` for a retained high-unavailability
record, with null for unknown location keys. `selection_reason` is `all-high`, `face-limited`, `all-zero-certified`,
or `high-unavailable`, including an all-zero search with a null high
failure. The ordinary and compact `run` body has a single ordered
`reconstruction_blend_plans` array for this correction. A record is
`{id,kind,step,label,time_word,input_sha256,rate_words,high_failure}`.
`kind` is `fixed-initial` or `adaptive-step`, `label` is the actual
planning label zero, and `high_failure` is null or the same located
failure object as in the FE receipt. Prescribed and CFL-fixed-zero
schedules have an empty plans array and always use a null `plan_ref`.
Fixed CFL visits refer to the only `fixed-initial` record, without
claiming its input or rates are their own later values. An adaptive
visit refers only to the plan for its enclosing step. The actual
visit record always carries its own clock, inputs and checked rate.
Plan entries and evidence usage are included in the run replay digest.

`low_seed_check` keys are `{status,dt_word,input_sha256,cells}`.
Accepted status is `verified`. Each ordered cell is
`{cell,density,pressure,zero_credit_residual,output_words}` using exact
rational density and pressure, the low decoded state words and the
same interval encoding used for paired residuals.
`raw_samples` is the fixed object `{columns:"raw_column_samples",
rows:"raw_row_samples"}` referring to these arrays in the ordinary
stage; an unused row direction is the empty array.

Each ordered oriented face row has required keys `face`, `owner`,
`neighbor`, `patch`, `area_words`, `face_weight_words`, `factor`,
`disposition`, `low`, `high`, `applied_transfer_words`,
`accepted_rate_word`, `paired_entropy`, `physical_advective_reference`,
`direct_charge`, and `arithmetic_difference`. `neighbor` is null at the
boundary and `patch` is null in the interior. `disposition` is `low`,
`high` or `mixed`. Both endpoint objects have
`{status,transfer_words,rate_word,node_records,failure}`. An available
endpoint has `status="available"`, null failure and ordered
`node_records` of `{site_word_pairs,rate_word,law,regime,fields,trace_ref,speed_ref}`.
The law, regime and sampled field values use the existing F8 canonical
spellings. `trace_ref` selects ordinary raw or input state words. Its keys
are `{source,owner,neighbor,node}`. `source` is `raw` or `stage-input`,
`node` is the canonical site ordinal, `owner` and `neighbor` are
geometry-indexed occurrences with a null neighbor at a direct law.
For raw nodes resolve the stage's exact coordinate groups through the
oriented face-site map. For a state-based boundary use the bound
exterior data in the face node record. `speed_ref` is
`{source,rate_word,selection_ref}` with null selected evidence for
ordinary legacy or direct boundary and the matching F7 face evidence
reference for explicit checks. Fixed strings for `source` are `legacy`,
`selected`, and `direct`. Endpoint trace and evidence references must
point into the same actual visit and may not refer to an unused
endpoint elsewhere.
Exterior state comes from its bound resolved boundary record; direct
law has no invented exterior state. On an unavailable high endpoint
`status="unavailable"`, all three transfer/rate/node fields are null
and `failure` is the located high reason. Reuse shared stage state and
site arrays through these references. Do not copy complete state tables
or high quadrature ledgers to every face. `direct_charge` and
`arithmetic_difference` are null except for direct boundary records.
`physical_advective_reference` is null on interior faces, zero for
impermeable walls, and `q_A(U_i)` at the actual owner mean on any
open or state-based boundary. It is an anchor diagnostic separate
from the paired numerical entropy flux. An interval has required keys
`{lower,upper,precision_bits,witness,identity_id}` using canonical
exact rational endpoints. `witness` is `outward-interval` with one
of the four precisions and null identity, or `exact-identity` with
null precision, equal exact endpoints and one of the checked IDs
`constant-reconstruction`, `same-entropy-record`,
`zero-direct-charge`, or `identical-combination`. `constant-reconstruction` requires every
decoded sample in the weighted group to equal the same anchored cell
mean componentwise. Constancy of samples at another value or meeting
the mean tolerance is not that identity. With `γ=3/2`, base
`(1,0,0,2)` and every node `(1+2^-42,0,0,2)`, the moment threshold
passes and the Bregman budget is strictly positive by the exact
closed form. Use this discriminating example. For every identity
claim recompute its exact algebraic hypotheses, including input and
clock. `same-entropy-record` requires both entropy provenance
and transfer/argument identity. Equal conserved flux words are
insufficient. Independently test the Euler diagonal pair states
`(1,2,0,4)` and `(2,2,0,7)`, `γ=3/2`, with the same conserved
flux `(2,5,0,10)` and different entropy fluxes. Recompute the same paired (Q) only once per face
for both incidences. Preserve canonical record order.

`endpoint_speed_evidence` contains one canonical target for each
selected-policy two-state node on every available endpoint, including
an endpoint used only as a proposed trial. It is an array in order
low then high, interior then boundary, and native face and node
order. Its entries are
`{endpoint,location,face,node,policy,rate_word,selection_sha256}`.
`selection_sha256` covers Lean `Json.compress` UTF-8 bytes with no LF
for the full existing `selectionJson` of the actually calculated F7
certificate with its endpoint states, area, EOS and policy. The
endpoint's `speed_ref.selection_ref`, when present, is exactly
`{endpoint,location,face,node}` into this table. It must match the
owning endpoint and canonical node even when the applied stage chose
its opposite endpoint. Legacy and direct laws have null `selection_ref`
and neither supplies a selected certificate. An unavailable high
endpoint supplies no table entries. Reuse shared raw/low state arrays
through the references. Replay reconstructs the complete uncompressed
endpoint certificate from those exact states and fields and checks its
hash and rate. The independent reader checks the actual pair's sound
bounds, policy and reason against those same bound inputs. Keep the
F7 payload committed without duplicating complete state/certificate
tables in the report. Swap two low/high selected references and
certificates while holding the applied words unchanged, then rehash.
Reject the swapped identity even on an all-zero visit where both
endpoints are available. Also delete the unused high certificate and
reject the omission. Compact comparison derives the same complete
ordinary certificate table through its visit digest and replay.

`cells` entries are `{cell,decoded_mean_residual,raw_entropy_gap,
mean_correction,allowance,unbudgeted_residual,budget_residual,output_words,
density,pressure}`. Mean residual, density and pressure are exact
rational strings (mean residual is a component array). Entropy values
occupy the interval objects. `patches` entries are
`{patch,conserved_transfer,paired_entropy,direct_charge,
physical_advective_reference}` in patch order with exact decoded
conserved components and interval entropy totals. `trials` carries `{scope,face,factor,status,reason,comparison}` in
actual probe order. `scope` is `all-high` with null face and factor 1,
or `face` with the original oriented face reference and the actual
tested dyadic factor. Accepted status is `passed` with null reason.
Recoverable tokens are `violated`, `interval-inconclusive`, and
`illegal-fractional-regime`, with the original reason retained.
A fatal experiment uses the failure envelope without a successful
trace. If high preparation is unavailable before the whole-vector
probe, record the located `failure` and an empty trial list, and
independently certify the low seed.

For each probe freeze the required `comparison` keys
`{kind,label,factors_sha256,cells_sha256,representative,location}`.
`label` is the enclosing actual FE label. `factors_sha256` binds
the canonical exact candidate factors in original interior then
boundary order. Before a whole-vector probe this is all ones. The
face pass starts at zero and, after each completed face, commits its
last accepted factor. Each probe overrides just that face with its
logged dyadic trial, while earlier accepted faces remain in effect.
The exact candidate vector can therefore be regenerated. Its wire form
is a JSON array with one string per factor in that order. Write each
factor as the reduced rational string `numerator/denominator`, with a
positive denominator, base-ten digits without leading zeros, no signs,
and explicit `0/1` and `1/1` for the endpoints. Hash the resulting Lean
`Json.compress` UTF-8 bytes with no LF. For example, the vector containing
zero, one half, and one hashes the literal bytes `["0/1","1/2","1/1"]`.
`kind` is `cells-checked` when the signed cell comparator was reached,
or `regime-refused` when the legal-branch test refused before it.
`cells_sha256` binds the canonical ordered list of actual inspected
cell rows using Lean `Json.compress` UTF-8 and no LF, with one row per
visited cell in source order. The independent reader reconstructs
all applicable affected cells, or the whole vector for `all-high`.
Each row has `{cell,stage_label,density,pressure,allowance,
unbudgeted_residual,budget_residual,witness,reason}`. Exact density
and pressure use rational strings. All available numerical terms use
the existing interval format, and uncomputed terms are null. A failed
interval records its attempted precision in `witness`, with the same
first refused cell and original reason. `witness` has exactly
`{kind,precision_bits,identity_id}`. `kind` is `outward-interval`,
`exact-identity`, `interval-inconclusive`, or `admissibility-refusal`.
The precision is a ladder entry for interval outcomes or null for
an exact identity or exact admissibility refusal. The identity ID
is nonnull only for a checked exact identity. `reason` is null for
an accepted comparator row and retains the actual failure otherwise.
`representative` embeds the full first failing row for a failure,
or the accepted row with largest upper bound on the budget residual,
ties broken by least cell index. For a checked comparator `location`
is the exact object `{cell}` naming that row. For `regime-refused`, `cells_sha256`
and `representative` are null and `location` is the first mismatched
boundary incidence `{face,node,patch}`; no cell budget was invoked.
Preserve the complete probe facts by that canonical comparison digest
without expanding redundant full-cell arrays into every trace.
Independent verification follows the prior selected probe prefix and
recomputes the actual tested residuals, not the final vector's cell
rows. Mutate the documented cell or precision of a failed all-high
probe while leaving its final cell row unchanged, and mutate a proof
of exact accepted comparison to a different witness. Rehash and
verify the refusal on ordinary and regenerated compact/expanded data.

Place `combination_entropy_check` only in pure-combination ordinary
visits, with keys `{label,coefficients,input_word_digests,output_words,cells}`.
Each cell has `{cell,weighted_input_entropy,output_entropy,entropy_defect,
component_residual}`. The signed defect is actual decoded output entropy
minus the weighted entropies of the exact bound input words using the
intended rational coefficients. The component residual is actual
output minus the intended weighted input components, using exact
rational arithmetic. The step combination entropy defect is the
volume weighted and tableau-weighted sum of these signed local
defects, enclosed outward with its own upper bound. Place `reconstruction_blend_total`
only in the enclosing step record, with keys `{weights,allowance,
paired_patch_entropy,direct_numerical_charge,component_residual,
combination_entropy_defect,entropy_upper_bound}`. Retain the step total
and the existing compact visit projection. The new detailed FE and
combination records are committed by the complete visit digest and
regenerated on compact replay and expansion. Compact evidence grades
temporal comparison, and ordinary or spatial evidence grades the full
activity and order study. Check deletion of each required nested
category with a rehashed otherwise correct trace. Include rehashed deletion or substitution of the planning/plan use,
located high failure, all-zero selection reason, low-seed check,
identity witness, whole-vector probe scope and pure-combination
rounding record. Verify the same fields through regenerated compact
visits and expansion. Existing report schemas for old correction
selections keep their field sets.

Bind the existing case, geometry and executable identities in the
outer envelope. Compact replay regenerates and binds
these fields with its complete visit digest and ordinary expansion.
The independent reader recomputes the anchored samples and moment
residual, paired entropy flux and directed scatter, endpoint eligibility,
clock, actual update words, signed local inequality and SSP arithmetic
terms, without relying on the production reason or margin as its proof.
Rehash a mutation that changes only an entropy-pair field with unchanged
conserved transfers. Also mutate an applied branch, duplicate a charge,
change a WENO interior node and alter a required moment coefficient.
Any metadata describing a native balance must distinguish an actual
measured residual from an exact-real theorem and a rounding bound.

## Controls and resource gates

- Reproduce the original strict negative, `blend_global_positive_tangent`,
  the 1D and 2D simultaneous overdraw and the existing four-grid
  measurements. Preserve original diagnostics and the old selector.
- Algebraic controls use constant/quadrature reproduction, nonzero decoded
  mean residual, weight error, changed signs, zero dt, pressure or
  density on the inadmissible boundary, invalid raw entropy nodes and
  a low seed failing its weak condition. Exercise simultaneous incident
  overdraw under the new comparator in an exact example prior to native
  target runs. Mutate J or omit its mean correction, change a single
  applied factor, replace a seed, alter or duplicate one patch entropy,
  mismatch the chosen branch or stage clock, and rehash a report.
  The independent checking path must reject every wrong trace.
- Positive installed controls use both reconstructions in both
  dimensions with nonconstant states. Exercise all applicable correction
  cross-products, and include exact pressure-wall and active open
  boundary checks, nonconstant far-field data with SSPRK3 stage times,
  changed active factors and fewer than all factors equal to one on a
  discontinuous feasible case. Reject incompatible evidence and
  options. Cases outside the advertised admissible premises must
  refuse or report the explicitly bounded outcome.
- Keep the original frozen smooth inputs and the 16, 32, 64, 128 grid
  sequence, the existing independent analytic residual, the two-layer
  boundary split and the original decoded-transfer tolerance. Require
  more than 90 percent changed interior transfers at the finest grid
  for each method and dimension. Interior and boundary slope floors
  remain 1.75/1.5 for MUSCL and 3.5/3.0 for WENO-JS5. Require decreasing
  finest-three resolved residuals above `2^-40` and use the inherited
  fit procedure. Run equal-time controls
  at the original physical time and step sequence with the established
  same-method comparison functional. Derive only its method-specific
  FE scale by the existing formula and record it before the time runs.
  Keep the tagged F6 mobile shock, shock-tube and contact, the 64-cell
  near-vacuum test and the frozen F8 vortex and uniform controls described
  in the experiments contract. Shock, contact and vortex outcomes are
  measured with margins and actual statuses. Keep the stationary
  zero-direct-allowance pressure-outlet witness, including its refusal
  at 9/8 and equality at 1. Keep the 59 F6, 44 F7 and 54 F8 regression
  rows at the applicable integration or release level. The frozen inputs
  are the acceptance data regardless of the diagnostic outcomes.
- Keep 160/320/640/1024 bit native interval escalation. Use the existing
  600 s and 4 GiB no-swap limits for focused installed runs, and the
  spatial 3600 s and 8 GiB no-swap capture/replay limits, 64 MiB inputs
  and 384 MiB persisted output. The long spatial allocation follows the
  frozen 32²/64² rule before the 128² execution, with both time and memory
  projections separately below 90 percent for capture and replay. The
  ordinary and compact report limit is 64 MiB payload plus one LF, with
  at most 256 executed steps and the applicable geometry limits. The
  compact common-time witness uses the inherited 8×8 inputs and dyadic
  dt sequence at `T=1/8`. Keep the prior strict and EPO FE scales. Pin
  the new method's own verified FE spatial scale by the inherited formula
  before its time runs. The FE scale is `T` times the volume-normalized
  density residual error of the same method and correction's verified
  initial FE visit. Require the successive common-time final density
  differences to be strictly less than one tenth of that scale under
  the inherited stop rule. Grade the common-time comparison from compact
  replay while grading spatial order and activity from full stage/spatial
  records. Reuse the 3600 s and 8 GiB no-swap caps separately for long
  compact capture and replay, and the 64 MiB JSON plus one LF expansion
  cap. Preserve the 256-cell indexed ordinary/compact limit, and the
  spatial 128-per-axis and 16,384-volume caps. In the 32²/64² allocation
  gate take the larger of linear cell-count scaling and the fitted
  exponent for each time and memory metric separately.
  Preserve exact distinctions between an
  invalid input, violated inequality, exhausted budget and
  inconclusive interval. Any future scope change needs a separate
  reviewed amendment before inspecting final target results.

The amendment needs an independent source-derived matrix covering the
new correction in both directions. Require native positive and negative
rows, exact candidate bindings and an independent recomputation of a
nonconstant cell, direct-wall and open transport, one joint overdraw,
actual degree retained and all inherited acceptance thresholds. Request the official read-only FREEZE on this exact scope before
changing the solver. Use Claude Opus 5.5 medium when available, or the
authorized `codex-poli` Sol 6.2 medium independent fallback while Claude
is unavailable. The mathematics does not imply the
frozen numerical thresholds. A failure at those thresholds remains a
milestone impediment with its actual counterexample.

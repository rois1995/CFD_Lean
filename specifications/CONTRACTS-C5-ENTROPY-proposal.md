# C5: fully discrete entropy for periodic Burgers

Freeze the scientific contract for workstream 3 on develop baseline
`b251de460eeadd2ef8a117d57d071fa8fde43a9d`. The [result map](CONTRACTS-C5-ENTROPY-results.json)
proposes a local and global first-order theorem, the first-order SSP
extension, and a checked global high-order path. The
[standing authorization](../reviews/Standing_Authorization.md) applies
after the independent freeze.

## Principles compliance

The [accepted Burgers B4](../reviews/Burgers-B4/Acceptance.md) scalar
entropy pair, Tadmor flux and two-point defect supply the algebra.
Use the [periodic finite-volume geometry](../CFDLean/Exec/FV/Mesh.lean),
[model and transfer](../CFDLean/Exec/FV/Instances/BurgersPeriodic.lean),
[spatial profiles](../CFDLean/Exec/FV/SpatialCompatibility.lean), and
[shared tableau](../CFDLean/Exec/FV/Tableau.lean) for the executed
one-dimensional routes. Keep the compatible scalar Rusanov arithmetic.
Reconstruct and evaluate each candidate face through its existing shared
profile. If the criterion needs access to a transfer, factor its selection
from the shared path and prove the prior profiles equal before using it.
The new checker does not use a separate solver.

Follow [principles 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17 and 18](../roadmap/PRINCIPLES.md)
and [kernel and geometry sequencing](../roadmap/SEQUENCING.md).
Conservation uses a single shared transfer per face. The local entropy
flux is tied to the first-order cell states. Exact-real properties,
rational controls and observed binary64 defects have distinct bindings.
No convergence to the PDE is claimed.

| Design change submitted for freeze | Proposed disposition |
| --- | --- |
| Fully discrete scalar inequality in the existing entropy layer | Extend B4 with the exact quadratic time remainder and periodic sum. |
| Periodic Burgers bindings in `Contracts.Entropy` | Reuse the shared periodic array geometry, Rusanov model and spatial profiles. |
| Shared transfer access if required by the high-order criterion | Require profile equalities and an independent amendment for affected frozen pins. |
| Checked FE callback through the existing tableaus | Offer exact execution as an explicitly selected callback. Keep the existing fv1d dispatch and output. |
| Independent Fraction oracle | Use it only as test evidence. |

The proposal requests no no-copy exception. It adds no model or mesh instance.

## Claims and hypotheses

### C5-FE — First-order cell and total entropy

Use a positive-width uniform periodic cell grid of size `n ≥ 1` with
`dx > 0`, real cell means `u_i`, a common step `dt ≥ 0` and
`λ = dt/dx`. Indices wrap. Face `i` runs from `i` to `i+1`. Set
`f(u)=u²/2`, `η(u)=u²/2`, `q(u)=u³/3` and `ψ(u)=u³/6`.
The face speed is `α(a,b)=max(|a|,|b|)`; the mass flux is
`F(a,b)=(f(a)+f(b))/2−α(a,b)(b−a)/2`.
Use the already accepted B4 entropy flux
`Q(a,b)=(a+b)F(a,b)/2−(ψ(a)+ψ(b))/2`.
Prove its compatibility with `q` on equal states using B4's consistency.

Let `F_i=F(u_i,u_{i+1})`, `Q_i=Q(u_i,u_{i+1})`,
`α_i=α(u_i,u_{i+1})` and `v_i=u_i−λ(F_i−F_{i−1})`.
Require the explicit per-cell condition
`λ(α_{i−1}+α_i) ≤ 1/3`. Prove, with that condition at cell `i`,
`η(v_i)−η(u_i)+λ(Q_i−Q_{i−1}) ≤ 0`. Under the condition at all
cells, prove `E(v) ≤ E(u)` for `E(u)=dx Σ_i η(u_i)` and conserve
`dx Σ_i u_i`. The equality case at the bound is included.

A proof route reuses B4's cell entropy identity and two-point
Rusanov defect. Its nonnegative interface dissipation
`D_i = ψ(u_{i+1})−ψ(u_i)−(u_{i+1}−u_i)F_i` satisfies
`D_i ≥ α_i (u_{i+1}−u_i)²/3`. Use the one-sided estimate
`|F(a,b)−f(a)|, |F(a,b)−f(b)| ≤ α(a,b)|b−a|`
and the weighted Cauchy bound
`(F_i−F_{i−1})² ≤ (α_i+α_{i−1})(α_i (u_{i+1}−u_i)²
+ α_{i−1}(u_i−u_{i−1})²)`.
The exact quadratic remainder
`λ²(F_i−F_{i−1})²/2` is then dominated by the dissipation.
Neither bound divides by a face speed. Face speed zero and constant data
are included. The theorem covers the first-order shared step via
`uniformBurgersFirstOrder_apply` and exact-real transfer equality.

### C5-SSP — Local and total first-order SSPRK2/3

Require a uniform width `dx > 0` and a timestep `dt ≥ 0`.
Use the identical spatial action and the existing autonomous
`ssprk2Tableau` and `ssprk3Tableau`. Check the C5-FE condition at
every actual FE input for this `dt`. For SSPRK2 the two FE inputs are
`u` and `FE(u)` and the local entropy balance uses the weighted face
flux `[Q(u)+Q(FE(u))]/2`. For SSPRK3 the third FE input is
`w = 3u/4+FE(FE(u))/4` and the face flux is
`[Q(u)+Q(FE(u))]/6+2Q(w)/3`. The local inequality has the same
orientation and convention as C5-FE, with the respective effective
flux and the final tableau state. Derive it by quadratic convexity at
the actual blends. Sum periodically to prove total entropy
nonincrease. Prove conservation through those blends. A guard for
the first-order checked path must report the first failed FE input
by its tableau instruction/output slot. It must not infer the later
conditions from the initial check. These are fully discrete claims.
The B4 semidiscrete result stays separately catalogued.

### C5-HO — Checked high-order steps, counterexamples and fallback

Consider unmodified periodic van Leer MUSCL and WENO-JS5 (positive
regularization), each composed with the existing Rusanov and SSP
building blocks. Before selecting or claiming an accepted high-order
entropy scope, run the frozen counterexample search on their unmodified
Euler actions. A found example must give an exact positive change in
global quadratic entropy, record its state, method, width, timestep,
fluxes and both energies, and state whether it satisfies the first-order
CFL. If a method yields no example, archive the tested finite search
and claim only the checked subset.

For a fixed FE input and one shared candidate flux `G_i` per periodic
face, form `P=Σ_i(u_i−u_{i+1})G_i` and `S=Σ_i(G_i−G_{i−1})²`.
The exact FE entropy change is `dx [−λ P+λ² S/2]`. Check
`P ≥ 0` and `λ S ≤ 2P` as exact inequalities. Prove this is
sufficient, with the inequality derived from the flux divergence and
periodic summation by parts. The candidate must be formed by the shared
MUSCL or WENO transfer and advance actions, with a proof of equality
with the ordinary FE state. The independent Fraction checker calculates
the conservative flux and the change directly, outside the implementation.

Offer an explicitly selected checked variant as a shared FE callback.
It takes a single scalar width, a timestep and periodic cell states.
An adapter taking a mesh selector must refuse any explicitly supplied
width array and every other nonuniform selector before the callback.
For the checked first-order schedule and both high-order methods, reject
`dx ≤ 0` with `invalid-width` and `dt < 0` with `negative-timestep`.
Check width first, then timestep,
before testing CFL, forming the high-order candidate or running
any FE input audit. No invalid-parameter call produces a successor.
The C5-HO proof assumes `dx > 0` and `dt ≥ 0`, which every
successful callback must check.
Test the production guard that checks `P ≥ 0` first. The corresponding
refusal is `negative-production-margin`; if it passes and the second
test fails, return `quadratic-remainder` as the high-order refusal.
If the high-order criterion passes, apply that candidate. If it fails,
use the existing first-order candidate at that whole FE instruction
only if C5-FE holds on the actual input. If both checks fail, refuse
the time step and report the failing output slot and reason. A fallback
is conservative, and intermediate actions in a refused step do not
commit a successor. Compose checked FE transitions using the same
tableaus and convexity. Prove global entropy nonincrease and mass
conservation on each successful FE or SSP call. A high-order acceptance
does not assert a local entropy balance. The unmodified reconstruction
profiles and current fv1d selector keep their semantics. The checked
callback is exercised directly in an exact-rational executable built
from production blocks. No new manifest guarantee or binary64
qualification is claimed by this workstream.

## Executable crosswalk and pins

C5-FE extends `CFDLean.Entropy.Scalar` with the fully discrete
inequality, using B4's `cell_entropy_identity`, `entropyFlux_constant`,
Rusanov defect and `Periodic.Grid.sum_prev`. Bind `ℝ` proofs to the
shared periodic `FV1D.Compatibility` profiles. C5-SSP links the
`uniformBurgersSchedule` and the existing `axpby` to the shared
tableau equalities. C5-HO uses the rational arithmetic in
`CFDLean.Exec.E1`. The available cast results cover first order and
the limiter. Express the high-order transfer criterion and advance
equality over the supported ordered field profiles so the same proof
applies directly to the rational controls. If a cast to the real WENO
profile is used, it is a new checked lemma. If an adapter
obtains the method's exact shared face flux, prove it yields
`uniformBurgersMUSCL` and `burgersWenoProfile` on this uniform grid.
Use the existing arithmetic profile and orientation for each path.
Record the frozen proposal revision and the full bindings in the
catalog, result map, audit and trusted comparator challenge. B4, the
driver and FP3/HO64 historical pins stay fixed. A source change that
intersects an already frozen scope requires an independent amendment
with old behavior and pin provenance documented.

This workstream excludes nonuniform geometry, 2D and 3D, systems, other
flux choices, local high-order entropy, and machine-certified entropy.
Viscous, source, boundary and time-of-existence claims are outside scope.
Keep `no-route-level-accepted-entropy` in the native composability
matrix. After independent acceptance, `CURRENT.md` and the guides can
cite the exact-real C5 scope and link its distinct machine observations.

## Acceptance checks

1. **First-order fixed vectors.** Use `n=1,u=[−1/2]` at `λ=1/3`;
   constant `n=4,u=[3/4,3/4,3/4,3/4]` at `λ=2/9`;
   and `n=4,u=[0,1,0,−1]` at `λ=1/6`.
   Confirm equality on constant states, strict total dissipation for
   the nonconstant state and the local flux inequality in every cell.
   Also check `dt=0`, all-zero speed, and the same nonconstant state
   at `λ=1/6 + 1/1024` to discriminate the guard. Use `dx=1/n`
   and `dt=λ·dx` for these controls.
2. **SSP controls.** Use the same constants and the nonconstant state
   at `λ=1/12` to evaluate all snapshots for both SSP schedules.
   Require exact conservation, local balance with the stated effective
   entropy flux and strict total dissipation on the nonconstant case.
   Mutate the audit input for each FE instruction past the condition
   and check that each instruction can independently refuse. Check
   that a failed stage leaves no accepted successor.
3. **Counterexample search.** Use `dx=1/n`, uniform periodic
   `n ∈ {8,16,32,64}`, `x_i=(2i+1)/(2n)`, and seed states
   `1+s·128 [x_i(1−x_i)]^4(x_i−1/2)` for `s ∈ {−1,1}`,
   `1+s·4[x_i(1−x_i)]^3` for the same signs, and each left cyclic
   shift by one cell. These are eight states per grid and 96 cases
   per method over the four grids and three step scales. Use `λ=c/max_i|u_i|` for
   `c ∈ {1/16,1/8,1/6}`; these samples satisfy the first-order
   CFL. For WENO use `ε=2^-20`. Calculate global energy changes
   exactly for the classic uniform finite-volume reconstruction and
   check the shared executable transfer against the same cases.
   If a reproducible increase is found, pass the identical input
   to the checked variant and require high-order refusal followed
   by conservative first-order acceptance at that FE instruction.
4. **High-order success and fallback.** Test the nonconstant positive
   vector `[1,5/4,3/2,7/4,3/2,5/4,1,3/4]` and its cyclic shifts
   with `dx=1/8` and `λ=(1/2^j)/max_i|u_i|` for
   `j ∈ {3,4,5,6}`. Require a positive `dt`, a retained
   high-order FE action for each reconstruction and a final state
   distinct from first-order. Also require a nonconstant accepted
   van Leer MUSCL SSPRK3 run on the listed vector at `j=3`, with
   retained high-order action and a final state distinct from the
   all-first-order update. Use `ε=2^-20` for the WENO FE checks.
   For synthetic conservative face candidates, use `u=[1,0]` and
   `dx=1/2`. Use `G=[0,1]` at `λ=1/8` for `P<0`;
   use `G=[1,0]` at `λ=3/2` for `P=1`, `S=2` and
   `λS>2P`. Send the latter candidate through the generic fallback
   selector and require refusal because the first-order CFL also
   fails. Use `G=[1,0]` at `λ=1` for exact `λS=2P` with
   nonzero divergence. On `u=[0,1,0,−1]`, `dx=1/4`, `dt=−1/24`,
   require `negative-timestep` and no accepted successor for both
   checked high-order methods and the checked first-order schedule.
   With the same `u`, `dt=1/24` and `dx ∈ {0,−1/4}`, require
   `invalid-width` before any flux evaluation. These tests are over
   exact rationals.
5. **Machine observation.** Run the compiled fv1d on the periodic
   uniform grid with eight cells of width `1/8`. Use center sampling
   of a piecewise constant expression with cell values
   `[1,5/4,3/2,7/4,3/2,5/4,1,3/4]` and breakpoints `i/8`.
   Use the Rusanov selector separately with first order, MUSCL and
   limiter van Leer, and WENO-JS5 with `ε=2^-20`. Require Forward
   Euler, fixed-to-final-time, target `1/256`, planning CFL `1/8`
   and stage cap `1/2`. Require exactly one saved timestep
   `dt=1/256`, eight saved cells and the specified initial words.
   Read both snapshot word sequences and the saved timestep from
   their round-trip CSV fields. Require agreement with the initial
   word and width hashes in the completion manifest. With all
   binary64 words decoded to exact fractions, compute
   `Δ_native=E(nativeEnd)−E(nativeStart)`. Calculate the selected
   exact FE successor from the same words, width, regularization
   and saved `dt` with the independent oracle. The arithmetic
   defect is `E(nativeEnd)−E(exactEnd)`. Report both signed quantities
   and the exact energy change. This diagnostic carries no theorem
   about the binary64 trajectory.
6. **Independent checks and CI.** Compare results with independently
   implemented rational Python fixtures, exercise admissible plus
   rejected equality and balance cases, add exact Lean statement
   bindings and an external-kernel comparator. Run the existing
   checks for affected scopes, verify source/type pins and replay
   scoped regressions. Use no new proof-producing trusted oracle.
   Archive the frozen review and obtain a fresh cumulative ACCEPT on
   the exact B/H/T with all applicable hosted checks green.

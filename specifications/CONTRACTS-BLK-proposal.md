# CONTRACTS BLK · Block contracts for invariant domains on the shared kernel

**Decision requested.** Freeze a first batch of *block contracts*, exact-real Lean interfaces that a model,
mesh, boundary rule, numerical transfer and Shu–Osher tableau each satisfy once. Freeze also *one*
invariant-domain theorem for each layer that uses only those interfaces. The baseline is `develop` at
`8d7aa5cb92b75a413ab3d95f712cd1e6ebf94532` (merge of #319), after the
[C3 closure audit](../reviews/CONTRACTS/C3-Closure-Audit.md). The [result map](CONTRACTS-BLK-results.json)
lists seven claims awaiting independent scope review.

## Motivation

The [CONTRACTS programme](CONTRACTS-proposal.md) made execution paths composable: `fvResidual`,
`advanceFV` and `runTableau` take every block as an argument. The guarantees compose only in part:

| Property | Today on `develop` | Cost for a new flux, mesh or tableau |
|---|---|---|
| Volume balance | One theorem for any transfer on indexed 2D ([IndexedBalance](../CFDLean/Exec/FV/Contracts/IndexedBalance.lean)) and periodic meshes | None |
| SSP inheritance | [SSP.lean](../CFDLean/Exec/FV/Contracts/SSP.lean) holds for any FE map, but only for the fixed SSPRK2/SSPRK3 tableaus on the unit periodic 1D mesh | A new tableau needs a new theorem |
| Invariant domain | Separate proofs for Rusanov ([InvariantDomain](../CFDLean/Exec/FV/Contracts/InvariantDomain.lean)), Burgers and Euler ([Euler](../CFDLean/Exec/FV/Contracts/Euler.lean)), each on the periodic 1D mesh with unit area | A new proof for each flux × mesh pair. [C1g](CONTRACTS-C1g-proposal.md) excludes 2D invariant domains |

The goal of this batch: **a new block proves only its own contract.** The general theorems then give the
invariant domain on every mesh and every tableau that satisfy their own contracts, with no edit to them.

## Principles compliance

Use the existing shared layers unchanged: `Mesh`, `CellIndex`, `lift` with `firstOrder`, `transfers`,
`scatter`, `fvResidual`, `fvOperator`, `advanceFV`, `blend` and `runTableau`. This batch adds no production
code. It adds contract structures, general theorems over them and instance proofs, in new modules
under `CFDLean/Exec/FV/Contracts/Blocks/`. It retires no theorem. It recovers existing statements as corollaries.

This applies [principles 3–8, 10, 16 and 17](../roadmap/PRINCIPLES.md). The statements are mesh-agnostic
on the kernel `Mesh` (3, 4). Geometry enters only through positive measures and signed area closure (5). The exterior rule is a separate
block with its own obligation (6). Certificates compose through the interfaces (7). Admissibility is a
global invariant of the assembled step (8). Any Shu–Osher tableau with convex blends inherits it (10).
Existing instances stress-test the interfaces (16), and models enter through capabilities (17).
Principles 1, 2 and 11 govern the statement review. Every claim is exact-real. Machine qualification is excluded.
This follows the [positivity and admissibility sequence](../roadmap/SEQUENCING.md#7-positivity--admissibility-framework),
using the [model capability](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture),
[boundary](../roadmap/SEQUENCING.md#6-boundary-condition-framework) and
[CFL](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy) interfaces.

**Design change for review.** Block properties become named `Prop` structures, not loose theorem
premises. Existing lemmas such as `rusanov_face` become the instance proofs. Reviewers should check that
the interfaces are not weaker than the premises they replace. The recovery claim BLK-RECOVER tests this.

## The contracts

All contracts are over `ℝ`, for states `S` with `[AddCommGroup S] [Module ℝ S]`, areas `A` with
`[AddCommGroup A]`, and a closed or open convex target set `K : Set S`.

```text
ModelContract model K
  ops      : model.zero/add/sub/scale are the module operations     (an area-generic form of RealStateOps)
  convex   : Convex ℝ K
  fluxAdd  : model.flux (a + b) u = model.flux a u + model.flux b u

FluxContract model K H ρ c₀                -- H : NumericalTransfer A S, ρ : A → S → S → ℝ, c₀ : ℝ
  for all a, and L R ∈ K:
  0 ≤ ρ a L R
  owner side:    ∃ μ ∈ [0, ρ a L R], ∃ w ∈ K,  H a L R = c₀ • model.flux a L + μ • (L - w)
  neighbor side: ∃ μ ∈ [0, ρ a L R], ∃ w ∈ K,  H a L R = c₀ • model.flux a R - μ • (R - w)

Contrib m                                  -- one index for residual, closure and CFL
  the oriented contributions are the pairs (j, side) with j : Fin m.orderedFaces.size and
  side = owner, or side = neighbor when m.neighbor (orderedFaces[j]) is an interior incidence.
  contrib c = the contributions whose incidence lies in cell c.
  A face that occurs several times in orderedFaces gives one contribution per occurrence and side,
  exactly as `scatter` adds it. A self-face gives one owner and one neighbor contribution.
  sign (j, owner) = +1, sign (j, neighbor) = -1.

MeshContract m indices
  positive : ∀ cell, 0 < m.measure cell
  closed   : ∀ cell, Σ_{k ∈ contrib cell} sign k • m.area (face k) = 0

BoundaryContract exterior K
  inK : ∀ time f tag u, u ∈ K → exterior time f tag u ∈ K

TimeContract tab
  convexBlends : every `.blend a l b r` instruction has 0 ≤ a, 0 ≤ b, a + b = 1
```

The residual of `scatter`, the closure and the CFL below all use the same index `contrib c`. The
geometric incidence array `m.incidences c` and `IncidenceIndex` only say where a trace is read. They do
not fix how often `scatter` counts a face. **Counterexample** (reviewer, checked): a cell of volume 1, state 1,
exterior 0, two upwind boundary faces of area `+1` and `-1`, each occurring three times in `orderedFaces`.
Closure holds. A CFL that counts each geometric incidence once allows `dt = 1/2`. The kernel returns `-1/2`,
outside `[0,1]`. With `contrib`, the CFL is `dt · 6 ≤ 1` and the step stays in `[0,1]`.

**Why the flux contract has this form.** For a cell with mean `C`, each signed transfer has the form
`sign k • (c₀ • model.flux (area k) C) + μ_k • (C - w_k)`. BLK-LOCAL assumes that the signed
physical-flux sum cancels at this cell. BLK-FE gets this cancellation from mesh closure and the
additivity of the flux in the area, which also gives `model.flux 0 C = 0`. The two unit-area terms
of a periodic 1D cell cancel for any physical flux, including models without area additivity. The
remaining sum is `Σ μ_k (C - w_k)`, so the update is a convex combination of `C` and the `w_k`.
This is the general form of the Perthame–Shu and Guermond–Popov argument. The constant `c₀` is common to all faces.
The contract allows any constant, so it covers two different splits:

| Instance | `c₀` | owner-side `μ`, `w` | neighbor-side `μ`, `w` | `ρ` |
|---|---|---|---|---|
| Rusanov, any model (existing `rusanov_face`) | 1 | `λ`, `bar(L,R)` | `λ`, `bar(L,R)` | `λ = model.speed a L R` |
| Signed upwind, advection, `σ = v·a` | 1 | `max(-σ,0)`, upwind trace | `max(σ,0)`, upwind trace | `abs σ` |
| HLL, scalar (BLK-EXT) | 1 | `-s_L`, `u*` | `s_R`, `u*` | `max(-s_L, s_R)` |
| Rusanov, Euler, split form (existing `euler_split_update`) | 1/2 | `λ/2`, `R - f(R,a)/λ` | `λ/2`, `L + f(L,a)/λ` | `λ/2` |

**Zero-rate branch.** The contract allows a zero area. The split states divide by `λ`. When `λ = 0`, take
`μ = 0` and the trace itself as witness (`w = L` on the owner side, `w = R` on the neighbor side). For the
2D Euler instance, `λ = 0` on admissible traces only if the area is zero, so the transfer is zero and
`c • f(·, 0) = 0`. For HLL, the zero-projection branch is handled the same way.

The Euler split form gives the existing CFL factor of 2. The bar form gives the factor of
`advance_rusanov_mem`. Each block chooses the form that gives its sharpest proved rate.

## Claims and hypotheses

| ID | Exact-real statement |
|---|---|
| **BLK-LOCAL** | **One cell, actual faces only.** Fix a kernel mesh `m` with `CellIndex` and `IncidenceIndex`, a model with the state operations in `ModelContract.ops`, a convex set `K` and one cell `c`. Assume positive measure at `c`, `u c ∈ K`, `dt ≥ 0`, and cancellation `Σ_{k ∈ contrib c} sign k • model.flux (area k) (u c) = 0`. Assume the round trip of the coordinate view selected at `c` (`components` when `model.variableMap = none`, `atCell …` otherwise, as in `SelectedRoundTrip`). Both branches of the trace fallback then return the mean at `c`. For each `k ∈ contrib c`, use the pair `(L,R)` actually evaluated at that face and a witness `μ_k ≥ 0`, `w_k ∈ K` with the owner-side or neighbor-side identity for a common constant `c₀`. If `dt · Σ_{k ∈ contrib c} μ_k ≤ m.measure c`, the actual first-order `advanceFV` step built with `fvOperator`, `fvResidual` and the `firstOrder` lift is in `K` at `c`. Prove its explicit convex decomposition with nonnegative weights summing to one. Positivity, cancellation and the round trip are local to the concluded cell. The witness premises concern only the faces and traces the step actually evaluates for that cell. |
| **BLK-FE** | **Global corollary.** With `ModelContract`, `FluxContract`, `MeshContract` and `BoundaryContract` for one set `K`, the selected round trip at every cell, `u c ∈ K` for all cells, `dt ≥ 0` and `dt · Σ_{k ∈ contrib c} ρ_k ≤ m.measure c` at every cell (with `ρ_k` evaluated on the actual traces), the step is in `K` at every cell. The universal contracts supply the BLK-LOCAL witnesses. |
| **BLK-TIME** | In the pure monad `M = Id` only. For any `ShuOsherTableau ℝ` with `TimeContract`, any representation `X` and predicate `P : X → Prop`, assume `P initial`. Let `safe : Fin tab.count → T → T → X → Prop` take the stage label, stage time, `dt` and exact input state of each FE instruction. Form this premise using the prefixes of `runTableau.evaluate` and show how it specializes to the existing SSP stage premises. Suppose each FE action preserves `P` under `safe`, each convex blend preserves `P`, and `safe` holds at every FE instruction of the actual run. Then the output of `runTableau` satisfies `P`, including output slot zero and the tableau with zero instructions. Prove `TimeContract` for the existing FE, SSPRK2 and SSPRK3 tableaus. |
| **BLK-PATH** | Compose BLK-FE and BLK-TIME in `Id`. For any blocks with the four spatial contracts and any `TimeContract` tableau, assume `∀ c, u₀ c ∈ K`. At every actual FE instruction, assume a nonnegative timestep, the selected coordinate round trip on the stage input, and the BLK-FE CFL at that stage time, timestep and input. Then every cell of the output is in `K`. The kernel `blend` preserves `K` by `ModelContract.convex`. |
| **BLK-INST** | Prove the contracts of the existing blocks. **Flux.** Generic Rusanov from `rusanov_face` when `0 ≤ model.speed a L R`, `compatible` holds and the bar state belongs to `K` for traces `L, R ∈ K`. Signed upwind for advection with `K` any interval. Burgers Rusanov with `K = [m,M]`. 2D Euler Rusanov (`Fixed2D.eulerTransfer`) in split form, with the ordinary real absolute value, `Real.sqrt` and real maximum, `K` the strictly admissible set and `γ > 1`. **Mesh.** `Periodic1D.mesh` for positive widths. The generated periodic 2D mesh for every `N ≥ 2` and shear, from C1g-PER closure. The fixed indexed 2D mesh under positive volumes and the existing `FixedMesh.residual … = 0` closure premise. **Boundary.** Fixed exterior data in `K` (the indexed `ext` argument) and the real owner-trace rule `fun _ _ _ left => left`. At first order the selected coordinate round trip makes this rule give the same face pair as the indexed driver's per-boundary vector of owner means. **Model.** Advection, Burgers and 2D Euler. |
| **BLK-RECOVER** | Derive these existing theorems with their **original hypotheses** from BLK-LOCAL and BLK-TIME respectively: `advance_rusanov_mem`, `euler_admissible` (the CFL factor 2), `ssprk2_mem` and `ssprk3_mem`. For `advance_rusanov_mem`, positive width and CFL are required at the concluded cell only. The existing rate, `compatible` and `bars` premises on the input trajectory supply the witnesses via `rusanov_face`. Retain the old statements and declaration names, by changing their proofs or adding equal statements. Check both spatial recoveries **before** fixing the final signatures of BLK-LOCAL. Then prove that the real indexed 2D Euler first-order FE step keeps strict admissibility under the local CFL, with the owner-trace rule or fixed admissible exterior data. Prove the SSPRK2/3 corollaries for the real kernel. The indexed driver currently selects Forward Euler only. |
| **BLK-EXT** | **The extension control.** Add one new transfer that is not in the repository: the scalar HLL transfer for Burgers. Parametrize it by an additive projection of the area `π : A →+ ℝ`, with physical flux `π(a) · u²/2`: `π = id` on 1D meshes, and `π(a) = a.1 + a.2` for the 2D diagonal Burgers model (`burgersDiagonal`). Use the Davis signal speeds `s_L = min(0, π(a)·L, π(a)·R)` and `s_R = max(0, π(a)·L, π(a)·R)`, which bound the characteristic speed `π(a)·u` between the traces for either sign of `π(a)`. When `s_L = s_R = 0`, the transfer is zero (zero-rate branch). Otherwise `s_L ≤ 0 ≤ s_R` and `s_L < s_R`. Prove only its `FluxContract` (`c = 1`, owner side `μ = -s_L`, neighbor side `μ = s_R`, both with `w = u*`, the HLL intermediate state, in `[m,M]`). Get its invariant interval on all BLK-INST meshes and all three tableaus from BLK-PATH. The PR for BLK-EXT must not change any file of BLK-FE, BLK-TIME, BLK-PATH or the other instances. A CI check enforces this. |

**Exclusions.** These have their own later scopes:
- reconstruction and limiter contracts (MUSCL, WENO);
- diffusion and source terms;
- time-dependent and state-dependent boundary rules that do not satisfy `BoundaryContract`;
- entropy;
- order of accuracy;
- 2D TVD;
- machine qualification and new certificate families;
- driver and case-file dispatch of new blocks;
- shadowing and other machine certificates. These need a separate contract that bounds how perturbations propagate.

The [run manifest](../CFDLean/Exec/FV/Contracts/RunManifest.lean) and
[certificate selection](../CFDLean/Exec/FV/Contracts/CertificateSelection.lean) stay unchanged. A path
outside their fixed `Witness` list still reports machine methods as unavailable.

**The next batch** (not frozen here) adds a `ReconstructionContract`. It has a cell-mean decomposition
`u_c = Σ ω_k t_k` with `ω_k ≥ 0`, and traces in `K`. This generalizes the 1D half-cell argument of
[ReconstructedUpdate](../CFDLean/Exec/FV/Contracts/ReconstructedUpdate.lean) (`ω = 1/2`) to polygons.
On polygons, the face weights interact with closure. The batch needs its own scientific proposal.

## Executable crosswalk and pins

No production code changes, and no dispatch, profile or driver pin changes. New modules:
- `Contracts/Blocks/Interfaces.lean`: the five structures.
- `Contracts/Blocks/FirstOrder.lean`: `contrib`, BLK-LOCAL and BLK-FE.
- `Contracts/Blocks/Tableau.lean`: BLK-TIME and BLK-PATH.
- `Contracts/Blocks/Instances/*.lean`: BLK-INST and BLK-RECOVER.
- `Contracts/Blocks/Extension/HLL.lean`: BLK-EXT.

BLK-FE needs one general scatter identity on the kernel `Mesh`: the scatter value at a cell is the signed sum of the face values over `contrib c`. Today this exists only for each mesh, as
`scatter_eq_gather` (periodic) and `Indexed2D.incidenceFold_eq` (indexed). Prove it once for any `CellIndex`. Then
derive both existing lemmas from it or show that they agree with it. Bind the indexed invariant-domain theorem directly
to `advanceFV`, `fvOperator`, `fvResidual` and the first-order lift. Use the existing
`Fixed2D.step_eqGeneric` and `advance_eqGeneric` to relate the indexed APIs and verify the owner-mean boundary binding.
The real HLL transfer in BLK-EXT is a `NumericalTransfer A ℝ` for each area type `A` with its projection `π`.
An arithmetic-polymorphic executable HLL and its refinement are not required for this batch.

**Risks to resolve before the freeze.**
1. `Mesh.Area` is a structure field. Instances of `AddCommGroup m.Area` may need `inferInstanceAs` on each
   concrete mesh.
2. Resolved: with the round trip of the selected coordinate view, both branches of the trace fallback
   return the mean. No premise on `testAdmissible` is needed.
3. The 2D Euler split-state lemma is new mathematics. It is the 2D form of the existing
   `Euler1D.splitState_admissible`, with the speed bound that `Mesh2D.Euler.model` actually computes.

## Acceptance checks

1. **Lean witnesses.** Bind every claim in the result map. The axiom audit must show only the standard axioms.
   The BLK-RECOVER corollaries must have the original raw types. Check them against `evidence/raw-types.json`.
2. **Exact controls through the production definitions.**
   - (a) On the two-triangle C1g fixture, use advection with velocity `(1,2)`, means `(2,5)`, exterior `(1,1,1,1)` and
     `dt = 1/8`. Show that the local CFL from the upwind `ρ` holds and that the step stays in `[1,5]`.
     Then raise `dt` until the CFL fails, and show a mean outside `[1,5]`.
   - (b) On the same mesh, reverse boundary 1 as in C1g control 3, so that closure fails. The constant state
     `1` moves to `5/4` in the first cell while the CFL holds. So it leaves `K = [1,1]`. This shows that
     `MeshContract.closed` is necessary.
   - (c) Give an SSPRK-like tableau with one blend coefficient `-1/4`. Give a state in `K` that leaves it, while every FE stage
     stays in `K`. This shows that `TimeContract` is necessary.
   - (d) Force the HLL intermediate formula outside its branch: periodic 1D Burgers, states `(2,2,1)`, `s_L = 1`,
     `s_R = 2`, `dx = 1`, `dt = 1/8`. The second state becomes `33/16`, outside `[1,2]`. This shows that the sign
     condition `s_L ≤ 0` is necessary.
   - (e) Give a 2D Euler two-cell case that satisfies the split-form CFL but exceeds the bar-form CFL.
     This checks the larger timestep allowed by the split form.
   - (f) The reviewer's multiplicity case: one cell of volume 1, state 1, exterior 0, upwind boundary faces of
     area `+1` and `-1`, each three times in `orderedFaces`. Check that `dt = 1/2` gives `-1/2` and that the
     `contrib` CFL rejects it. This shows that the CFL must count `scatter` occurrences.
   - (g) A real asymmetric HLL transfer: unit area, `L = 1`, `R = 2`. HLL gives `1/2`. Rusanov gives `1/4`. So the
     extension is a new block, not Rusanov under another name.
3. **Independent oracle.** A separate rational program recomputes controls (a)–(g).
4. **Extension check.** CI diffs the BLK-EXT PR against its `develop` base after PR (iii) merges.
   Permit only `CFDLean/Exec/FV/Contracts/Blocks/Extension/`, the umbrella import, the result map,
   the catalog and its generated index, the proof map, and regenerated audit evidence and import-graph exports.
   Add the check in PR (iii) so the extension itself exercises the existing guard.
5. **Sequence.** Four implementation PRs merge in order.
   1. Interfaces, `contrib`, the general scatter identity, BLK-LOCAL, BLK-FE and the two spatial recoveries
      (`advance_rusanov_mem` and `euler_admissible`).
   2. BLK-TIME, BLK-PATH and the two SSP recoveries.
   3. BLK-INST, the remaining indexed BLK-RECOVER results and the extension check.
   4. BLK-EXT.

An independent reviewer freezes the exact proposal revision and completes the Principles and no-copy checks
in [CONTRIBUTING](../CONTRIBUTING.md#milestone-workflow). After integration, the reviewer checks the combined
`develop` revision with exact statement bindings and CI evidence. Archive that verdict at
`reviews/CONTRACTS/BLK-Acceptance.md`.

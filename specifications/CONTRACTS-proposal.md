# CFD_Lean — Composable block contracts (CONTRACTS)

**Status.** Revised working proposal, 2026-12-09. The baseline is `rois1995/CFD_Lean` on `develop` at `647c268` (merge of #223). Each implementation batch below identifies the claims for its own freeze and acceptance.

## 0. Summary

The project goal is a CFD library made of **independently proven blocks**, including numerical fluxes, reconstructions and
limiters, time integrators, physical models, and later viscous and source terms. A user composes an execution path
from these blocks, and the guarantees of that path follow from the blocks' own theorems. Nobody should have to prove
each combination separately.

The shared finite-volume kernel already assembles the spatial operator and the Shu–Osher stages. This plan adds proofs about the assembled exact-real step and evidence about a selected binary64 execution of that same step. A contributor proves each property the new block supplies. A path inherits a property when its blocks, geometry, boundary conditions and time policy meet the theorem's hypotheses.

- **C1/C1b** derive conservation, invariant domains, SSP and scalar TVD on concrete paths.
- **C2** derives the guarantee manifest and composes a priori, dyadic-interval and shadow certification where witnesses exist.
- **C3** completes the retirement of legacy implementations in the shared finite-volume migration inventory.
- **C4/C5** extend the framework to a combined residual and, optionally, discrete entropy.

## 1. Goal

A user selects the blocks of an execution path.

```text
model       ∈ {advection, Burgers, Euler, …}          -- FV.Model
mesh        ∈ {periodic 1D uniform/graded, periodic 2D, indexed 2D, …}
reconstruct ∈ {first order, MUSCL(limiter), WENO, …}
transfer    ∈ {Rusanov, upwind, …}
integrator  ∈ {FE, SSPRK2, SSPRK3, …}                 -- ShuOsherTableau
```

The result is an executable step, its exact-real refinement, the mathematical properties with their hypotheses, and the available machine-certification methods. For a particular run the output also identifies which hypotheses were discharged, the evidence used, the norm, the covered steps or prefixes, and the resulting error bound. A PDE discretization-error or convergence claim needs its own theorem.

## 2. Current state on `develop`

| Layer | Reuse | Work in CONTRACTS |
|---|---|---|
| Space, transfer and time | `FV.Model`, `lift`, `fvResidual`, `advanceFV`, `runTableau`, `KernelRelation`, `TableauRelation` | Connect each new witness to the transfer, selected traces, geometry, stage actions and arithmetic profile actually dispatched. |
| Spatial and time estimates | Periodic conservation, scalar MUSCL/limiter estimates, Euler first-order positivity, FVT trace admissibility and mean identity, convex SSP lemmas | Assemble the shared exact-real step under explicit hypotheses and recover existing claims at their original strength. |
| Run metadata | `FV1DUnifiedDriver.refinementIds` is serialized as `exact_real_refinement`. The catalog records theorem and review status. | Preserve that field's meaning while adding derived properties, method availability and evidence for the run. |
| References and arithmetic order | U1–U4 equality witnesses, historical arithmetic profiles, trusted challenges and native replays | Use the canonical profile for new instances. Inventory pinned legacy dependencies per path before changing them. |
| Machine arithmetic | FP-1 primitive estimates, U5 interval layers and restart recurrence, Burgers shadow qualification, production Euler interval checker | Reuse their soundness proofs. Supply missing block relations, stability estimates and native bindings for each newly advertised path. |
| Residuals | `SemiDiscrete.residual` supports a single residual, with a separate mass action | Introduce the decomposition when a concrete convection–diffusion case needs it. |

[Shared kernel](https://github.com/rois1995/CFD_Lean/blob/647c268/CFDLean/Exec/FV/Kernel.lean) · [Driver output](https://github.com/rois1995/CFD_Lean/blob/647c268/FVMain.lean#L338) · [U5 acceptance](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/KERNEL-UNIFY/U5-Acceptance.md) · [E1E production acceptance](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md)

## Principles compliance

C1 applies principles 3–10, 16 and 17 to the existing cell-centred FV layers. A new mesh provides a geometry view and its laws. A new model supplies the capabilities its path consumes. Reuse the common trace, transfer, scatter and time layers. C2 applies principles 1, 2, 11, 14, 15 and 18 by binding each claim to its arithmetic, inputs, implementation and proof. C3 follows principle 12 and the U4 reference inventory. The review cadence in §8 uses the existing freeze and pre-merge statement checks and groups implementation acceptance by frozen scope. [Principles](https://github.com/rois1995/CFD_Lean/blob/647c268/roadmap/PRINCIPLES.md) · [Sequencing §§3–7, 9–10, 13–14 and 23](https://github.com/rois1995/CFD_Lean/blob/647c268/roadmap/SEQUENCING.md)

## 3. Equation families and scope

| Family | First instances | Properties to establish |
|---|---|---|
| A. Explicit hyperbolic, cell-centred | Advection, Burgers and ideal-gas Euler | Conservation, convex invariant domains and SSP under their spatial and temporal hypotheses. Scalar maximum principles use interval domains. TVD starts on periodic 1D grids. |
| B. Convective + diffusive / source | Scalar convection–diffusion first | Boundary/source balance, a combined stability restriction or proven operator splitting, and entropy where a suitable fully discrete result exists. |
| C. Constrained | Incompressible flow | Separate future work on pressure, projection and divergence constraints. |

The node-centred Euler/Roe line retains its own contracts. Accuracy, convergence and modelling error remain separate scientific objectives. A publication claim about novelty needs a literature comparison covering both verified hyperbolic solvers and mechanically checked floating-point PDE programs.

## 4. Contracts on the shared kernel (C1 and C1b)

### 4.1 Domain and geometry

Use a convex `K : Set S` on the real kernel state. Require inclusion in the model's physical domain when the proof consumes it. Burgers and advection have physical predicate `True` and admit many useful invariant intervals. For ideal-gas Euler use strict positive density and internal energy with `γ > 1`. Connect the executable guard to the intended predicate and the kernel's state operations to real vector arithmetic.

Resolve signed areas, scatter incidence multiplicity, positive cell measures and geometric closure for each mesh instance. A constant physical flux must sum to zero around a closed cell. Specify whether the face speed is integrated against area or given per unit area and use that convention once. A boundary instance supplies its exterior trace law, including admissibility where required.

### 4.2 Spatial and temporal results

| Claim | Hypotheses and acceptance target |
|---|---|
| **T1 · first-order invariant domain** | Exhibit an equality between the **executed FE update** and a convex combination of states in `K`. Start with Rusanov. For positive integrated rate `λ`, the face identity is `Hₐ(u,v) = Fₐ(u) + λ (u − barₐ(u,v))`. Prove the zero-rate case separately. Derive non-negative weights summing to one from the relevant CFL, geometry and `dt ≥ 0`. Other fluxes supply their own update identity. |
| **T2 · reconstructed update** | Prove admissibility of the selected traces and the mean decomposition. Additionally exhibit the decomposition of the **whole reconstructed FE update**, with admissible substates and a timestep making every active weight non-negative. Include any internal auxiliary flux/speed or a quadrature remainder and its proof. Derive the CFL for that decomposition. Start on uniform periodic 1D and qualify each additional geometry independently. |
| **T3 · SSP** | Lift the FE result to the actual FE inputs and convex blends of `runTableau`. For SSPRK3 check the original state, the first FE output, and the intermediate blend feeding the third FE action. A uniform stability bound can discharge the individual stage conditions when proved. |
| **T4 · conservation** | Use the shared transfer once per interior face with opposite contributions and the implemented volume-weighted mass update. Derive conservation on a periodic domain and a boundary-flux balance on a tagged mesh. This claim also applies to paths without an invariant-domain proof. |
| **T5 · scalar TVD** | Reuse the 1D monotone-flux, Lipschitz and slope lemmas. On the uniform mesh the existing sufficient condition includes `θ ≤ 2` and `dt (1 + θ/2) (KL + KR) ≤ dx`. On graded meshes supply the required mesh-ratio and local CFL witnesses. Treat each extension of TVD to a new geometry as its own claim. |

Recover Burgers `step_bounds` and Euler `FVP-P` through the shared step with the original mathematical types and CFL constants. In particular, Euler permits `dt (aL + aR) ≤ 2 dx`. Reuse the splitting into admissible states of the form `U ± F(U)/a` to retain that factor. Expose reusable lemmas additively, or use a scoped amendment for a pinned source. [Euler positivity](https://github.com/rois1995/CFD_Lean/blob/647c268/CFDLean/Schemes/Euler/FV1DPositivity.lean#L145-L185) · [Scalar limiter estimates](https://github.com/rois1995/CFD_Lean/blob/647c268/CFDLean/Discrete/Periodic/Limiters.lean#L483-L491)

### 4.3 Controls and contributor examples

- **T1 negative control.** Unit-speed advection with the centred numerical flux, first-order traces, unit cell widths and `dt = 1/2` sends `(1,0,0)` to `(1,1/4,−1/4)`. Consistency, orientation symmetry and a model-only bar-state estimate all hold. The new witness must distinguish this transfer from Rusanov.
- **T2 negative control.** For `f(u) = 3u² − 2u³` on `[0,1]`, use four unit periodic cells with means `(0,1/2,1,1/2)` and left/right trace pairs `(0,0), (0,1), (1,1), (1,0)`. All mean weights are one half. Use Rusanov with the greater of `1/4` and the supremum of `|f′|` between the interface states. Both states agree at each external interface, so its speed is `1/4`. At `dt = 3/4` the proposed external-face test gives `3/8 < 1/2`, yet the two middle-valued means become `−1/4` and `5/4`. Exercise the shared FE path and ensure it receives no such guarantee.
- **Euler MUSCL.** For the original three cells `(0.5,0,0.01)`, `(1,1,0.51)`, `(1.5,2,1.35)`, the raw right minmod trace has internal energy `−7/50`. The production guard replaces both traces of the middle cell with its mean. Reuse the accepted `face_admissible` and `pair_sum` results for uniform MUSCL. The first new target is positivity of the **updated means** under an explicit CFL. A Zhang–Shu option follows as a distinct reconstruction, with a verified common scaling factor, strict positivity, mean preservation and a case that retains a nonzero slope. [FVT proof map](https://github.com/rois1995/CFD_Lean/blob/647c268/references/FV1D-euler-traces.md)
- **New limiter.** A Koren instance supplies a bound on the actual limited slope. Eligible 1D configurations then inherit the relevant scalar results. An interval run additionally needs a sound evaluation of its limiter branches. A multistep error bound needs stability in the norm it uses. Changing the limiter exercises the manifest's ability to identify precisely which witnesses still apply.

## 5. Derived guarantees and composable machine certification (C2)

### 5.1 What a path and a run report

Derive each claim from a Lean witness indexed by the selected model, mesh and boundary rule, reconstruction, transfer, integrator and arithmetic implementation. Preserve the existing meaning and coverage of `exact_real_refinement` during migration. Bind displayed claims to catalog declarations and their review status. The manifest records three kinds of information.

1. A conditional theorem about the real step, including domain, CFL and stage hypotheses.
2. A method qualified for this configuration, with its input requirements and scope.
3. Evidence applying a theorem to these inputs or a checker verdict for these native words, with norm, bound, covered prefix, budget if requested, assumptions and provenance. Record an unavailable method or the first rejected prefix and its reason explicitly.

A successful machine certificate bounds the stated distance to the exact discrete path starting from the declared decoded inputs and timestep schedule. Include the relevant compiled-execution assumptions. A claim of positive native pressure additionally needs a certified margin, enclosure or verified native predicate with the required meaning.

### 5.2 Three methods, one exact reference

| Method | Required witnesses | First end-to-end target |
|---|---|---|
| **A priori** | Roundoff and finiteness for the operations and coefficient words actually used, state/stage domain retention, and stability for a trajectory bound. Quantify over all inputs meeting the size, CFL and arithmetic hypotheses. Applying the theorem to a run requires evidence for those hypotheses. | Build on accepted FP-1. Deliver the FP-2-style one-step and trajectory estimates on uniform first-order Burgers FE. Extend to SSPRK3 through the FP-3-style stage and coefficient estimates. FP-2/3 are proposed work at this baseline. |
| **Dyadic intervals** | Outward enclosure of each selected block, including reconstruction and decisions, boundary data, scatter/mass, FE and blends. Check agreement of audited branches or enclose all possibilities with a proved rule. Bind accepted prefixes to decoded native words and the requested budget. | Expose the qualified Burgers U5 and first-order Euler production E1E paths through the same manifest. Exercise a successful case, an undecidable branch or invalid domain, a changed word and an over-budget/rejected prefix where applicable. |
| **Shadow numbers** | A producer supplies centres. A checked local defect and stability law propagate a radius in the chosen norm. Add the measured native-to-centre distance to obtain the final native-to-real bound. Internal and external producers use the same checked evidence. | Reuse U5 fixed-grid Burgers FE/SSPRK3 at its accepted scope. Qualify new limiters, systems and norms individually. The Euler shadow study is evidence for designing a later contract. |

For a restart in a qualified domain, `RestartRadius.advance_sound` combines the previous radius, a norm-conversion factor, a stability factor and an outward local-defect bound. In one fixed norm a sufficient next radius is `Lₙ rₙ + δₙ`, rounded outward when necessary. Each factor belongs to the actual path and stage. A priori analysis can supply a uniform defect, and dyadic evaluation can bound the defect of a shadow centre. Direct interval propagation can instead compose inclusion at every operation. Use the proof mechanism of the selected method.

[FP-1 acceptance](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/FP1/Acceptance.md) · [FP-2/3 scope](https://github.com/rois1995/CFD_Lean/blob/647c268/references/FP-a-priori-feasibility.md#L493-L520) · [Restart theorem](https://github.com/rois1995/CFD_Lean/blob/647c268/CFDLean/Exec/RestartRadius.lean) · [Shadow acceptance](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/KERNEL-UNIFY/U5-Shadow-Acceptance.md)

**C2 acceptance.** On one common Burgers FE fixture, qualify each method against the same discrete reference, norm and horizon. Check the a priori premises and each a posteriori bound independently. Bounds may differ. On a changed-limiter case, report precisely the guarantees justified by surviving witnesses. Preserve existing checker rejection semantics, native assumptions, serialization compatibility and applicable performance gates. Stage the new manifest alongside existing output until the crosswalk covers every existing path.

### 5.3 Extension acceptance across block types

Use the following substitutions through the shared assembly and its normal entry points. Cover each row with a concrete Lean fixture and a paired control. Reuse an existing fixture when it exercises the same extension boundary. Evaluate a compatible composed path against an independently specified result. Show which exact-real guarantees are inherited, state their hypotheses, and check which machine methods the manifest reports where it applies.

| Block | Substitution and control |
|---|---|
| Limiter | Keep MUSCL and change minmod to van Leer. Use the actual limiter-dependent premises and check what happens to methods qualified for the previous path. |
| Reconstruction | Replace first-order traces with MUSCL while keeping the model and flux. Exercise trace selection, preservation of balance and a control outside the reconstructed-step domain. |
| Equation and physical model | Reuse the assembly and time scheme across advection, Burgers and Euler. Derive model-specific properties from the new capabilities and check an incompatible model/flux pairing. |
| Numerical flux | Swap compatible scalar transfers on advection, such as upwind and Rusanov with a larger admissible speed. Check orientation and balance and exercise a missing stability witness. |
| Mesh and boundary | Reuse the operator across supported uniform, graded, periodic or tagged mesh views where the model and reconstruction fit. Check weighted balance and the exterior-transfer obligation on a tagged boundary. |
| Time discretization | Hold the spatial operator fixed across FE and SSPRK2/3. Derive the fully discrete results from FE and the tableau, and exercise a later-stage CFL failure. |
| Residual terms | Add diffusion and a source in C4. Check the combined residual and balance and a timestep that fails the joint restriction. |

Include a case with multiple substitutions and trace each inherited claim to its block witnesses and reusable composition theorem. Prove only the obligations introduced by each change, including the compatibility of the selected blocks. Record any path-specific bridge still needed to bind actual arithmetic or observations. For an unsupported method or an unmet premise, check the exact status or rejection the user receives. A native claim requires a theorem or checker for that backend and path. The matrix exercises each extension boundary without requiring the Cartesian product of all blocks.

## 6. Legacy retirement (C3)

Start with the U4 inventory. For each candidate, identify dependent statements, challenges, exact and native replay, arithmetic order and consumers. Establish equivalence at the accepted hypotheses, or record the precise scientific or numerical change in a scoped amendment. Qualify a deterministic successor and keep the previous reference reproducibly replayable at its pinned revision. A certified tolerance and a byte-for-byte replay answer different acceptance questions. Changing a comparison rule, retiring an arithmetic profile or weakening a native guarantee needs an explicit disposition before removing its reference. Track a still-required body with its remaining migration obligations. [U4 inventory](https://github.com/rois1995/CFD_Lean/blob/647c268/specifications/KERNEL-UNIFY-U4-proposal.md)

C3 closes when every legacy numerical implementation in the shared finite-volume migration inventory has been retired from the active library. Migrate each driver, checker and proof consumer to its shared successor. Remove deprecated entry points, duplicate bodies and superseded arithmetic profiles after their consumers and accepted obligations have been migrated. Keep historical artifacts and reproducible reference replay at their pinned revisions. Verify that builds, public interfaces and current run paths have no dependency on the retired implementations. Keep active independent verification statements and comparators under their own contracts. The separate node-centred Euler/Roe line follows its own migration scope.

## 7. Composable residual (C4) and entropy (C5)

C4 opens when the first family-B model is chosen. Start with scalar convection–diffusion. Use separate convective and diffusive face balances and an explicit source production term, with the sign convention of `advanceFE`. Prove a joint timestep restriction for the summed residual or prove each substep in the chosen splitting. Qualify machine error against that actual operation order.

C5 is optional. Reuse the scalar entropy results. Name the entropy pair and boundary entropy flux. For a fully discrete SSP claim, first establish a Forward Euler entropy inequality under its timestep condition, then use convexity at the blends. A semidiscrete estimate has its own catalog entry.

## 8. Milestones, ownership and review cadence

The implementer owns proposals and result maps, Lean proofs, bindings, regression and rejection controls, CI fixes, PRs and the review handoff. The project already grants standing implementation authorization. New CONTRACTS claims carry no routine personal signature from the owner. The existing Burgers sign-off explicitly requires a new sign-off if one of its signed statements changes. Prefer additive theorems and equality bridges to those original statements. [Standing authorization](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/Standing_Authorization.md) · [Existing Burgers sign-off](https://github.com/rois1995/CFD_Lean/blob/647c268/reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md)

**One full review covers a coherent batch of normally 3–4 implementation PRs into `develop`.**

1. **At batch opening**, prepare a short scope, paired result map with principles, acceptance controls and named review checkpoint. An independent reviewer freezes the promised statements and hypotheses at the proposal SHA, including the repository's no-copy check. Record the post-integration batch acceptance checkpoint in that freeze.
2. **Before each merge**, run the applicable integration checks. An AI statement reviewer checks each new or changed promised theorem. Review the trusted challenge, bridge and comparator together where applicable. Merge within the frozen scope and record new results as `pending`. Routine implementation and CI fixes proceed under standing authorization.
3. **After the third or fourth integrated PR**, supply one full independent review package for the exact combined `develop` SHA, the included PRs, claim-to-declaration map, original pins, outputs, negative controls and replay instructions. Record a disposition per claim. Promote the accepted bindings only after the independent verdict. Address findings and return the affected scope at its corrected SHA. A smaller coherent batch may close early.
4. **Earlier amendment review** applies when changing frozen hypotheses, signed statements, the trust boundary or an accepted replay/reference requirement. Other in-scope work can continue. Keep branch and release gates as defined in the repository. [Milestone workflow](https://github.com/rois1995/CFD_Lean/blob/647c268/CONTRIBUTING.md#milestone-workflow)

| Batch | Implementation sequence | Evidence for the combined review |
|---|---|---|
| **C1 · first order and time** | (1) Real state, geometry and Rusanov update identity on periodic 1D with the centred-flux control. (2) Burgers bounds and periodic balance. (3) Euler splitting and original FVP-P CFL. (4) Stagewise SSPRK2/3 on the shared tableau. | Original Burgers and Euler statement types and CFLs, positive instances, zero-rate handling, centred-flux rejection and a later-stage CFL control. |
| **C1b · reconstruction** | (1) Selected traces and FVT mean identity. (2) Full uniform reconstructed-update decomposition and Euler fallback. (3) Scalar T5 and graded 1D with explicit mesh hypotheses. (4) Optional Zhang–Shu block when its positivity rule is specified. | T2 negative control, raw/selected Euler control, positive updated means under the proved CFL, qualifying scalar limiter cases. |
| **C1 geometry extension** | Extend T4 and geometry laws to periodic 2D and a tagged indexed mesh. Bind T1/T2 separately as each geometry-specific update proof becomes available. | A concrete boundary-flux balance, admissible exterior data, geometry/CFL controls, scope recorded per property. |
| **C2 · manifest and run checkers** | (1) Typed path witnesses and manifest crosswalk. (2) Qualified dyadic Burgers and Euler bindings. (3) Burgers shadow binding and rejection cases. (4) Driver coverage and changed-limiter regression. | Each advertised method has a soundness witness. Check unsupported combinations, successful prefixes, first rejections and the existing replay/performance obligations. |
| **C2 · a priori** | (1) One-step binary64 FE defect and finiteness. (2) Domain retention and FE trajectory bound. (3) Bind the FE theorem to the manifest and compare the three methods on the common fixture. A following batch extends to SSPRK3 stage bounds, trajectory propagation and manifest coverage. | A usable quantitative bound under explicit premises, an out-of-domain control and an independent arithmetic control. Each separately qualified scope can be accepted as it closes. |
| **C3 · per-path retirement** | Group candidates by shared dependencies. Freeze any required reference amendment before a production change or deletion. | Dependency and pin inventory, proof/equality witnesses, successor and historical replay, exact dispositions. |
| **C4 and optional C5** | Open a batch when the concrete equation, residual or entropy statement is chosen. | The balances, timestep conditions and discrete inequalities of §7 for the selected scheme. |

### Closure criteria

Close CONTRACTS when the cross-block acceptance matrix in §5.3 is exercised, the required C4 results are accepted, and the shared finite-volume legacy inventory meets the C3 retirement criteria. C5 remains optional.

Update the published [building-block documentation](../docs/index.md) as the contracts land. Keep contributor guides for adding an equation or physical model, a flux, a limiter, a reconstruction, a mesh or boundary rule, and a time integrator. Each guide should identify the Lean interface, local obligations, composition theorem, normal execution entry point, evidence and a rejection example. Update the residual guide when C4 lands. The [composable guarantees guide](../docs/concepts/composable-guarantees.md) must trace a concrete claim from block witnesses through the exact-real step, method eligibility and issued run evidence, including a change that invalidates a premise or makes a method unavailable. Check the links and build the documentation against the closing revision.

## 9. Decision for the first batch

Freeze C1 on uniform periodic 1D with Burgers and Euler, including the original FVP-P CFL, before extending geometry. Start the method-specific C2 work from the accepted U5 and FP-1 scopes. Use the consolidated review cadence in §8. The evidence package distinguishes a Lean-checked candidate, an independently accepted theorem, and a certificate issued for an individual run.

## 10. References

- A. Harten, P. D. Lax, B. van Leer, *On upstream differencing and Godunov-type schemes for hyperbolic conservation
  laws*, SIAM Review 25 (1983).
- E. Tadmor, *Entropy stability theory for difference approximations of nonlinear conservation laws and related
  time-dependent problems*, Acta Numerica 12 (2003).
- J. Goodman, R. LeVeque, *On the accuracy of stable schemes for 2D scalar conservation laws*, Math. Comp. 45 (1985).
- B. Perthame, C.-W. Shu, *On positivity preserving finite volume schemes for Euler equations*, Numer. Math. 73 (1996).
- S. Gottlieb, C.-W. Shu, E. Tadmor, *Strong stability-preserving high-order time discretization methods*,
  SIAM Review 43 (2001).
- X. Zhang, C.-W. Shu, *On positivity-preserving high order discontinuous Galerkin schemes for compressible Euler
  equations on rectangular meshes*, J. Comput. Phys. 229 (2010).
- J.-L. Guermond, B. Popov, *Invariant domains and first-order continuous finite element approximation for hyperbolic
  systems*, SIAM J. Numer. Anal. 54 (2016).
- J.-L. Guermond, M. Nazarov, B. Popov, I. Tomas, *Second-order invariant domain preserving approximation of the Euler
  equations using convex limiting*, SIAM J. Sci. Comput. 40 (2018).
- J.-L. Guermond, M. Maier, B. Popov, I. Tomas, *Second-order invariant domain preserving approximation of the
  compressible Navier–Stokes equations*, Comput. Methods Appl. Mech. Engrg. 375 (2021) 113608.
- E. Chiodaroli, C. De Lellis, O. Kreml, *Global ill-posedness of the isentropic system of gas dynamics*,
  Comm. Pure Appl. Math. 68 (2015).
- J. Gorard, A. Hakim, *Shock with Confidence: Formal proofs of correctness for hyperbolic PDE solvers*,
  arXiv:2503.13877 (2025).
- S. Boldo et al., *Trusting Computations: a Mechanized Proof from Partial Differential Equations to Actual Program*, arXiv:1212.6641.

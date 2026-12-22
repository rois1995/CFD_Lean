# Roadmap: current state

Status date: 2026-12-15. Toolchain: Lean v4.36.0, Mathlib v4.36.0.

This file is a compact snapshot of what exists today. Historical detail belongs in `references/`, formal contracts in
`specifications/`, review records in `reviews/`, and theorem coverage in `catalog/`.

The [accepted fixed-mesh execution stack](../references/MD-euler-fv2d.md) runs scalar advection and 2D Euler through one indexed face loop and relates each real-valued step to its mathematical model.

## Core architecture

The library is organized into layered modules:

```text
Foundations/
Geometry/
Discrete/
Entropy/
Physics/
Schemes/
Time/
Exec/
Papers/
```

The project already contains both:

- cell-centered periodic finite volume for scalar Burgers;
- node-centered median-dual finite volume for Euler.

These are treated as different realizations of shared numerical concepts rather than one universal discretization.

## Euler / Roe / median-dual line

- M1--M4 are independently accepted.
- M5 is independently accepted for the six frozen single-update result groups. [Acceptance](../reviews/M5/Acceptance.md).
- The code includes exact-real Euler state/flux machinery, Roe averages and linearization, spectral decomposition,
  Roe numerical flux, median-dual geometry, boundary transfers, residual assembly and explicit Euler stepping.
- M6 multi-step composition remains open.

## Shared periodic 1D finite volume

FV1D implements one exact-real Rusanov–Forward Euler step for Burgers and ideal-gas Euler on the same
uniform periodic grid. The four frozen results cover B0 agreement, M1 equal-state flux, constant states and
conservation of the three Euler quantities. [Independent implementation acceptance](../reviews/FV1D/Acceptance.md) covers all four results.
[Contract](../specifications/FV1D.md) · [Proof map](../references/FV1D.md)

FVN repeats the first-order and MUSCL steps on a fixed non-uniform periodic 1D mesh, with one width per cell and
rescaled MUSCL differences. It is implemented with eight frozen results, three exact controls and a trusted
challenge for the scalar claims. The independent reviewer accepted the corrected candidate after the binding and
verification conditions were met. [Acceptance](../reviews/FVN/Acceptance.md).
[Contract](../specifications/FV1D-nonuniform.md) · [Proof map](../references/FV1D-nonuniform.md)

FVNA adds executable array kernels with one width per cell (first order shared by Burgers and Euler; Burgers MUSCL
with every limiter and SSPRK2/SSPRK3) and proves that over the reals they compute the FVN steps. The four frozen
results cover the refinement, the uniform-width specialization and the transferred FVN guarantees, with exact controls
and a trusted challenge for FVNA-M and FVNA-T. The [independent review](../reviews/FVNA/Acceptance.md) accepted the implementation.
[Contract](../specifications/FV1D-nonuniform-array.md) · [Proof map](../references/FV1D-nonuniform-array.md)

The shared oriented-trace interface, uniform/graded WENO and Burgers reconstructed execution are independently
accepted against the amended reconstruction scope at implementation baseline
`2a9fd68045d61b387dee853a3077cc56662ff6ea`. FVT and the reconstructed Euler path are independently accepted
against the same baseline, including the paired admissibility fallback, selected-face timestep policy and frozen
executable controls. This acceptance does not assert positivity of reconstructed updated cell means.
[Final acceptance](../reviews/FV1D/2026-11-29/Acceptance.md) ·
[WENO review](../reviews/FV1D/2026-11-29/Reconstruction_WENO_Final_Review.md) ·
[Euler review](../reviews/FV1D/2026-11-29/Euler_Reconstruction_Final_Review.md)

## Generic certificate engine (U5)

The accepted E1I-B, E1I-M and E1W-B rebindings use the shared FV layers.
The generic interval instance now covers ordered scatter, positive mass,
Forward Euler and the labelled tableau. The restart recurrence and the
Burgers fixed-grid shadow checker have independent qualification.
The exact rational E1, E1P, E1S and E1M checkers and production E1E
binding retain their accepted scope. [U5 acceptance record](../reviews/KERNEL-UNIFY/U5-Acceptance.md)

## Burgers line

Merged into `main`:

- B0: composable scalar FV core, Rusanov consistency, conservation, constants;
- B1: monotonicity, TVD and bounds under CFL;
- B2: SSPRK2/SSPRK3 and multi-step stability/conservation;
- B3: MUSCL/minmod reconstruction with TVD/bounds and SSP composition;
- B3b: MUSCL unlimited by default (central slope) with a limiter factor on top; limiters minmod, MC, superbee,
  van Leer, van Albada with one certificate `SlopeBounded θ`; TVD/bounds for `θ ≤ 2` with Euler/SSPRK2/SSPRK3; an
  exact overshoot example for the unlimited scheme;
- B4: scalar entropy certificates and semidiscrete Burgers entropy stability;
- E0: executable first-order array kernel, real-arithmetic refinement, native `burgers1d`;
- E0b: executable MUSCL array kernel (minmod), refinement, and transferred B3 guarantees;
- E0c: executable MUSCL array kernel with a limiter choice (none, minmod, MC, superbee, van Leer, van Albada),
  refinement for every choice, transferred B3b guarantees (sum for all; bounds and TVD for every limiter).

All Burgers milestones above are implemented, merged and accepted at `4c77f6e` by the
[implementation review](../reviews/Burgers-Implementation/Review.md). The revision-pinned
[scientific review](../reviews/Burgers-Implementation/Scientific_Review_2026-11-29.md) independently assessed the
trusted statements B0 through E0c as PASS with no mandatory correction. Human/domain-owner scientific approval is
granted for these statements at revision `a8f77fb30da85a28ec4d7db599d4c5ed04c8f147`.
[Human sign-off record](../reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md).
[Statement-by-statement handoff](../reviews/Burgers-Implementation/Trusted_Statements_Handoff.md).

## Finite-volume execution and assurance

The [v0.4 upgrade guide](../docs/guides/upgrade-v0.4.md) records the new evidence and the retained
[v0.3 case-file interfaces](../docs/guides/upgrade-v0.3.md). The following routes are implemented in the compiled
binary64 drivers. Conditions such as valid cell data, admitted traces and the
per-stage CFL still apply to individual runs.

| Driver and route | Implemented selections |
| --- | --- |
| [`fv1d`](../FVMain.lean) · periodic line | Burgers and Euler with first order, MUSCL and WENO-JS5 on implicit uniform, explicit equal-width and graded meshes. FE, SSPRK2 and SSPRK3. The 1D Barth–Jespersen spelling requires implicit uniform geometry and selects the MC branch. |
| [`fv2d`](../FV2Main.lean) · periodic Cartesian | Burgers and Euler with first order, MUSCL and WENO-JS5 with transverse reconstruction and face quadrature. FE, SSPRK2 and SSPRK3. |
| `fv2d` · periodic sheared | Burgers first order or MUSCL with the unlimited or Barth–Jespersen reconstruction. FE, SSPRK2 and SSPRK3. Directional limiters, WENO and Euler require the Cartesian route. |
| `fv2d` · indexed | First-order FE Burgers with prescribed exterior values or Euler with copy-owner exterior states. Explicit step and CFL-controlled fixed or adaptive runs. |

Rusanov is the default for both models. An explicit flux field is accepted
only for Burgers. HLL is first-order on the periodic line, periodic 2D and
indexed Burgers routes. The optional reconstructed-domain modes use the
implicit-uniform periodic line or the Cartesian grid. They check bounded
Burgers MUSCL, scale Burgers WENO, or check Euler MUSCL/WENO.
[Case-file guide](../docs/guides/case-files.md) ·
[Flux guide](../docs/guides/numerical-flux.md)

| Evidence | Status and scope |
| --- | --- |
| Shared FV closure and balance | The [C3 closure audit](../reviews/CONTRACTS/C3-Closure-Audit.md) records the active production bindings and archived kernels. [C1 and C1g](../reviews/CONTRACTS/C1g-Acceptance.md) cover exact-real periodic conservation or exterior-transfer balance for the respective operators. [C4](../reviews/CONTRACTS/C4-Acceptance.md) has independent acceptance for the scalar periodic Forward Euler transport and source contract. |
| Invariant domain | [BLK](../reviews/CONTRACTS/BLK-Acceptance.md) has independent acceptance for the exact-real first-order block contract. [BLK-HLLX](../reviews/CONTRACTS/BLK-HLLX-Acceptance.md) and [BLK-HO](../reviews/CONTRACTS/BLK-HO-Acceptance.md) have owner acceptance following independent contract freezes. Their exact-real theorems use the stated mesh, trace, partition, boundary and stage CFL assumptions. |
| Entropy | [B4](../reviews/Burgers-B4/Acceptance.md) covers semidiscrete scalar entropy. [C5](../reviews/CONTRACTS/C5-Entropy-Acceptance.md) covers exact first-order Forward Euler and SSP Rusanov on uniform periodic Burgers 1D, and the total quadratic entropy of its checked exact MUSCL and WENO callbacks. Native binary64 figures are diagnostics on a fixed case. |
| Native a posteriori certification | Eligible `fv1d` paths have scoped E1 evidence, including first-order Burgers interval and shadow replay, Burgers MUSCL interval and first-order Euler interval. [HO64](../reviews/CONTRACTS/HO-BINARY64-Acceptance.md) has independent acceptance for the weighted binary64 discrepancy certificate on uniform periodic Rusanov Burgers with MUSCL van Leer or WENO-JS5 and SSPRK3. Its runtime selects one matching per-method qualification record. Issuance depends on the requested method, provenance, its runtime guards and the error budget. HLL and the reconstructed-domain guard paths report machine evidence unavailable. [Run evidence](../docs/guides/run-output.md) |
| Native a priori SSPRK3 | [FP3-RUN](../reviews/CONTRACTS/FP3-RUN-Acceptance.md) has independent acceptance for the tested development executable and the implicit-uniform first-order Burgers Rusanov path. Both shadow producers have a five-prefix replay. Production use requires an authenticated record for the exact installed binary. The public v0.3.0 package does not supply that record. |
| Periodic multidimensional binary64 | [MD64](../reviews/CONTRACTS/FV-Multidimensional-Acceptance.md) has independent acceptance for fixed square periodic Cartesian Burgers and Euler, and the uniform periodic Euler line. It covers the three Rusanov SSPRK3 reconstructions and the conditional exact first-order Euler entropy bound. [Replay interface](../docs/guides/md64.md) |
| Segmented periodic replay | [F6](../reviews/CONTRACTS/FV-LONG-HORIZON-Acceptance.md) verifies ordered replay from decoded initial states for uniform 1D and square periodic 2D Burgers and Euler. The moving-shock fixture saves the native words and comparison geometry. [Capture and replay](../docs/guides/f6-segmented-replay.md). |
| Euler face policies (available, conditional guarantee) | Uniform periodic Euler 1D and square Cartesian 2D with first-order Rusanov and FE/SSPRK3. Select `scheme.rusanov_speed`, run with `--output DIR`, then use `--f7-verify DIR` with the same case. The replay checks realized face speeds, CFL and the entropy defect under the published state and gas hypotheses for the exact-real reference step. [Commands and scope](../docs/guides/f7-euler-face-policies.md). F9 audits combinations with reconstructed traces and physical boundaries. |
| Euler physical boundaries (available, conditional guarantee) | Bounded uniform Euler 1D and oriented indexed rectangular or sheared Euler 2D with first-order Rusanov and fixed FE/SSPRK3. Select `boundary_condition.kind = "euler-physical-v1"`, run with `--output DIR`, then use `--f8-verify DIR`. The stage ledger checks patch transfers and the signed exact-real entropy budget under the documented hypotheses. The vortex campaign is empirical. [Channel commands and scope](../docs/guides/f8-euler-boundaries.md). F9 starts with the shared reconstruction, face and stage contracts. |
| Qualified delivery | [Qualified release](../docs/guides/qualified-release.md) assembles the reviewed native evidence and matches FP3 and both HO64 installation records. The public source workflow publishes unsigned draft receipts. Production installation requires the authorized signer and approved private channel. |

An implemented selector and its observed output establish executable
support. Exact-real acceptance covers the conditions of its Lean statements.
A machine certificate is issued only when the corresponding checker
accepts the saved run with the required provenance and qualification.

The first-order uniform Burgers manifest labels the C3-UNIFORM schedule
refinement as candidate. The 2D Burgers SSP refinement includes archived
MD-BURGERS-2D bindings and their [shared successors](../specifications/CONTRACTS-C3-periodic-stage-dispositions.json).


## F9 integration candidate

These entries describe capabilities exercised in the F9 draft chain.
Cumulative acceptance and release are pending. EPO and both blend
policies check the decoded reconstruction moment at entry against
the frozen binary64 bound. EPO checks the selected samples again
after scaling. The [stage guide](../docs/guides/f9-euler-stages.md#reconstruction-mean-and-quadrature)
describes the registered layouts and provider limits.

| Candidate route | Installed evidence and remaining coverage |
| --- | --- |
| `fv1d` Euler line and `fv2d` affine quadrilaterals | `f9-stage-v1` captures and replays performed MUSCL and WENO-JS5 stages on selected periodic and physical cases. The reports include stage clocks, sample data, applied transfers and signed boundary accounting. The integrated tuple checker derives exercised routes from native receipts. Complete applicable tuple coverage remains open. |
| Reconstructed periodic Euler line | Installed captures and replays cover all 384 Forward Euler fixed-step selectors across implicit uniform, explicit equal-width and graded lines, including geometric Barth–Jespersen. A separate installed pilot verified 42 combinations of periodic line grid producer, reconstruction and report format. All 21 compact traces replayed and expanded to the same numerical stages as their ordinary counterparts. It checked the realized widths and centers, equal-width parity and refusal of wrong geometry or reuse with different case bytes. The individual stage endpoints were compared against an independent reconstruction. The corresponding suite also checks the remaining tableau and schedule combinations. |
| Reconstructed periodic Euler plane | The installed Forward Euler fixed-step pilot replayed 256 Cartesian and sheared cases across the reconstruction, correction and speed choices. Independent normal and transverse moment fits checked the raw stage samples, including the WENO interior nodes. The remaining tableau and schedule combinations have their own CI groups. |
| Periodic and indexed Euler first order | Installed controls exercise implicit uniform, explicit equal and graded periodic widths in `fv1d`, and periodic or copy-owner rectangular and affine sheared grids in `fv2d`. All four speed routes, all three tableaux and all four schedule forms run on each geometry. Each replay refuses a changed stage clock. The checked polygon draft extends first order to triangles, nonaffine cells and mixed incidence with compatible physical or copy-owner boundaries. The older quadrilateral and physical-v1 routes keep their recorded formats. The high-order affine variants have their own integration row. |
| EPO and conservative face blend | Installed controls exercise both corrections in 1D and 2D. EPO met the frozen four-grid smooth-contact thresholds for MUSCL and WENO-JS5 in both dimensions, using the checked quadratic auxiliary closure for 2D MUSCL. The strict blend missed the frozen 1D order thresholds. Twelve bounded MUSCL/EPO cases with exact weak-budget equality pass isolated capture, replay and independent comparison across FE, SSPRK2 and SSPRK3. Multi-step controls exercise inherited identities across stages and step boundaries. Both verifiers reject forged identities. The installed 1D and 2D MUSCL controls verify that the joint cell budget rejects two individually admissible face corrections. The 8×8 common-time refinements reached the ordinary report limit. [Campaign evidence](../reviews/CONTRACTS/FV-Euler-HO-Campaign.md). |
| Reconstruction-budget blend | Isolated installed FE and compact SSPRK3 controls run in both dimensions, with independent checks of decoded allowances and replay rejection of altered receipts. The 1D smooth refinement met the original order floors and both activity floors for MUSCL and WENO-JS5. Both schemes passed the unmapped four-level spatial controls through 128² on the isolated a7fe13ed candidate with all finest-grid interior faces active. The observed interior slopes were 1.905 for MUSCL and 5.060 for WENO-JS5. Both passed the compact 32/64-step comparison at t = 1/8. The isolated binary with the direct zero-allowance low-endpoint check also met the four-grid MUSCL thresholds on the line, with 125 of 127 active faces. The ordered boundary regimes, high-only fallback and retained refusal controls have isolated replay evidence. The cumulative CI now runs the mapped and unmapped refinement and compact common-time comparisons on its installed binaries. The weak and direct low-endpoint checks now both validate exact cancellation on nonzero uniform states in both dimensions. The aligned, cut-cell, compact-pulse and exact oblique-contact pilots replayed 48 discontinuous inputs. None produced a signed reduction on a prescribed jump face. The separately frozen local criterion has a replayed WENO-JS5 line witness with paired translation and removal. Neither MUSCL route produced a qualifying probe on the shared stress case. The WENO plane cases replayed, and the fixed-vector intervention audit reached its frozen runtime cap. Final candidate replay and complete tuple coverage are pending. |
| Cyclic and rotated indexed tensors | Isolated installed controls on cyclic, quarter-turned and oblique cells exercised the shared chart witness, reconstructed sites and oriented boundary transfers. The affine spatial first-order comparison and axis-limit refusal were exercised. The 24 frozen complementary oblique contacts passed capture and replay. The 16 refusals on the original oblique open inputs remain part of the evidence. Full mapped refinement and variant coverage remain open. |
| Nominal bounded MUSCL paired activity | Amendment 8 assigns 1,920 original and companion pairs across the ordinary and compact profiles. The isolated pilot preserved the inactive historical transfers and observed effective high-order transfers in all 40 companion cases. Audited resume completed the outstanding role in each profile without reconstructing the completed role. The full paired campaign and candidate coverage remain pending. [Scope and gates](../specifications/CONTRACTS-FV-EULER-HO-amendment-8.md). |
| Nominal Euler refusal and dispatch controls | The original refusal and the positive path have separate receipts. The isolated A10 audit verified 42 positive and 42 negative roles over 71 distinct selector keys. The five revised EPO paths exercised a radial factor strictly between zero and one in the designated cell. Each original EPO receipt covers the mean-budget rejection on its own input. Positive path evidence applies to the preregistered replacement input. Cumulative validation remains pending. [A9 scope](../specifications/CONTRACTS-FV-EULER-HO-amendment-9.md) · [A10 scope](../specifications/CONTRACTS-FV-EULER-HO-amendment-10.md) · [Ten revised witnesses](../specifications/CONTRACTS-FV-EULER-HO-amendment-10-open-ten.md). |
| Nominal transfer-rounding refusal controls | Three original stage inputs reproduced their signed entropy-budget rejection on the installed binary. The three independently frozen affine-contact inputs passed replay and all applicable controls on five distinct selectors. The audit verified both roles per input. The original refusals retain their status, and cumulative validation remains pending. [A11 scope](../specifications/CONTRACTS-FV-EULER-HO-amendment-11.md). |
| Compact Euler stage traces | Both installed drivers capture and replay `f9-stage-compact-v1` and expand an individual ordinary step after full verification. The draft batch exporter returns all independent ordinary-stage inputs from one verified compact replay. Isolated controls exercise the publication commit point and checkpoint recovery. Independent overlap checks bind the ordinary and compact formats to each exercised selector and visit shape. The affine compact campaign assigns one producer per audited group and retains the 345,600 applicable selector keys. An isolated paired pilot verified the same compact and expanded payloads and preserved a face refusal. The complete candidate's CI remains open. On the frozen 8×8 cases, all four 32/64-step comparisons at t = 1/8 replayed and met the common-time separation threshold. [Commands and scope](../docs/guides/f9-euler-stages.md#compact-stage-traces). |
| `fv2d --f9-spatial` | One prescribed Forward Euler visit on a validated affine chart with separate input and report limits. A packaged MUSCL/EPO case replays from an isolated installation. [Commands and scope](../docs/guides/f9-euler-stages.md). |

## Verification infrastructure

The repository currently uses:

- frozen specifications/result maps;
- trusted statement modules;
- bridge theorems;
- `KernelAudit.lean`;
- verifier fixtures and `scripts/verify.py`;
- raw-type/evidence pinning;
- `lake comparator --paranoid` challenge checking;
- theorem catalog generation and coverage checks.

## Paper integration

JST paper material has been folded into `CFDLean/Papers/JST1/`. The catalog contains the current paper theorem set,
with some proofs delegated to the generic numerical core. Remaining paper gaps and acceptance status are tracked in
the roadmap and review records.

Status (2026-11-27, status `candidate`): 121 frozen paper-1 statements, all proved with standard axioms
(`specifications/JST1/P1.md` .. `P8.md`; 37 delegate to MC-N). P4: `prop:wallJST`, `prop:consistency`(b),(c),
`prop:sstpde`, `lem:sstentropy` Hessian. P5: the Ismail-Roe flux is smooth near the diagonal and `F^IR - mean =
O(|y||Δu|²)` (gap G6, Lean side), and bridge theorems from the paper's Euler definitions to M1 (differences in
`P5.md`). P6: `∫_T φ_i = m_T` with the Lebesgue integral, `|T| = |det|/d!`, and the Galerkin form of
`prop:consistency`(b). P7: `lem:avg` for general hexahedra, prisms and pyramids whose pulling sub-tetrahedra keep
one orientation, and a twisted-cube counterexample without that hypothesis (paper gap G8). P8: a valid trilinear
hexahedron whose Kuhn split is not a triangulation, and a conforming 8-cell mesh of valid hexahedra whose interior
vertex 13 has `Σ_k n_13,k = (0, 0, 7/30) ≠ 0` (G8). Paper gaps for the paper session:
`specifications/JST1/PAPER_GAPS.md` (G1-G8 fixed in the paper on 2026-11-27; current reference
`/media/rausa/4TB/SU2_Versions/SU2_NewJST/Handbook/paper1/paper1.tex`; two P6 notes remain).

## Current architectural limitation / next stress test

The cell-centered Burgers line and the indexed and periodic 2D drivers now
reuse the shared FV layers. The next verification steps extend
trajectory-level binary64 certification and fully discrete entropy on
selected routes. See the [ordered next steps](NEXT.md#finite-volume-verification).

See:

- `roadmap/NEXT.md` for actionable work;
- `roadmap/FUTURE.md` for longer-horizon CFD goals;
- `roadmap/PRINCIPLES.md` for design rules that should remain stable.

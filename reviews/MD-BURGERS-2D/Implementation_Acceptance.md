# MD-BURGERS-2D implementation acceptance

**Independent verdict: ACCEPT.** The review accepted all six frozen claims and found that the
implementation met conditions 1–4. The verdict was conditional on green Integration CI at the
reviewed head. That check passed. [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47421386275)

- PR [#142](https://github.com/rois1995/CFD_Lean/pull/142)
- Reviewed implementation `ca7be1bed0447764aeea490ba38e8849c139b646`
- Reviewed base `1be86f2990fa3a67151d2ad77ea1f92a7389c0c6`
- Contract revision `84307852031243252f4e1829253e5b3a6c758364` and
  [freeze record](Contract_Freeze.md) pinned at `5c1afb862e9e16e27b955d1e96028da609436431`

This independent review supersedes the interim CONTINUE review. It found no blocking items.
The 24 public bindings cover residual balance and conservation (C), constant-state preservation (K),
cell and face relabeling (R), first-order reduction with supplied zero factors (Z), indexed exact-real
refinement (E), and SSPRK2/SSPRK3 refinement (S). The reviewer checked that none exposed a private
definition and that the inherited kernels and frozen oracle were unchanged.
[Proof map](../../references/MD-burgers-2d.md)

| Freeze condition | Reviewed evidence |
| --- | --- |
| 1. Stage speed and CFL | The reviewer independently reproduced all five exact rational speed controls, including coincident face records and Barth–Jespersen traces. The native suite exercises a stop at stage 2 of step 1 with no completion manifest. |
| 2. Shear constant | The native regression checks the expression constant against the mesh shear in all seven committed Burgers cases. |
| 3. Certificate flags | The periodic case parser exits 1 before output for the four 1D certificate flag families. |
| 4. Byte identity | The hosted continuity job compared console output and saved files for eight periodic advection runs and four fixture runs against `47cd8d6a946a412fd47059b58bbd6e4ded658cd7`, which has the same Lean sources as the reviewed base. |

The reviewer ran the frozen Python oracle and checked all 645 entries of the reviewed evidence
manifest. Hosted checks supply the Lean build, production replays, and native regressions. The reviewer
did not run those checks locally or inspect the GitHub comments. The smooth study rates and the
before/after shock frames are empirical. [Implementation evidence](Implementation_Evidence.md)

## Follow-up from the review

- The verifier retains the frozen inherited kernel pins. The hosted byte comparison guards driver
  continuity. The redundant check on the historical driver hashes was removed.
- The evidence records the SVG and VTK frame digests alongside their times and steps.
- The run-output guide documents prefix rejection for every periodic case. The Burgers regression
  exercises all four prefixes.
- The one-step matrix already exercises a non-adaptive fixed final time across both meshes, all
  reconstruction modes and all integrators. A separate regression exercises a zero initial speed.
- MD-BURGERS-2D-M remains a separate contract for a first-order maximum principle and monotonicity.
  The freeze-stage observations at CFL 1 and 1.1 remain empirical. [Roadmap](../../roadmap/NEXT.md)

# MD64 independent acceptance

The cumulative reviewer issued **ACCEPT** for the five frozen MD64
results with no mandatory findings. Claude Code 2.1.347 ran Claude
Opus 5.5 at medium effort through the `claude-poli` wrapper in plan
mode. The review used a clean detached checkout and checked the Git
identities, all 25 new result bindings, the unchanged 1,126 existing raw
type pins, the exact source-pin amendments, the CI receipts and the
scientific controls. The review session is
`b8f43f00-2255-48ed-adf3-eb0ac2dd12b3`. The unmodified private JSON
verdict has SHA-256
`b57baae97fb7a53044e9d29f0a1c0507513f11d75a545b4282c5615858ac4e29`.
The original English verdict remains archived separately from the source
tree. [Acceptance PR and hosted receipts](https://github.com/rois1995/CFD_Lean/pull/366).

| Identity | SHA |
| --- | --- |
| Review base B | `cdb77305a63c9221f4708a3e59f3194253ca7d6a` |
| Review head H | `fb5e1e8ea757961088ba41cd2c398cd7631ff05a` |
| Review tree T | `6103e5297cee60fdb64559a13686a6d5e1237879` |
| GitHub test merge | `fe04f10f6aa9e9ee014241b5d04c03ce5b1a5da3` |
| Integration merge on `develop` | `a10dc3edd57fed1deb9138c158a8bb9e4f41c98d` |

Both merge commits have B and H as ordered parents and T as their tree.
The freeze and its two subsequent source amendments are included
through the proposal, amendment and component PRs. [Integration commit](https://github.com/rois1995/CFD_Lean/commit/a10dc3edd57fed1deb9138c158a8bb9e4f41c98d).

| Claim | Accepted scope |
| --- | --- |
| MD64-B | Oriented Cartesian Burgers conservation and quadratic entropy balance, conservative exact first-order fallback, and accepted explicit MUSCL and WENO row reductions. |
| MD64-E1 | Binary64 prefix bounds and checked thermodynamic, CFL and stage data for first-order, van Leer MUSCL and WENO Rusanov SSPRK3 on the fixed uniform periodic Euler line. |
| MD64-E2 | The corresponding six-slot host-step records on periodic fixed square Cartesian Euler, including native admissibility selection and per-stage CFL. |
| MD64-E-ENT | Convex physical entropy of the associated exact first-order Euler update under the face-entropy, admissible bar-state and cell-coefficient conditions, in one and two dimensions. |
| MD64-RUN | Native replay and exact case and solver identity bindings, deterministic one-retry arithmetic, typed controls and historical compatibility under the frozen geometry, method and runtime restrictions. |

The archive includes nine nonconstant native trajectories, four
completed prefixes per method for Cartesian Burgers and line Euler and
seven for Cartesian Euler. First order and MUSCL used 160-bit interval
arithmetic and WENO used 1024-bit arithmetic. The independent oracles
computed the nine trajectories and both Euler jump cases. Rigorous log
enclosures confirmed strict physical entropy decrease for the exact
contact fixtures. The result map lists the separate premises of the
Euler physical entropy theorem and the scope of the rounded signed
native diagnostics. [Exact artifacts and comparator](https://github.com/rois1995/CFD_Lean/actions/runs/49551183281).

The two exact MD64 workflows each passed 16 jobs. Their 13 independent
report files were byte-identical across the two GitHub test merges.
Against each of v0.3.0 and the previous `develop`, 51 legacy cases
retained 2,884 ordinary result files and four embedded certificate
identity checks. Three intentional opt-in attempts on unsupported meshes
were refused against each baseline. The 81 convergence runs support
empirical spatial and temporal comparisons at their recorded grids.
[Independent controls](https://github.com/rois1995/CFD_Lean/actions/runs/49551183281/artifacts/16887746491), [legacy comparison](https://github.com/rois1995/CFD_Lean/actions/runs/49551183281/artifacts/16885069467).

The nonfinite control exercises the shared slot checker. GitHub run
metadata and pinned input digests bind the independent-control ZIP to
the candidate. The replay tables record the exact saved Cartesian
timestep sum and the difference of `2^-62` from the requested
binary64 target. The floating-point Burgers convergence reference
belongs to the empirical study. [Frozen contract](../../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-proposal.md), [result map](../../specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json).

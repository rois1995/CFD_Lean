# BLK independent implementation acceptance

Claude Opus 5.5 at medium effort accepted all seven BLK claims at the integrated
`develop` revision `986131332e50121ceebe374f58243d5792e650de`, tree
`f5a70939f6824962fff3552e22300947b9221d84`. This was a combined review after
the four implementation PRs merged. The reviewer compared the statements
and proofs to the frozen proposal and independently recomputed all seven
rational controls by hand. The review covered the supplied text and hand
calculations. Hosted CI and its artifacts provide the build, executable
replay and audit evidence. The review session was
`ccc2767f-bbc5-46a6-abf1-06ebe2146ccc`.
[Frozen proposal](../../specifications/CONTRACTS-BLK-proposal.md) ·
[Scope review](BLK-Contract-Freeze.md) ·
[Result bindings](../../specifications/CONTRACTS-BLK-results.json) ·
[Proof map](../../references/CONTRACTS-BLK.md)

| PR | Integrated revision | Matching CI tree | Final Integration CI |
|---|---|---|---|
| [#321](https://github.com/rois1995/CFD_Lean/pull/321) | `02b25ee13fdf3b573bfcc8c1cdd674d4129e7c17` | `4f639098e237290eaa00aac6b1feb02680284334` | [49184208089](https://github.com/rois1995/CFD_Lean/actions/runs/49184208089) |
| [#322](https://github.com/rois1995/CFD_Lean/pull/322) | `3c07d44ba20f7cdb686f1b1b7e6c53f0185b1215` | `d9c2b395a25abc3dd45b1f48cfe23b5eb9c51d20` | [49189138209](https://github.com/rois1995/CFD_Lean/actions/runs/49189138209) |
| [#323](https://github.com/rois1995/CFD_Lean/pull/323) | `bc69cc8fe5c2ce50c06fecb0996668938a4baa38` | `af0919f7ab3dcb7baba644cb137d583e453cc466` | [49196653650](https://github.com/rois1995/CFD_Lean/actions/runs/49196653650) |
| [#324](https://github.com/rois1995/CFD_Lean/pull/324) | `986131332e50121ceebe374f58243d5792e650de` | `f5a70939f6824962fff3552e22300947b9221d84` | [49202226018](https://github.com/rois1995/CFD_Lean/actions/runs/49202226018) |

The final Integration run verified equality of the committed and regenerated
evidence. Its provenance artifact records the same tree as the integrated
revision. The audit binds 49 BLK declarations, including four existing
theorems. All 985 historical pretty and raw type records match the frozen
baseline byte for byte. The 45 new pins bring the full inventory to 1,030.
All bound declarations use only standard Lean axioms. The raw-types file
has SHA-256 `173ff068dbce50e956b88a219eb910b354abba9369ec25b0aecdc5bbca15fe4b`.
[Final CI tree provenance](https://github.com/rois1995/CFD_Lean/actions/runs/49202226018/artifacts/16712719656) ·
[Pinned raw types](../../evidence/raw-types.json) ·
[Verification inventory](../../evidence/verification.json)

## Claim dispositions

| Claim | Verdict | Basis |
|---|---|---|
| BLK-LOCAL | Accepted | The kernel's signed scatter and the convex update use the same ordered face occurrences. The hypotheses on measure, cancellation and coordinate round trip are local to the concluded cell. The periodic and indexed scatter bridges use the same signed sum. |
| BLK-FE | Accepted | Additivity and mesh closure cancel the physical fluxes. The boundary contract and the selected coordinate round trip give admissible face traces. The executable cell-rate sum uses the same contributions as the residual. |
| BLK-TIME | Accepted | Each guard checks the stage label, time, timestep and input read from the interpreter's actual prefix. The proof covers slot zero and empty tableaus, and binds FE, SSPRK2 and SSPRK3 to their convex blend contracts. |
| BLK-PATH | Accepted | At every Forward Euler call, the actual input supplies a nonnegative timestep, the coordinate round trip and the local CFL. Model convexity preserves the invariant under the kernel blend. |
| BLK-INST | Accepted | Rusanov, signed upwind, Burgers and indexed Euler use their respective local flux identities. The Euler split stays strictly admissible and has half the endpoint speed per contribution. The zero-area branch gives zero transfer. All three mesh families and both exterior rules instantiate their contracts. |
| BLK-RECOVER | Accepted | The two periodic spatial and two SSP statements retain their original types and use the shared proofs. The exact-real indexed Euler step agrees with the indexed API, using `step_eqGeneric` and its `advance_eqGeneric` bridge. FE, SSPRK2 and SSPRK3 preserve strict admissibility under their stated hypotheses. |
| BLK-EXT | Accepted | The two Davis speeds bound the whole trace interval for either sign of the projected area. HLL's intermediate state is a convex combination and yields both flux identities. The shared path theorem gives the interval on all three mesh families. Integration CI ran the extension scope check from the merged base of PR #324. |

The owner-mean comparison against the Float driver's selector is a Lean
example in the [indexed Euler replay](../../benchmarks/ReviewCases/BlockEuler.lean).
The accepted mathematical guarantees are exact-real. The rational fixtures
exercise the shared arithmetic on their stated inputs.

## Replay

Run these checks at the accepted revision with the pinned toolchain.

```sh
lake build --wfail +ReviewCases.BlockControls +CFDLean.Exec.FV.Contracts.Blocks.Extension.Paths
python3 benchmarks/ReviewCases/blk_invariant_oracle.py
sha256sum --check --quiet evidence/SHA256SUMS
```

| Control | Result independently confirmed |
|---|---|
| (a) Triangle upwind | At `dt = 1/8`, the CFL holds and the means are `(3/2, 63/16)`. At `dt = 1/2`, the CFL fails and the means are `(0, 3/4)`. |
| (b) Reversed normal | The first closure defect is `(-2, 0)`. The CFL holds and constant means become `(5/4, 1)`. |
| (c) Negative blend | The Forward Euler result is `0` and the tableau finishes at `-1/4`. |
| (d) Forced HLL signals | The periodic output is `(15/8, 33/16, 17/16)`. The second mean leaves `[1, 2]`. |
| (e) Indexed Euler | At `dt = 3/8`, split factors `(3/4, 9/16)` pass and bar factors `(3/2, 9/8)` fail. Densities become `(17/8, 23/8)` at pressure `2`. |
| (f) Repeated faces | The occurrence count gives rate `6`. The output is `-1/2` at the rejected timestep `1/2` and `1/2` at timestep `1/6`. |
| (g) Asymmetric pair | HLL gives `1/2` and Rusanov gives `1/4`. |

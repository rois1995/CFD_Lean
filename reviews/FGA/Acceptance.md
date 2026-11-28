# Independent FGA acceptance

The independent reviewer froze the contract and accepted the implementation for FGA-F, FGA-R and FGA-U in
[PR #80](https://github.com/rois1995/CFD_Lean/pull/80). The reviewer requested no mandatory changes.
Hosted Integration CI and Documentation CI passed on the reviewed head.

| Review input | Revision |
|---|---|
| Reviewed implementation | `adb6f9220c6fece7f0ebd2154a8a9aaad29b08ab` |
| Reviewed base | `379a32e542d86cff5b7903c11cb5c4aaae94a0cc` |
| Frozen contract | `c8f0fd8cc45b2f4f8d84e81a4e63ff68b40f5d27` |

Per-face transfers, signed scatter and per-cell volume updates reproduce the mathematical fixed-mesh scalar method over the reals. FGA-R is entrywise correspondence for additive commutative group states. The rational fixture replays include independent relabelings and malformed input rejection. The approved executable geometry uses two area coordinates.

The reviewed [result bindings](../../specifications/MD-scalar-array-results.json) are

- FGA-F · `CFDLean.Exec.Mesh2D.interior_refines`, `CFDLean.Exec.Mesh2D.boundary_refines`
- FGA-R · `CFDLean.Exec.Mesh2D.scatter_refines`
- FGA-U · `CFDLean.Exec.Mesh2D.scalar_step_refines`

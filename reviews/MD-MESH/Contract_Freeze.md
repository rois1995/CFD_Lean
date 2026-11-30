# Independent freeze of the periodic Cartesian and sheared mesh

**Decision: freeze MD-MESH-G, MD-MESH-I and MD-MESH-X as written.**
The external reviewer found no blocking items.

| Pin | Value |
| --- | --- |
| Reviewed revision | `62b07fde1c85ca88275d63a02a08c9ab3bbfdce5` |
| Reviewed parent | `0751beb5574361a9f602df7f69ddca9bbe88bc92` |
| Proposal SHA-256 | `631fd3b12ea2e6e16b54efaeeb51bbf3db814da125020773dbd3c999865a8b09` |
| Oracle SHA-256 | `28029498a27da5ff981157b60a4c9594b4da1aa5189efb1d18e0ec24525ab93f` |

The frozen claims cover the lifted cell geometry and Lebesgue centroid, deterministic indexing
and orientation, and arithmetic-polymorphic mesh generation with exact-real refinement.
The translated shared-edge coincidence is descriptive and exercised by the oracle.
It adds no theorem obligation to the reviewed MD-MESH-G scope.

MD-MESH-LR remains deferred. The proposed LR seam amendment requires a separate freeze after
independent LR implementation acceptance is recorded. This record freezes the contract.
Mesh implementation and its independent acceptance are later checkpoints.

[Exact proposal](../../specifications/MD-periodic-mesh-proposal.md) ·
[Exact rational oracle](../../benchmarks/ReviewCases/periodic_mesh_oracle.py) ·
[Deferred LR amendment](../../specifications/MD-linear-reconstruction-amendment-1.md) ·
[Proposal PR #100](https://github.com/rois1995/CFD_Lean/pull/100)

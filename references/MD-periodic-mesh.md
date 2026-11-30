# Periodic two-dimensional mesh proof map

The [reviewed contract](../specifications/MD-periodic-mesh-proposal.md) is pinned by the
[independent freeze](../reviews/MD-MESH/Contract_Freeze.md).
The [result map](../specifications/MD-periodic-mesh-results.json) binds G, I and X.
MD-MESH-LR is [independently accepted](../reviews/LR/Amendment-1_Acceptance.md) under
[LR amendment 1](MD-linear-reconstruction-amendment-1.md).

| Result | Proof route |
| --- | --- |
| MD-MESH-G | The coordinate shear has determinant one and preserves Lebesgue measure. Reflection about the supplied center preserves the lifted cell and its measure, so the position integral is the volume times that center. Edge formulas reduce to the four tangents. Cell closure uses permutation of the neighbor records in each direction. |
| MD-MESH-I | Finite product equivalences encode the row-major cell and directional face blocks. The rotation gives the modular next index and has no fixed points under the size hypothesis. The accepted geometry relabeling transports the records. |
| MD-MESH-X | The arithmetic-polymorphic generator fills the existing typed mesh vectors and the separate point vectors. The real interpretation agrees with the mathematical fields under the same index equivalences. The generator stores the squared scale. |

The [Lean replays](../benchmarks/ReviewCases/PeriodicMesh2D.lean) inspect the indexed results
and mathematical lifted geometry. The [independent rational oracle](../benchmarks/ReviewCases/periodic_mesh_oracle.py)
computes polygon moments and tests further shear and resolution combinations.
Translated shared-edge coincidence remains descriptive and oracle-checked under the freeze.
The implementation has [independent acceptance](../reviews/MD-MESH/Acceptance.md) for G, I and X.

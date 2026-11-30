# Independent implementation review of FG-R

Scientific source `3518a2f3fe64e56fe71d7935edca8654ad57b66b`, parent `ac2701a2481a52aec8e6463db233710d7dba49b9`.
[PR #79](https://github.com/rois1995/CFD_Lean/pull/79) pins the final candidate containing this record and machine evidence.
The [contract](../../specifications/MD-fixed-geometry-proposal.md), [external freeze](Contract_Freeze.md) and
[proof map](../../references/MD-fixed-geometry.md) identify the scope. Implementation acceptance is a separate verdict.

1. Check the four fields in `FixedMesh.Geometry` and the direction of the three equivalences in `Geometry.reindex`.
   Verify that incidence comes exclusively from `Assembly.Interfaces.reindex` and that relabeling preserves orientation.
2. Inspect `FixedMesh.residual_reindex` for arbitrary additive commutative groups and `FixedMesh.step_reindex` for
   real modules. Trace each new cell's state and denominator through `c.symm`. Check closure transport on area vectors.
3. Inspect `ScalarAdvection.geometryResidual_reindex` and the two concrete controls. Check that the *recomputed*
   scalar fluxes agree with the transported transfers. The triangle retains shared flux `6` while the new second
   denominator is `1`. Patch residuals are `(8,1,3,6)`. Its interior transfers are `(4,−2,−4,2)` and its boundary
   rate is `18`. Check all eight relabeled exterior values and all four updated means.

## Local validation

Compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lean 4.36.0, Linux x86_64. Lean ran with
`LEAN_NUM_THREADS=2`, `MemoryMax=16G` and `MemorySwapMax=0`. The captured outputs below all had exit status 0.
Compare hashes of deterministic evidence when replaying. Build logs may include local timing and cache state.

| Command | Captured output SHA-256 |
|---|---|
| `lake build --wfail CFDLean.Discrete.FixedGeometry CFDLean.Schemes.ScalarAdvectionGeometry ReviewCases.ScalarAdvection ReviewCases.FixedMeshAssembly` | `eb3b2caf374c3c291a6e0647c099a6ddca3901ff5a1cb0710e10ae4a02837a38` |
| `lake build` | `31f8a5ba2824993287dab21675625d55831abc85589479f0d1882f3a00857130` |
| `python3 scripts/verify.py --record-raw-types` | `e28b9865c8c448448feec4ee74fe1e2c5ea3453e893d2dc45fe240a41d579b50` |
| `python3 scripts/verify.py` | `16f04c9424c604b46ff9ad4ce030e081ba61c41b848029dcb532518f6f547be2` |
| `sha256sum -c evidence/SHA256SUMS` | `db5e2ab0210ae0b70f759fd6231e88f3f08c7c3e02e6460d14edfd134bc10e35` |
| `python3 -m unittest discover -s scripts -p test_verify.py` | `c6c0ec284dc996e9646d789fabf823f91e87917515230fa7411b4b122ad5f9ef` |
| `PYTHONPATH=scripts python3 -m unittest test_capabilities test_graph_docs test_import_graph test_docs_site` | `9198cea90db4d6cf77cef78177c9b4643e94fdeb477bc70bbc256e69c54a09b5` |
| `python3 -m mkdocs build --strict --site-dir /tmp/cfd-fg-site` | `76a5399fa8a6f0e055f6c97d4c5b64f48b139930b16b06a4206b484ed8dce073` |

The verifier checked 631 promised types. All 629 parent entries retain both their pretty and raw types. Only the two FG-R declarations were added. Executable storage, index validation, array refinement and new physical models are outside this implementation.

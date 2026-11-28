# FGA provisional implementation review

Stack parent `379a32e542d86cff5b7903c11cb5c4aaae94a0cc`. Source and regenerated-evidence revision `81aadc4e46e3878e65729b5dbddcac59b469dae9`.
The draft PR pins the final head containing this handoff. Independent approval is pending.
The [proof map](../../references/MD-scalar-array.md) names the claims, implementation, controls and exclusions.

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux x86_64.
Local Lean runs used two threads, a 16 GiB memory limit and zero swap allowance.
Output hashes identify the captured runs. Timings and cache messages can vary on replay.

| Command | Exit | SHA-256 of combined output |
|---|---|---|
| `lake build --wfail CFDLean.Exec.FixedMeshRefinement ReviewCases` | 0 | `6c4b9862722031d1f49681e40659f8f6ebc96975a67f7bea5f60a4ebf575875c` |
| `lake build` | 0 | `1448d758e38f168a7880e2d7444fad213d45f7f27b7b6644290afc6ba36d85a2` |
| `python3 scripts/verify.py` | 0 | `653c271f628061c1d25c177e93032d9131ff954737449aec4d651ea76589ab3f` |
| `sha256sum -c evidence/SHA256SUMS` | 0 | `d0ee039c478d0be767247f8a9df903ac6bfb2952129c5e43ca19069d5036351a` |
| `Catalog, both graph generators, documentation and verifier checks below` | 0 | `eeccc5472f3b992f0c2a58796a92a545ad464efc7e034b2b1180172707f09b37` |

The documentation check runs `python3 scripts/catalog.py --check`, `python3 scripts/generate_capabilities.py --check`,
`python3 scripts/generate_import_graph.py --check`, `PYTHONPATH=scripts python3 -m unittest test_capabilities test_graph_docs test_import_graph test_docs_site`,
`python3 -m mkdocs build --strict`, `python3 -m unittest discover -s scripts -p test_verify.py` and `git diff --check`.
See `evidence/SHA256SUMS` for deterministic source hashes and `evidence/raw-types.json` for theorem types.

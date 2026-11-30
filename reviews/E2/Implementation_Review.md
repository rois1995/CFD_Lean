# E2 provisional implementation review

Stack parent `adb6f9220c6fece7f0ebd2154a8a9aaad29b08ab`. Source and regenerated-evidence revision `f33073cd7837197b8595f65f585423fd25d44deb`.
The draft PR pins the final head containing this handoff. Independent approval is pending.
The [proof map](../../references/MD-euler-fv2d.md) names the claims, implementation, controls and exclusions.

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux x86_64.
Local Lean runs used two threads, a 16 GiB memory limit and zero swap allowance.
Output hashes identify the captured runs. Timings and cache messages can vary on replay.

| Command | Exit | SHA-256 of combined output |
|---|---|---|
| `lake build --wfail CFDLean.Schemes.FixedMeshEuler CFDLean.Exec.Euler2DRefinement ReviewCases fv2d` | 0 | `76b1fad912c9842a42d90c1d321600d611eb425018ab8553e9806371a1269977` |
| `lake build` | 0 | `6cd5277f9cef4ee0b51386a27308d4f748cae246707ffe10612f615b789f6d5c` |
| `python3 scripts/verify.py` | 0 | `a0bed4df6ac6af3da35a9b3a62c046b7bf8b41210f4bc4ef0a7ca846ceccaf52` |
| `sha256sum -c evidence/SHA256SUMS` | 0 | `2db40aa6e9df6efa66de2c49b023e9713f079f4a5fc3f0b0080ffe7b6656a88e` |
| `Catalog, both graph generators, documentation and verifier checks below` | 0 | `91d68b09aa666b3e7cb691b5c03daf57d2942bff805b2c8737d717cfb6c1dad6` |
| `python3 scripts/test_fv2d.py -v` | 0 | `64495901bc793c72f30a55b8f6b1827dda248260cd13a8710e7f6e0519ecaa3f` |

The documentation check runs `python3 scripts/catalog.py --check`, `python3 scripts/generate_capabilities.py --check`,
`python3 scripts/generate_import_graph.py --check`, `PYTHONPATH=scripts python3 -m unittest test_capabilities test_graph_docs test_import_graph test_docs_site`,
`python3 -m mkdocs build --strict`, `python3 -m unittest discover -s scripts -p test_verify.py` and `git diff --check`.
See `evidence/SHA256SUMS` for deterministic source hashes and `evidence/raw-types.json` for theorem types.

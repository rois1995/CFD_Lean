# E1P Forward Euler propagation scope freeze

The independent reviewer examined PR #99 at `0692e5f4d5794b578289bf0e49ef1de5647d5000`
and approved the proposal for freeze once the broken inline code at the prefix bound was corrected.
The [frozen proposal](../../specifications/E1P-propagation-proposal.md) is pinned at
`11bffaf02132192c537312845ee18e22a4675c49` with SHA-256
`cee00db802b70c25b71e0ade7ed669f1af46f76166704c4a958dff22222f0aac`.
The corrected revision also clarifies the use of the E1T fixture and labels its out-of-CFL
numerical cross-check. The accepted E1 and frozen E1T scopes remain in force.

The rebased `b94e347` preserved the reviewed proposal byte-for-byte (SHA-256
`8e8ad1bda3125654bd7c5d53b6f369f97628cf2737f94fafcb081cec7158a270`).
The proposal and oracle diff at `11bffaf` contains only the three approved corrections above.

The [result map](../../specifications/E1P-results.json) tracks the four frozen obligations.
E1P-1 belongs in the reusable time layer, in `CFDLean/Time/L1Contraction.lean`.
The production claim is the weighted L¹ prefix enclosure under `4A·dt ≤ dx`. Its
per-cell corollary `N·Σ_{j<k} b_j` can be loose on large meshes. The trace checker uses
fixed represented parameters, checks every decoded state against the shared box, and reuses
the accepted one-step E1 checker. The claim concerns the exact-real discrete trajectory.

The original E1T fixture is a production CFL rejection control. The oracle's comparison
against the budget sum for that fixture is empirical and outside E1P-3. E1P-4's Lean
controls must separately exercise CFL, box, nonfinite words, incorrect state count, cell
size mismatch, successor word mismatch, and zero budget on a rounded step. They also
exercise zero budget on an exact update. The [proposal oracle](../../benchmarks/ReviewCases/e1p_propagation_oracle.py)
supplies independent numerical evidence for the proposed cases.

The independent decision freezes the scientific scope. Implementation proceeds under the
[standing authorization](../Standing_Authorization.md) and requires a separate implementation
review. Native interpretation assumes faithful compiled kernel and checker execution and
faithful recovery of binary64 words.

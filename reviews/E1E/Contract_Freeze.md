# Independent E1E contract freeze

The independent review of [PR #139](https://github.com/rois1995/CFD_Lean/pull/139) at
`2b00d34543ce34cebb0c075c8c16ad11a4af8b78` cleared the freeze after the interval instance plumbing
and corresponding pins were specified. The reviewed amendment is
`aff45e8749c0068c22e80e5b5c8e348fff3dad29`. The develop base, kernel and driver revision is
`1cc3a42f38a24d7f77d655106a185441ac805ace`. The pinned toolchain is Lean v4.36.0.
The draft result map records the exact SHA-256 pins of the kernel,
interval baseline, driver baseline, toolchain sources and oracle dependencies.

| Reviewed input | SHA-256 |
| --- | --- |
| `specifications/E1E-euler-proposal.md` | `4588a7c86090cefc2738c0f14431ae8a9022d2cb827a642da3da38d4668abe7f` |
| `specifications/E1E-results.json` before the status change | `4cd5a89db19c097a4338d65aab5d6ff3ed99723072fe8d7465bacaf1e4205de0` |
| `benchmarks/ReviewCases/e1e_euler_oracle.py` | `70cd8dff3d779780c837b8d6f1278139b0b57b3631d97f1cc58b8427094ede97` |

E1E-1 through E1E-4 cover a posteriori certification of the first-order uniform periodic
Euler scheme with Forward Euler and SSPRK3. Each accepted prefix bounds arithmetic
discrepancy relative to the exact-real discrete trajectory at decoded inputs.

## Implementation conditions

1. Place the Euler interval arithmetic and refinements in new modules. Preserve the
   pinned interval baseline byte for byte. Open the E1I-M scoped sign instance and use
   the local natural-literal instance specified in the contract. The first-order
   branches leave the sign and validity callbacks unused. Reuse the pinned Euler
   dispatch and real-side refinements.
2. Keep the driver baseline hashes tied to the Git blobs at `driver_revision`. Of
   those sources, only `FVMain.lean` and `RunOutput.lean` may change. Check the
   other pinned driver files against the working-tree bytes.
3. Run a compiled replay of every frozen case with the paired flags and verify status,
   reason and prefix. Include fixed zero steps, fixed final time, and adaptive final
   time. Bind each actual `dt_word` through the native and interval trajectories.
4. Record the empirical production-CFL control for the 16-cell density wave at
   CFL 0.5 and p = 80 for both methods. Include actual outcome, failing prefix
   when applicable, timing, executable digest, revision, toolchain and hosted run
   URL and job.

The fixed margin is part of the full-enclosure admissibility claim, and the contract
states its unit dependence and the pre-rounding quotient bound. Prefix zero
distinguishes setup failure from a positive-prefix stage-domain rejection. The reviewed
FE and SSPRK3 scope is retained. SSPRK2 requires a separate qualification.

Implementation starts after this freeze merges under the
[standing authorization](../Standing_Authorization.md). An independent implementation
verdict is required separately.

# U5 · Generic dyadic interval instance qualification

**Decision requested.** Freeze the remaining generic interval tranche of the
[U5 plan](KERNEL-UNIFY-U5-proposal.md#acceptance-checks) at baseline
`934f0720330b9ca39f9e71e661bc92388184c8c9`. The
[result map](KERNEL-UNIFY-U5-generic-interval-results.json) separates the
arithmetic and audited decisions from the generic layer and tableau instance.
Reuse the independent [E1I-B](../reviews/KERNEL-UNIFY/U5-E1I-B-Acceptance.md)
and [E1I-M](../reviews/KERNEL-UNIFY/U5-E1I-M-Acceptance.md) qualifications.
The uniform Burgers path uses the periodic gather and its arithmetic profile.
This tranche adds an interval instance of the ordered scatter, mass and
generic Forward Euler laws on the existing mesh and model views.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Relate each successful interval observation to the same exact-real
  operation, and connect success explicitly to containment.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse the relational FV and tableau laws with aligned indices, ordered
  faces, oriented areas, related traces and related positive cell measures.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Preserve the checked checker and shadow paths and their pins. Compare the
  new qualification fixture against independent rational arithmetic and
  preserve the native replays for the accepted Burgers bindings.

## Claims and hypotheses

| Result | Qualification |
| --- | --- |
| KU5-A | Bind the existing `Eval p` primitive witnesses for add, subtract, multiply, divide, negation, absolute value, maximum and the constants consumed by the FV and FE/SSPRK3 instance. Use the existing outward hulls and `collect_sound`. For division, require a successful denominator enclosure excluding zero. Audit the actual operand before a Boolean sign is consumed and reuse `auditSign_agrees` for positive, nonpositive and undecided cases. Reuse `sqrtInterval_encloses` for the separate checked square-root operation and exercise its domain rejection. Square root is outside the shared `Scalar` interface. |
| KU5-L | Instantiate `lift_related`, `transfers_related`, `scatterSlots_related`, `volume_related`, `advanceFE_related` and `evaluateTableau_except_related` over the existing generic views. Use corresponding cells, faces, incidences and exterior tags, related oriented areas and positive real measures in intervals whose lower endpoints are positive. Specify aligned component/stencil operations and related interior/exterior traces. Relate each successful FE or blend action, each successful labelled slot and the selected output. The scatter witness follows the shared owner-then-neighbor update, including coincident cell slots. Use `fvOperator.solveMass` and `advanceFE` in their existing operation order. |

Use the accepted uniform Burgers first-order FE and SSPRK3 relations for
the periodic instance and retain the accepted audited MUSCL witness. The new
instance qualifies scalar states with first-order reconstruction through
the generic FV kernels. A failed operation supplies no enclosure for its
result. An audited tableau action must validate its output before the next
action can consume it. A failure propagates through the evaluation with its
original reason. Neither an unqualified Euler checker change nor a new
production mesh or driver feature is in scope.

## Executable crosswalk and pins

| Existing layer | Reuse in this tranche |
| --- | --- |
| [Dyadic relation](../CFDLean/Exec/E1/DyadicRelation.lean), [interval kernel](../CFDLean/Exec/E1/IntervalKernel.lean), [limiter audit](../CFDLean/Exec/E1/IntervalLimiter.lean) and [checked square root](../CFDLean/Exec/E1/EulerInterval.lean) | Use their arithmetic, collection and sign witnesses. The square-root control reuses the primitive without selecting a new Euler checker. |
| [FV relation](../CFDLean/Exec/FV/KernelRelation.lean) and [tableau relation](../CFDLean/Exec/FV/TableauRelation.lean) | Apply the existing proofs to interval and exact-real views. Use the existing indexed lift, transfer, scatter, mass action and tableau evaluator. |
| [Burgers interval relation](../CFDLean/Exec/E1/BurgersIntervalRelation.lean), [direct Burgers adapter](../CFDLean/Exec/E1/SharedInterval.lean) and [direct MUSCL adapter](../CFDLean/Exec/E1/SharedIntervalLimiter.lean) | Bind the existing periodic instance and its successful checkers to their accepted result maps and replay pins. No change to dispatch, defaults, fixtures or trusted statements. |

Add `CFDLean/Exec/E1/IntervalQualification.lean` for the additive instance
proofs and `benchmarks/E1GenericIntervalQualification.lean` for the
executable controls. Append exactly
`import CFDLean.Exec.E1.IntervalQualification` with its newline to the
umbrella `CFDLean.lean`. Preserve the prior shadow umbrella as a pinned
historical blob. The verifier may accept only this exact successor at
that path after checking the historical bytes and the new full digest.
The other accepted Lean and build files remain byte-identical.
The new library module's import closure excludes driver entry points.

Add a rational oracle under
`benchmarks/ReviewCases/u5_generic_interval_oracle.py`, an orchestration
script `scripts/replay_u5_generic_interval.py` and a dedicated workflow
`.github/workflows/u5-generic-interval.yml`. Run the new Lean fixture with
`lake env lean --run` on the pinned toolchain and reuse the existing
compiled E1I-B and E1I-M controls via their registered targets. Keep
`lakefile.toml`, the Integration workflow and all production routes
unchanged. Bind the new files, the umbrella successor and the report in
`specifications/KERNEL-UNIFY-U5-generic-interval-bindings.json`, with the
report at `evidence/E1/u5-generic-interval-replay.json`. Catalog the new
checked statements and record their raw types alongside the inherited pins.

The direct dependency pins supplement the existing checker and shadow ledgers.

| Path | SHA-256 |
| --- | --- |
| `CFDLean.lean` | `c37740ac8dc63b8ee28ec7d3140918d0bfa825c58bb3eb915dd3c77b81709e6a` |
| `CFDLean/Exec/Kernel.lean` | `5a01cf45d28ff448ef4a9e823d5c9c6ebb23819ebea49045139b953b90b692ac` |
| `CFDLean/Exec/LimiterKernel.lean` | `ca3223409971be33a593ed31d8e28f64a55e74a083711393ed96db7c9bf32e50` |
| `CFDLean/Exec/FV/Mesh.lean` | `5fe4f1150bc59ec3fd3b39dc32022905d225b307a3d4106412c4a9b3ce8f2609` |
| `CFDLean/Exec/FV/Kernel.lean` | `43e3677fb6272479c97b49b65ccf7420d2cb03a6517cfa33736257fee0c414e1` |
| `CFDLean/Exec/FV/KernelRelation.lean` | `06860f1c50c7ca6eb9f7a1ec0965ba58e678e6a5a935e2efc9c743ff559f0857` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `CFDLean/Exec/FV/TableauRelation.lean` | `5ff4d91756eb8c2affe181ce0dd8ca668dbe6a7cb72af9ad87a600445dd150bb` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/E1/DyadicInterval.lean` | `17741b8c3fb0e8b3f94f5ed80cedee383cfdd806a84ad1d910b2a9f668f9d4b7` |
| `CFDLean/Exec/E1/DyadicRelation.lean` | `46c591dfcfa6ba482e0292d7cf6f28641c28956cfbb13ccfeed309b82f594ae3` |
| `CFDLean/Exec/E1/IntervalKernel.lean` | `42df3e3eba72b7ffd8aa3d9fa5936dec70fae3e987c2d01bfb321770f9944dc7` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `CFDLean/Exec/E1/IntervalLimiter.lean` | `a589a07121644c3c2e5e8bc6d19f5dfaf0324fb3fcef1eda629d3df93775c794` |
| `CFDLean/Exec/E1/EulerInterval.lean` | `e37781e39f5beeb8c47af7f8418f7c6a9bb4da899863c880adfa8490cbd8f3e3` |
| `CFDLean/Exec/E1/BurgersIntervalRelation.lean` | `ac92a91cecb7a030508b5dd3555ab43cafd25242cee42a781384608622e97719` |
| `CFDLean/Exec/E1/SharedInterval.lean` | `8e0cf24338bb74b5e23858c93c23584386daf4640ec08a16bcfaccb88faffb1c` |
| `CFDLean/Exec/E1/SharedIntervalLimiter.lean` | `efc28349db7168410d1d407f601e17e567b8773dacc7c3f978088434104ede7c` |
| `benchmarks/E1DirectIntervalReplay.lean` | `96cd5c8765e19c0b532d07086279df856d3eaf83812d4702f979c9202a2fc0b6` |
| `benchmarks/E1DirectIntervalLimiterReplay.lean` | `e9dd2ec6deea6f974860cfd588b8e2144aeff0c31903cce4ef9ff85a1b95d5cc` |
| `scripts/replay_u5_e1ib.py` | `0c1592189bbb15cc9d0aa0b0f72d3b1502399ed356068516b83defdf6b1e53fa` |
| `scripts/replay_u5_e1im.py` | `e9b55cece82cbfd017edae8550352191bcc0ebbc470989da14cf2cd7432eca90` |
| `.github/workflows/lean-verification.yml` | `cdecf9a2162e88751839e414a48760e9dcfa35f0cc86198a8857ef34d31d87f2` |
| `lakefile.toml` | `2a8bb8b775be53547bde39ccbdc6958d546bc9739fa495da7966418c1e39e209` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

## Frozen qualification fixture

Use three ordered cells with measures `[1, 3, 4]`, initial scalar values
`[1, -1, 2]`, timestep `1/8`, precision 32 and five ordered faces:

| Face | Owner | Neighbor or exterior tag | Oriented area |
| --- | --- | --- | --- |
| Left | 0 | Exterior with value 3 | −1 |
| Self | 1 | Cell 1 through a distinct incidence | 1 |
| First interior | 0 | Cell 1 | 1 |
| Second interior | 1 | Cell 2 | 1 |
| Right | 2 | Exterior with value −2 | 1 |

Use the owner cell value at each incidence and the centered scalar transfer
`area * ((left + right) * 1/2)` with that operation order. The exact initial
face transfers in face order are `[-2, -1, 0, 1/2, 0]`, and the scattered
residual is `[-2, 1/2, -1/2]`. The first exact FE output is
`[5/4, -49/48, 129/64]`. Check FE and the five labelled SSPRK3 stages
with their existing rational coefficients. Run each schedule from the
listed initial values. Compare rounded dyadic endpoints and the exact
reference for traces, transfers, scatter, mass and FE at the initial FE
action and for every stage output. The independent Python oracle forms
the face updates in listed order, uses rational arithmetic and reproduces
outward rounding at each primitive, including the reciprocal of 3.
The fixture is a layer qualification and supplies no stability assertion.

## Acceptance checks

- Verify the KU5-A and KU5-L proofs and match every successful fixture
  interval to the exact reference, including both interior and tagged
  exterior transfers, the self-face update, nonidentical measures and
  all FE/SSPRK3 slots. Check both endpoints with the independent oracle.
- Exercise signed and zero constants, positive sign and nonpositive
  sign decisions, `[0,1]` and `[-1,1]` as undecided and `[-1,0]`
  as nonpositive. Check division by an enclosure containing zero,
  rejection of a square-root interval crossing below zero, and valid
  checked square-root endpoints for `[2,2]`. Check an invalid input
  array length before indexing and a zero-containing measure before its
  mass action. Force a mass-action error at the second FE action of
  SSPRK3 after the first succeeds. Check the original error and label
  and that subsequent actions do not run.
- Run the accepted E1I-B and E1I-M compiled direct controls and their
  existing oracle comparisons. Preserve the accepted observations,
  including rejection order. The new fixture has no performance gate.
- Archive the bound source and tree, toolchain, fixture and oracle
  digests, the compiled replay executable digests and runner context.
  Verify the exact edit scope, all inherited type and source pins, and
  the new raw types. Require Integration, Documentation, the dedicated
  qualification workflow and independent implementation review on the
  exact candidate.

This tranche leaves the accepted E1E checker, its
[separate cost item](../reviews/KERNEL-UNIFY/U4-Acceptance.md#open-e1e-ssprk3-cost-item),
E1T and E1W-E under their existing dispositions. U5 acceptance follows
independent qualification of this tranche.

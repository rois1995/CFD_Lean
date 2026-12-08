# U5 · Burgers fixed-grid shadow qualification proposal

**Decision requested.** Freeze the first shadow qualification under the
[U5 plan](KERNEL-UNIFY-U5-proposal.md#executable-crosswalk-and-pins).
This additive tranche covers the shadow portion of KU5-A and the KU5-S
certificate for uniform periodic first-order Burgers with Forward Euler
and SSPRK3. Qualify a small fixed-mesh trace, with supplied shadow points
and an in-repository producer that uses the shared FV step and tableau.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof).
  Bind accepted prefixes to the recorded native words, exact decoded
  shadow points and the assembled exact discrete trajectory.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse the dyadic interval operations, shared FV and tableau evaluation,
  model contraction witness and restart recurrence.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added).
  Check externally supplied centers by exact decoding and the same
  certificate path. Record compiled observations and arithmetic failures
  with their source and runner provenance.

## Baseline and edit scope

The proposal base is `31ef80bdf583388bc9c2a4ea49b1c72aed7b949a`. Reuse the
[E1I-B direct interval binding](../reviews/KERNEL-UNIFY/U5-E1I-B-Acceptance.md)
and [E1W-B restart binding](../reviews/KERNEL-UNIFY/U5-E1W-B-Acceptance.md).
The direct dependency pins supplement the existing checker ledgers.

| Path | SHA-256 |
| --- | --- |
| `CFDLean.lean` | `11ae65f8a42d63e0c8457f5212dffcfdd2591eba5617cdd3bd2ab99babf3e61f` |
| `CFDLean/Exec/Kernel.lean` | `5a01cf45d28ff448ef4a9e823d5c9c6ebb23819ebea49045139b953b90b692ac` |
| `CFDLean/Exec/LimiterKernel.lean` | `ca3223409971be33a593ed31d8e28f64a55e74a083711393ed96db7c9bf32e50` |
| `CFDLean/Exec/RestartRadius.lean` | `9bd7af5585c98ab4610bd59e70cfaf2b91706549b86437b4a27645eff6243b21` |
| `CFDLean/Exec/E1/Binary64.lean` | `5741ec6216b01a748df80820180e7e2b058bba02666457a0d8dba84f294d5cbf` |
| `CFDLean/Exec/E1/DyadicInterval.lean` | `17741b8c3fb0e8b3f94f5ed80cedee383cfdd806a84ad1d910b2a9f668f9d4b7` |
| `CFDLean/Exec/E1/IntervalKernel.lean` | `42df3e3eba72b7ffd8aa3d9fa5936dec70fae3e987c2d01bfb321770f9944dc7` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `CFDLean/Exec/E1/SharedInterval.lean` | `8e0cf24338bb74b5e23858c93c23584386daf4640ec08a16bcfaccb88faffb1c` |
| `CFDLean/Exec/E1/RestartArithmetic.lean` | `2a5d6cea74a7b519071fc9402a2eb6f1870c1a7c3e513bc5d60978ef28a6b01d` |
| `CFDLean/Exec/E1/RestartChecker.lean` | `c08be2b81fc2e53cf1ce8d06377b20dac794a032419fcd6c0ce70539bdc2dd75` |
| `CFDLean/Exec/E1/RestartSoundness.lean` | `25963fa768ed7917cf975f703692d331dc3134836cc20bcc4c6795caf95c5c82` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `CFDLean/Exec/FV/TimeCompatibility.lean` | `8f63e66b35e18841a5038a9d66ad967e53ff6e3e85365a0ddde92d8ae576407a` |
| `lakefile.toml` | `549383b82edb2a54c3e1e2bc4d32107f62cd1ede96a223ba151cecbb73f7023d` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |
| `CFDLean/Exec/E1/IntervalLimiter.lean` | `a589a07121644c3c2e5e8bc6d19f5dfaf0324fb3fcef1eda629d3df93775c794` |
| `CFDLean/Exec/E1/RestartGuard.lean` | `562e17ce965c465b939fd9441f8fb2d56f3a51796c51ddbcce12377b260d0596` |
| `CFDLean/Exec/E1/RestartTrajectory.lean` | `f196a3163fb795f08eb7200a314d46acb6563d5308e2bc9aefc6aec20b760a89` |
| `CFDLean/Exec/FV/SSPRK3Slots.lean` | `9ac8753efc172ed2f8f7b594c555018d7d68b9f58aabf81c3c19301ef877898f` |
| `CFDLean/Schemes/Burgers/RestartContraction.lean` | `9b20db2dd168b142a54cae9ea75ca05a80a1fdfef3592ccef159ade00833d682` |
| `CFDLean/Time/L1Contraction.lean` | `ca1579da5c9ea7e2552f660996e0d843ce0b106d2209fb43f8931b0e9c8fb9ab` |
| `benchmarks/ReviewCases/e1w_b_burgers_oracle.py` | `a3e5640fbba90417cae6f6c8f84d70d172f17bc8d3297b740734349ec0b156e2` |

Add `CFDLean/Exec/E1/ShadowScalar.lean` for the fixed-grid scalar,
rounding and sign audit, and `CFDLean/Exec/E1/ShadowBurgers.lean` for the
producer, checker and proofs. Add `benchmarks/E1ShadowBurgersReplay.lean`
and register it as `e1ShadowBurgersReplay` in `lakefile.toml`. Bind the
compiled workflow `.github/workflows/u5-shadow-replay.yml`, replay
orchestrator `scripts/replay_u5_shadow.py` and independent rational oracle
and external producer `benchmarks/ReviewCases/u5_shadow_burgers_oracle.py`
in the ledger's `active_sha256` scope, together with the new Lean sources
and the umbrella and build successors. Permit one exact appended umbrella
import in `CFDLean.lean` and one exact appended executable registration in
`lakefile.toml`, preserving all previous registrations and imports.
The Lean edit scope consists of the three named new Lean files and the
appended umbrella import. All other pinned Lean files remain byte-identical.
The new library modules use the scalar, interval, FV and restart libraries
and their existing dependencies. Their import closure excludes driver entry
points, including `FVMain`.
Validate both prefixes against the preceding source pins and bind their
full successors. Record the new results in
`KERNEL-UNIFY-U5-shadow-results.json` and the pin ledger in
`KERNEL-UNIFY-U5-shadow-bindings.json`. This qualification adds no
`fv1d` route and leaves the accepted checker implementations and
historical replays intact. The [E1W-E study](../references/E1W-E-study.md)
provides the precedent for an external producer.

## Fixed-grid producer

1. A successful operand at precision `p` contains a signed integer
   `k` denoting exactly `k / 2^p`, and an outward checked dyadic enclosure
   that contains the point. Keep the existing dyadic endpoint limit and
   check `16 ≤ p ≤ 256` for this certificate. The checked carrier must
   preserve arithmetic errors through consumed operations. For every
   implemented primitive and constant, compute the point result using exact
   rational arithmetic followed by floor toward negative infinity, and
   verify that it lies in the enclosure returned by the existing outward
   operation. In particular `-2^-(p+1)` rounds to `-2^-p`.
2. Provide `Scalar` and `ScalarSign` for the carrier. Check the enclosure
   of the actual sign operand before its Boolean value is consumed.
   The strictly positive decision needs a positive lower endpoint. The
   nonpositive decision needs an upper endpoint at most zero. Prove
   agreement for every enclosed operand, and reject uncertainty or an
   unsupported operation at the stage that needs it. Division requires an
   enclosure excluding zero. Square root is outside this scalar profile.
   Use the outward maximum hull for Rusanov speeds. The first-order
   producer uses no sign-guarded limiter, so exercise the checked sign
   interface with dedicated operands.
3. Produce the candidate centers with the shared indexed uniform periodic
   Burgers FV step and the shared FE/SSPRK3 labelled tableau, using the
   accepted arithmetic order. Bind a successful producer step to those
   definitions. Preserve stage-local arithmetic failures and require a
   complete accepted output before a produced point can be used as a center.

## Shadow certificate

Use fixed positive decoded width `dx`, a nonempty fixed mesh and the
E1W-B resource and endpoint controls. Start from exactly decoded native
initial words and compute the initial shadow radius from the exact
native-to-center distance. For this first qualification, choose the
uniform half-CFL contraction branch `4*A*dt ≤ dx` for each step, with
`A` from the exact initial state. Check that the supplied center and the
stage states required by that witness stay in the shared product domain.
Use the retained exact-real domain-invariance proof to propagate
membership. Reject a supplied center or witness stage outside `[-A,A]`
at the domain check, including a negative extremum rounded below `-A`.
Keep the first failing prefix. This bounded qualification does not activate the broader
radius-sensitive fallback in the separate E1W-B checker.

For each step, decode the proposed successor exactly and evaluate the
shared interval step from the current center. Use successful collection
and the E1I-B adapter soundness witness to bound the defect by the sum of
the largest endpoint distances to the proposed successor, weighted by
`dx`. Apply `RestartRadius.advance_sound` with `B = L = 1` in the
fixed dx-weighted L¹ norm. At every delivered prefix, including the
initial one, add the exact distance from the decoded observed native
state to the shadow center and check the claimed weighted budget.
Validate all recorded native stage words against the accepted shared
Float evaluation. Check shape, stage and coefficient words, finite
decoding, precision, bounds and norm before using them. The supported
norm is fixed dx-weighted L¹ with identity conversion.

The producer and an independent external source both submit centers
through the same certificate entry point. The certificate checks the
supplied centers against the interval defect and domain witnesses.
A different valid external center may be accepted within the same
budget.

## Qualification fixture and replay

Use the following fixed trace on four equal cells, in the listed periodic
order, for both producers. All initial values, the width and the timestep
are exact binary64 words for the displayed dyadics.

| Parameter | Forward Euler | SSPRK3 |
| --- | --- | --- |
| Initial native and shadow values | `[-1, 0, 1, 1/2]` | `[-1, 0, 1, 1/2]` |
| Step count | 4 | 4 |
| Cell width and each timestep | `dx = 1/4`, `dt = 1/32` | `dx = 1/4`, `dt = 1/32` |
| Planning CFL `A * dt / dx`, with `A = 1` | `1/8` | `1/8` |
| Point and interval-defect precision | 32 bits for both | 32 bits for both |
| dx-weighted prefix budget | `2^-18` | `2^-18` |

The new Python oracle reuses the pinned `e1w_b_burgers_oracle.py`
reference for native stage words and the exact rational step. It
independently reproduces the outward dyadic primitive results and
normalized defect, radius, native-to-center distance and total bound
using exact rational arithmetic. The same Python program supplies the
external centers by applying the exact rational full step at its
previous center and rounding each successor coordinate once to the
nearest grid point, with ties to even. The in-repository producer rounds
each scalar primitive down. The replay script sends both center sequences
through the compiled checker and compares each sequence against its own
oracle observations.

## Acceptance checks

- Prove fixed-grid rounding and exact decode, point containment after
  primitives and constants, checked sign agreement, successful producer
  composition and the exact-real prefix bound. Exercise exact grid
  values, both half-grid signs, zero, signed operands, intervals touching
  and crossing zero, unsupported division, precision and endpoint caps
  and a failed later stage.
- Run the frozen compiled fixture under each accepted schedule. Compare all
  native stage words and the exact rational bound components against an
  independent rational oracle. Replay both the internally produced and
  separately supplied centers. Include missing centers, an altered
  center outside the defect budget, wrong native words, invalid layouts,
  budget overflow, unsupported norm claims and an out-of-box center rejected by the domain
  check.
- Archive source, toolchain, fixture and executable digests and runner
  context. Bind the new raw types and preserve every inherited type and
  replay pin. Require Integration, Documentation, compiled shadow
  qualification and independent review on the exact candidate revision.
  Report shadow checker wall time and runner context as observations under
  this qualification. Timing has no acceptance threshold.

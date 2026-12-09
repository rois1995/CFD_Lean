# U5 Burgers fixed-grid shadow implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/210#issuecomment-7530191888)
approved the [shadow amendment](../../specifications/KERNEL-UNIFY-U5-shadow-amendment.md)
at `28b2d0733a0d62c498ac37745bd0507586ce27a8`. The
[independent implementation review](https://github.com/rois1995/CFD_Lean/pull/211#issuecomment-7533289118)
approved `662743581f04ae697b8bc3681b722028b710ddaf` with no blocking items.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48169787383),
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/48169787241)
and [compiled shadow qualification](https://github.com/rois1995/CFD_Lean/actions/runs/48169787426)
passed on that head. GitHub merged [PR #211](https://github.com/rois1995/CFD_Lean/pull/211)
into `develop` at `76558a811869dd3ec2a37a1e121c47939447dbc0`.

## Amendment acceptance checks

| Frozen check | Evidence at the approved head |
| --- | --- |
| Fixed-grid arithmetic and shared producer | The [result map](../../specifications/KERNEL-UNIFY-U5-shadow-results.json) binds the floor bound, exact decode, audited sign agreement and shared tableau composition. The compiled controls cover exact grid points, both half-grid signs and zero, touching and crossing zero, undefined division, precision and endpoint caps, and an endpoint failure after two successful FE stages. |
| Independent fixture and prefix certificate | The compiled checker accepts four FE and SSPRK3 steps on four cells for each of the internal and external producers. The oracle compares every native stage word and the exact defect, radius, native distance and total at each prefix, including prefix zero. The checker rejects missing centers, malformed stage layouts, altered native words, unsupported norms, centers outside the contraction domain, a shifted center over budget and a budget just below the observed final bound. |
| Provenance and inherited pins | The [ledger](KERNEL-UNIFY-U5-shadow-bindings.json) binds the approved source scope, replay and digests. The approved head preserves all 946 inherited raw and pretty types and adds five checked types under KU5-A and KU5-S. The two permitted umbrella and executable additions are exact appends. |

The compiled checker determines whether to accept the centers supplied by the
Python producer. The Python oracle independently re-derives the observations
for comparison. In the bound run, the final weighted bounds were
`7.57e-10` and `5.35e-10` for internal and external FE, and
`5.76e-9` and `2.99e-9` for internal and external SSPRK3. All were below
the frozen budget of `2^-18`. Checker times were approximately 2.2 ms
for FE and 7.7 ms for SSPRK3 on GitHub runner image `20261129.15.1`.

The [bound run](https://github.com/rois1995/CFD_Lean/actions/runs/48155723333)
compiled `c85e81360c2ae1bb903c2260dc08fbc564e0657d`
(tree `1e94b186752e07f2e8c35a7299bce25c66641795`). The
[committed replay](../../evidence/E1/u5-shadow-replay.json) records the
fixture, toolchain and executable digests and has SHA-256
`d7d1a1a249292b6d39b224caf7af363f72c2537aac076db0ee639714556eef15`.
The reused oracle modules at the approved head have the following SHA-256
digests.

| Module | SHA-256 |
| --- | --- |
| `e1i_burgers_oracle.py` | `e64a9f9778a00c2ffae51551db9cd84b0f28509075166d1e3b360ecfb5756843` |
| `e1s_ssprk3_oracle.py` | `876ebcb5e342180ebb34bdd2b9977e31352c2d653d0a12a4943177bd0b750b3b` |
| `e1w_b_burgers_oracle.py` | `a3e5640fbba90417cae6f6c8f84d70d172f17bc8d3297b740734349ec0b156e2` |

This acceptance qualifies the Burgers shadow tranche. Generic interval
qualification remains open before [U5 acceptance](../../specifications/KERNEL-UNIFY-U5-proposal.md#acceptance-checks).

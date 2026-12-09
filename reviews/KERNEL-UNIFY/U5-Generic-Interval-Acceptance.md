# U5 generic dyadic interval implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/213#issuecomment-7535862317)
approved the [qualification proposal](../../specifications/KERNEL-UNIFY-U5-generic-interval-proposal.md)
at `13e3d8dcb78e32a9d469ebc9b9ec88a7da7833b4`. The
[independent implementation review](https://github.com/rois1995/CFD_Lean/pull/214#issuecomment-7538189188)
approved `99e7e33f56f5eb3249d02d0b05db3409824f857e` with no blocking items.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48205611958),
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/48205611859)
and [generic interval qualification](https://github.com/rois1995/CFD_Lean/actions/runs/48205611915)
passed on that head. GitHub merged [PR #214](https://github.com/rois1995/CFD_Lean/pull/214)
into `develop` at `c9cdcb4c001d5384fd67548234c12dbd325fe059`.

## Frozen checks and evidence

| Check | Evidence at the approved head |
| --- | --- |
| KU5-A scalar arithmetic and collection | The accepted [E1I-B witnesses](../../specifications/KERNEL-UNIFY-U5-E1I-B-results.json) supply `Eval.fitsAdd`, `fitsSub`, `fitsMul`, `fitsDiv`, `fitsNeg`, `fitsAbs`, `fitsMax` and `fitsConstant`. Successful division requires a denominator enclosure excluding zero. `scalarCoefficients_fit` binds the shared coefficients, and `checkedField_encloses` uses successful collection to give a containing interval at each indexed cell. |
| KU5-A audited decisions | The accepted [E1I-M sign witness](../../specifications/E1I-M-results.json) is `auditSign_agrees`, and the accepted [E1E square-root witness](../../specifications/E1E-results.json) is `sqrtInterval_encloses`. The generic centered transfer has no Boolean branch and uses addition, subtraction, multiplication and division. The arithmetic controls and accepted Burgers regressions cover the retained signed, absolute-value and maximum behavior. Dedicated controls exercise the audited sign and square-root paths. |
| KU5-L shared layers and tableau | The [result map](../../specifications/KERNEL-UNIFY-U5-generic-interval-results.json) binds the trace, transfer, scatter, mass, FE, checked FE and labelled-slot relations. The oracle matches both endpoints and the exact values for the five initial layer observations, both FE slots and all six SSPRK3 slots, including the initial states. The fixture exercises the two tagged exterior values, an interior self-face and unequal positive measures. The rational FE output is `[5/4, -49/48, 129/64]`. |
| Ordered failures | The sign audit checks positive and nonpositive values and rejects `[0,1]` and `[-1,1]` as undecided. Division rejects a zero-containing denominator. Square root rejects `[-1,1]` and encloses the root of `[2,2]`. The loader rejects the wrong state length. A test-only action switches to a measure enclosure `[0,1]` at label 1. The pre-mass `ensurePositive` check returns `undefinedDivision`, and the action log is exactly `[0,1]`. |
| Retained native controls | The compiled E1I-B run matches five prefixes, endpoint and plateau controls, and all 13 ordered rejections. E1I-M matches all 18 traces and seven ordered rejections, including the separate late-stage plateau control. The generic fixture has no timing gate. |
| Scope, types and provenance | The [ledger](../../specifications/KERNEL-UNIFY-U5-generic-interval-bindings.json) binds six source digests and the replay digest. Of the 26 baseline pins, 25 match live bytes and the umbrella has precisely the frozen append. All 951 inherited pretty and raw types match, and nine new types are pinned. |

The [bound source run](https://github.com/rois1995/CFD_Lean/actions/runs/48197208668)
used `886633658c63eb2911a8235bc70ade328c73a56e`
(tree `151bec24adfb477527ca5e9aa1461e5e2bafde0e`). The
[replay report](../../evidence/E1/u5-generic-interval-replay.json) has SHA-256
`e6b37fa89d89f2e8e59211a468d6c00e5fc3aae7b4b55449a423bc5be831d377`
and records the fixture, oracle, toolchain and four executable digests on
the x86-64 runner image `20261129.15.1`. GitHub recorded the successful
[evidence regeneration](https://github.com/rois1995/CFD_Lean/actions/runs/48202278323)
before the exact-head Integration run.

## Follow-up from review

The benchmark constructs the same shared evaluator call as `intervalSlots`.
A direct benchmark call would make that correspondence explicit.
`RelatedViews.positive` states the frozen real-measure domain, and the
executable checks interval positivity before mass evaluation. The result map
cites Principles §§4–6 for geometry, boundary tags and field alignment.
The proposal also invokes §12 for preserving the accepted reference paths
and their evidence.

The U5 acceptance record follows this tranche. The review carries the
retained-reference call-site fence, structural edit-scope checks and
roadmap updates as follow-ups. The proposed same-runner cost target is
tracked separately from this fixture's acceptance. The open E1E SSPRK3
cost item remains with the [existing U4 disposition](U4-Acceptance.md#open-e1e-ssprk3-cost-item).

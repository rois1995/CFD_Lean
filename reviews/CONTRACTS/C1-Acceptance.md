# C1 independent implementation acceptance

Claude Opus 5.5 at medium effort reviewed the implementation on the integrated `develop` revision `509e0da2516987ef08e9e04ce23118b4e3648512`. The [result map](../../specifications/CONTRACTS-C1-results.json) binds 19 declarations to the [frozen scope](../../specifications/CONTRACTS-C1-proposal.md). The reviewer inspected the supplied evidence. The kernel and CI results came from the recorded builds.

## Integrated pull requests

- [#228](https://github.com/rois1995/CFD_Lean/pull/228) merged as `8f32791c1011daa6370157d294a1f8f87197d04f`.

- [#229](https://github.com/rois1995/CFD_Lean/pull/229) merged as `9830e6b61b5e2a777ba9ce21d970b60724c8f304`. [CI run 48403670084](https://github.com/rois1995/CFD_Lean/actions/runs/48403670084) checked tree `9d3046ddcc42ab46b24e18780d14fc8535979924`.

- [#230](https://github.com/rois1995/CFD_Lean/pull/230) merged as `51323500177091fcd54b2f46f4b31e5352174a5d`. [CI run 48404473331](https://github.com/rois1995/CFD_Lean/actions/runs/48404473331) checked tree `bfa2d602122ca233e50f0ea0239207c5cd824e54`.

- [#232](https://github.com/rois1995/CFD_Lean/pull/232) merged as `509e0da2516987ef08e9e04ce23118b4e3648512`. [CI run 48404618965](https://github.com/rois1995/CFD_Lean/actions/runs/48404618965) checked tree `fb5efb3c8e8e8e98015d1aa83ecba4afafe9c0b1`.

## Resolution of the evidence requests

The first review verified the six mathematical claims and requested CI provenance and the source-pin inventory. The second review accepted both and requested the completed indexed replay. The successful checkout and the integrated revision have the same tree. [Indexed replay](https://github.com/rois1995/CFD_Lean/actions/runs/48483420458/job/148936346183)

- Earlier dossier `0ce73a49d584b823dc0870fd08444ad689bf1047a5dc066d6efca28b82733169`, verdict `INSUFFICIENT EVIDENCE`.

- Earlier dossier `85a9166938f3f07447a561639b789e1bd17d61ceca2de2a86c63982180db8bb4`, verdict `INSUFFICIENT EVIDENCE`.

## Final reviewer disposition

Final dossier SHA-256 `58c05babc210319f0cd0b9df315dc2a998b8902d5ad822a2ebf8558b188c2c94`.

> APPROVE — 509e0da2516987ef08e9e04ce23118b4e3648512
>
> **Short answer.** The one open item is now closed. `indexed-paired` passed on the final tree. C1 can go to approved.
>
> I did not run Lean, GitHub, git or the binary. I checked only the evidence you gave.
>
> ## The condition, and what I found
>
> The prior review set three conditions. All three are met.
>
> 1. **Same job.** Job `148936346183` is the job that was `in_progress` before. It is now `completed`, with conclusion `success`. It completed at 2026-12-10T06:07:12Z.
> 2. **Same tree.** The checkout log gives head `f734ddfa306b6b73170b69fbc12b873af36057a3`. That commit has tree `fb5efb3c8e8e8e98015d1aa83ecba4afafe9c0b1`. The merge `509e0da` has the same tree. So the job tested the final tree.
> 3. **All steps passed.** All seven steps show `success`. This includes the real work step, "Run compiled parity and paired cost checks". It also includes the Lean build step and the artifact upload.
>
> No CI job is now outstanding for tree `fb5efb3c`. The other jobs were already covered by older successes on this tree.
>
> ## The six claims
>
> | Claim | Result |
> |---|---|
> | C1-FACE | satisfied |
> | C1-FE | satisfied |
> | C1-B | satisfied |
> | C1-E | satisfied |
> | C1-BAL | satisfied |
> | C1-SSP | satisfied |
>
> These results carry over from the prior review. Nothing in the new evidence changes them.
>
> ## Blockers
>
> None.
>
> ## Limits (not blockers)
>
> - The implementer supplied the CI data. I did not check its authenticity myself.
> - The tree match comes from the GitHub commit lookup. The log does not show `git rev-parse HEAD^{tree}`. A commit SHA fixes its tree, so this is enough.
> - I saw step results only, not the step log text or the uploaded artifact.
> - The limits from the prior review still apply. For example, I did not see some definitions, and the centred control uses a `Rat` model.
>
> ## What you do now
>
> 1. Change C1 in the catalog from `pending` to approved.
> 2. Record job `148936346183` and tree `fb5efb3c8e8e8e98015d1aa83ecba4afafe9c0b1` as the closing evidence.

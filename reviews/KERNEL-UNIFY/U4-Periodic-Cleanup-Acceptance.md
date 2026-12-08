# U4 periodic Burgers SSP cleanup acceptance

The independent scope review approved
`3d5449f3ecf492f8a55bbb96ac44e7ffd0de5fde`. The independent implementation
review approved `9beac5e48793304ad327926af557d984f980b614` with green Integration
and Documentation checks. GitHub merged it into `develop` at
`c7fa04eab292d56b57080f9e1761c193a2754c38`.
[Scope review](https://github.com/rois1995/CFD_Lean/pull/194#issuecomment-7499819284) ·
[Implementation review](https://github.com/rois1995/CFD_Lean/pull/195#issuecomment-7501368798) ·
[Final Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47954361918)

The source commit `391842f4e1680e1593abfa510b1461c3dab28eb4` removed the two
local schedule bodies of `PeriodicBurgers.ssprk2With` and `ssprk3With`. Those
names now delegate to the pure shared tableau with the original FE and blend
callbacks. Only the two authorized Lean files changed. The accepted raw-type
file retained all 913 records byte for byte.

## Replay

The Integration run on the identical source tree
`803b331c8c29a950aaab781f557440ce30a82e56` ran on Linux x86_64.
The Float replay found 36 bitwise matches. All 19 complete U2 cases reproduced
the console and saved bytes. The later-stage Burgers CFL stop reproduced exit
code 2 and all three partial files. The baseline and candidate `fv2d` digests
were `40aba57345e2c637ed4371742c334860dae1bbc19219d053e7f33d667e483a8f`
and `fa222bcc87fbb16213c7cd3a68ecfb58dabec04c08c0a91b89be3d8feceab2de`.
The rational controls and independent periodic Burgers oracle also passed.
[Source Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47947600925) ·
[U2 replay report](https://github.com/rois1995/CFD_Lean/actions/runs/47947600925/artifacts/16118023411)

## Disposition

| Bodies | Disposition and evidence |
| --- | --- |
| `PeriodicBurgers.ssprk2With` and `ssprk3With` | Two bodies removed. Preserve the compatibility names in `PeriodicBurgers.sspWith_zero` and the U2 `burgersSSPRK2With_eqGeneric` and `burgersSSPRK3With_eqGeneric` statements. |
| Burgers FE and supplied-factor arithmetic | Keep as §12 spatial references for `PeriodicBurgers.residual_refine`, `forwardEulerWith_zero` and the accepted U2 transfer and advance equalities. |
| `PeriodicMUSCL.forwardEuler`, `ssprk2`, `ssprk3` and `blend` | Keep as the independent §12 advection reference for `PeriodicMUSCL.forwardEuler_refine`, its SSP refinements and the U2 advection equalities and replays. The MD-BURGERS-2D source check pins `PeriodicMUSCL.lean`. The legacy blend also serves as the tableau callback. |
| Burgers rate and speed references | Keep for `Periodic2D.burgersRadius_eq_legacy` and the U2 stage and speed-bit replay. |

The running KU4-C count is two bodies removed. The [fixed 2D proposal](../../specifications/KERNEL-UNIFY-U4-fixed-wave-speed-proposal.md)
accounts for the remaining starting inventory and identifies the next body
scheduled for removal.

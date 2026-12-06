# U2 indexed finite-volume implementation acceptance

The [U2 freeze](https://github.com/rois1995/CFD_Lean/pull/155#issuecomment-7450408415)
approved the periodic and fixed indexed 2D scope at `319a030f163cbc51c4377881148c8c39096b4cf4`.
The [native driver amendment freeze](https://github.com/rois1995/CFD_Lean/pull/163#issuecomment-7454804240)
approved the two driver replacements at `f87616576269ab3ef86f8cffcc026e724292eec2`.

The [independent implementation verdict](https://github.com/rois1995/CFD_Lean/pull/164#issuecomment-7455606325)
approved commit `5b11896d58ef9f3bc23ab1e5e91e5b77cb30c42d` with no blocking items.
Integration and documentation CI passed at that head. The accepted sources entered
`develop` at `88cc2a6ba17568c4573ba4677dc96eea93cb84b4`. The
[driver binding ledger](../../specifications/KERNEL-UNIFY-U2-driver-pin-bindings.json)
pins the active driver revisions and the historical source digests.

| Claim | Accepted evidence |
| --- | --- |
| KU2-L | The [component lift review](https://github.com/rois1995/CFD_Lean/pull/161#issuecomment-7453811432) approved the shared lift, scalar reconstruction and coupled rational snapshots. The [indexed step review](https://github.com/rois1995/CFD_Lean/pull/162#issuecomment-7454327213) approved the ordered scatter, cell-volume update, fixed transfers and shared tableau. |
| KU2-E | The periodic and fixed compatibility theorems identify the legacy arithmetic and FE/SSP readouts. The coupled evidence includes stored stage inputs. The native matrix compares speed bits, slots and error slots. The Burgers radius equality assumes valid traces, coefficients, volumes and rates. |
| KU2-R | The exact-real witnesses cover geometry, fixed scalar and Euler steps, boundary amount balance, periodic advection and Burgers FE and SSP readouts, and Burgers reduction for zero supplied factors. |
| KU2-D | The observing driver matrix checks 36 model, mesh, reconstruction and time selections. The fixed fixture replay covers all four patch and triangle cases. The coupled rational control exercises the production transfer and advance functions. The binary replay below covers the complete frozen native inventory. |

The [result map](../../specifications/KERNEL-UNIFY-U2-results.json) binds the accepted exported
theorems. KU2-D is backed by executable controls and the binary replay. Its driver-level FE
witnesses are compiled with the stage replay.

## Binary replay

[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47634856901) built the
baseline at `c376a0b3f3aefc415a21c23bd97d29cb7f965001` and the candidate on the same runner.
The tested merge revision was `9fd546a00b3bcc0e1a3c536acfe86718b2b1136d`. Its source tree
matches the merge into `develop`. The [archived report](U2-native-replay.jsonl) records the
runner, executable digests and exact invocations.

All 19 successful cases matched on exit status, console bytes and 862 saved files.
The later-stage Burgers CFL stop matched exit status 2 and three saved partial files,
with no completion manifest. The same Integration run passed the inherited U1 byte replay.

The [U2 scope](../../specifications/KERNEL-UNIFY-U2-proposal.md) leaves reconstructed
periodic 2D Euler and the SU2 mesh reader with physical boundary conditions for separate freezes.

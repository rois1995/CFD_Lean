# U4 fixed Euler wave speed acceptance

The independent scope review approved
`d10f18d043b310bb00593949fb6b0ad4842847c1`. The independent implementation
review approved `ea4e10001fe45a3bbd37bb687ec3d0696348f258` after both required
checks passed. GitHub merged it into `develop` at
`5340ad15fff35d94e37c23a40b3319e0590c653e`.
[Scope review](https://github.com/rois1995/CFD_Lean/pull/196#issuecomment-7502211888) ·
[Implementation review](https://github.com/rois1995/CFD_Lean/pull/197#issuecomment-7503895194) ·
[Final Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47969540093)

Source commit `47d7a1cd8d92bcc0b84b6747cdd91dac3a153d6b` removed the duplicate
`FV.Fixed2D.eulerModel.speed` body. The shared speed capability is also used
by the independent `Mesh2D.Euler.flux` reference. Existing flux bridge and
refinement statements were preserved, along with all 913 raw type records.

The source Integration run reproduced four indexed fixtures bit for bit
and all 149 U1 invocations. It matched the 19 complete U2 cases and the CFL
stop with exit code 2 and three byte-identical partial files. The hosted
candidate and frozen baseline `fv2d` digests were
`f1b7230f2a419c13f51aa0738f03604fc4994910b6e35f99ad958c4cb13a5527` and
`40aba57345e2c637ed4371742c334860dae1bbc19219d053e7f33d667e483a8f`.
[Source Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47964676466) ·
[U1 report](https://github.com/rois1995/CFD_Lean/actions/runs/47964676466/artifacts/16125981908) ·
[U2 report](https://github.com/rois1995/CFD_Lean/actions/runs/47964676466/artifacts/16126492235)

## KU4-C inventory outcome

Three bodies have been removed: `PeriodicBurgers.ssprk2With`,
`PeriodicBurgers.ssprk3With` and `FV.Fixed2D.eulerModel.speed`. The compatibility
names and statements remain in use. The periodic record accounts for the
retained advection, Burgers FE and rate references, and the fixed-wave-speed
proposal accounts for the retained 1D, Euler algebra, fixed transfer and E1
references. The accepted starting inventory has no remaining removal or
pin amendment. The paired E1E cost measurement remains the open U4 item.
[Periodic disposition](U4-Periodic-Cleanup-Acceptance.md#disposition) ·
[1D and fixed 2D audit](../../specifications/KERNEL-UNIFY-U4-fixed-wave-speed-proposal.md#1d-and-fixed-2d-inventory-audit) ·
[E1E measurement gate](../../specifications/KERNEL-UNIFY-U4-proposal.md#acceptance-checks)

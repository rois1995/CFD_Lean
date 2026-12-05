# Independent E1W-B implementation acceptance

The independent review of [PR #146](https://github.com/rois1995/CFD_Lean/pull/146)
accepted E1W-B-1 through E1W-B-4 at `8e6c8ffcdb3ee8190e0814a222bb443d1f0acd8c`
on develop `cb5541697f704d52139fe83e031552829be61b4c`.
The freeze record is `f542fc803daeb46267cdb95d71a7224053495608`.
The frozen inputs are pinned at `bf34b22a0908043f3ca8d9e0e60bab56626c49d7`.
[Contract freeze](Contract_Freeze.md) · [Proof and replay](../../references/E1W-B.md) ·
[Result map](../../specifications/E1W-B-results.json)

- **E1W-B-1** binds `guarded_euler_monotone`, `product_l1_contraction`, and
  `guard_contraction`.
- **E1W-B-2** binds `local_ssprk3_contraction` and `exact_local_defect`.
- **E1W-B-3** binds `check_sound` for the offline certificate. It establishes
  the dx-weighted L¹ discrepancy budget at each accepted prefix and the
  per-cell corollary for the exact-real trajectory at the decoded inputs.
- **E1W-B-4** binds the exact controls and compiled qualification replay.

The reviewer found no blocking issues. The inherited 843 theorem type
entries and frozen baselines were identical. The six new bound types use
public names. The reviewer checked the proof structure, proof and scope
pins, evidence checksums, and recorded replay results.

Acceptance was conditional on green Integration CI and compiled replay
on the reviewed head. Both passed. The compiled replay accepted 1,000
steps with FE and SSPRK3 on each 64-cell fixture at planning CFL 0.5.
Every exact accepted prefix and recorded native word matched the frozen
oracle. The rough and over-cap rows rejected at prefix 1 with
`contraction-guard` and `cfl-cap`, respectively.
[Reviewed Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/47546821817/job/145757257872) ·
[Reviewed compiled replay](https://github.com/rois1995/CFD_Lean/actions/runs/47546821790/job/145757192217)

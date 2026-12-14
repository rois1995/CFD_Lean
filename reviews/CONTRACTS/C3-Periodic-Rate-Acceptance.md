# C3 periodic CFL retirement acceptance

[PR #310](https://github.com/rois1995/CFD_Lean/pull/310) merged into
`develop` at `a20f06dc47d1d1bd0be7712f0c67102abd590864`. The reviewed head
`abe08cc18671654b12ad0db8e277eab8c722b14c` and tested merge
`e82697d05ece5990d81ad6324396ab639cfcd4bb` have tree
`07c293c96f2030319d5947e240716332fcd1bd55`. The actual merge
has that tree and the same ordered parents, the integration base
`cc83ce7610faa71b6eeff12a45f70483ccb0e747` followed by the reviewed head.

Claude Opus 5.5 at medium effort accepted the exact tree after checking
the compiled types, source pins, and native replay evidence. The verdict
SHA-256 is `1667aa6da9dc1d81da96814a14c441ff205c8da6610589d3211b94a1b3a0c87d`.
The [PR record](https://github.com/rois1995/CFD_Lean/pull/310)
records the verdict against the integration base and tested merge.

- The active environment excludes the three retired rate reductions and
  five retired comparison theorems, including generated descendants.
  The dedicated dependency walk checked 16,079 declarations. The active
  type registry has 994 entries, including the new Burgers result and
  993 retained entries with identical types.
  [Final integration](https://github.com/rois1995/CFD_Lean/actions/runs/48967971155/job/150612015725)
- The shared Burgers result has raw-type SHA-256
  `4135b96d17464504b099476ba9f1c283a21f8b11ba3c2a854fec7f5dbfff8a2b`.
  The compiled archive at `cd54b225c11cd9a422bdb587e847c76f85da99f0`
  verifies the original five types and the premise crosswalk. Both
  active advection statements retain their previous types.
  [Compiled rate archive](https://github.com/rois1995/CFD_Lean/actions/runs/48967971116/job/150612015315)
- The native controls match all 36 periodic stage and 19 U2 replay
  cases. The CFL refusal is at step 1, stage 2, cell 8, with the same
  console bytes and three partial saved files. The highest indexed
  timing ratio is 1.051 against the 1.5 gate.
  [Periodic stages](https://github.com/rois1995/CFD_Lean/actions/runs/48967971116/job/150612015399)
  · [U2 report](https://github.com/rois1995/CFD_Lean/actions/runs/48967971155/artifacts/16614442617)
  · [Indexed comparison](https://github.com/rois1995/CFD_Lean/actions/runs/48967971127/job/150612014940)
- The same-head retry of the generic interval qualification completed
  successfully. [Interval qualification](https://github.com/rois1995/CFD_Lean/actions/runs/48967971245/job/150690049001)

# U3 E1I-B Burgers interval binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/178#issuecomment-7464728313)
approved the interval amendment at `a9b0735f79c3e5db74b02d6ae23c210344c9c95a`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/179#issuecomment-7465647459)
approved `1e1bad71a020e355fe63e2f5541d77868104ce33` without blocking items.
Integration, documentation and FP build passed on that head, which entered
`develop` at `eba988b400dc341cc291a954c9216ea52d8dfdb8`.

## Bound theorem and native evidence

The [U3-E1I-B result map](../../specifications/KERNEL-UNIFY-U3-E1I-B-results.json)
binds `CFDLean.Exec.E1.Interval.checkSharedBurgers_sound`. The theorem transports
accepted native words, exact-real trajectory enclosures and per-cell bounds to
the shared first-order periodic Burgers FE and SSPRK3 steps. The supporting
declarations `Method.sharedStep_eq`, `sharedBurgersAdapter_eq`,
`sharedBurgersExact_eq` and `checkSharedBurgers_eq` identify the steps, adapters
and complete checker results. `@[csimp] Method.sharedStep_compiled` keeps the
same schedule and uses the equivalent indexed first-order assembly. The
original E1I-B sources and theorem types stay pinned. The
[active ledger](../../specifications/KERNEL-UNIFY-U3-E1I-B-bindings.json) fixes the
source revision, 61 dependency digests and replay provenance.

The [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47703957886)
on the approved head reproduced the [archived observation](../../evidence/E1/u3-shared-interval-burgers-native-replay.json),
including both executable digests, the five short prefixes, plateau widths and
the numerical results of all twelve cost configurations. The shared executable's
`compareCheckers` runs both checker implementations on the same short, plateau
and rejection inputs. It compares accepted summaries and the first rejection
reason and step. The archive stores the thirteen compared rejections in its
shared block. The legacy executable emits summaries and costs. The timings are
wall-time observations at the recorded precision for each executable.

## Remaining U3 sequence

Follow the [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) with
E1I-M, E1E and E1W-B. The E1T experiment keeps its separate checkpoint and controls.
The U0-A1 implemented-versus-paper record remains assigned to U4, along with
consideration of a common indexed compiler lemma.

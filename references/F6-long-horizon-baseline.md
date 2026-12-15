# F6A historical baseline and capture crosswalk

The frozen [F6 contract](../specifications/CONTRACTS-FV-LONG-HORIZON-proposal.md)
keeps the previous guarantees and their evidence formats. The
[historical runner](../benchmarks/ReviewCases/f6_historical_baselines.py)
consumes the historical rows of the [F6 matrix](../specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json).
The dedicated [workflow](../.github/workflows/f6-historical-baselines.yml)
builds one native set and records each command, wall time, peak RSS,
outcome and the source and artifact digests.

```sh
lake build --wfail fv1d fv2d e1SSPRK3Replay e1WBReplay \
  md64BurgersReplay md64EulerLineReplay md64EulerCartesianReplay
python3 benchmarks/ReviewCases/f6_historical_baselines.py \
  --toolchain "$(lean --print-prefix)" --output /tmp/f6-historical-baselines
```

Use a new output directory. HO64 uses the usual isolated test
authority and mount namespace from its existing native fixture.
Use `--row historical-e1w-e` to run a single matrix row.
For each replay the checked script also records whether the
executable came from the current checkout or an older declared
source revision. CI builds the same source revision it checks.

| Baseline | Accepted result | Observable inputs needed by F6 |
| --- | --- | --- |
| [E1S](E1S.md) | 30 native stage words, two weighted L1 prefix bounds and the frozen refusal fixtures | Starting binary words, each saved dt and the five FE and blend outputs. |
| [E1W-B](E1W-B.md) | 4,000 gate prefixes matched against the independent oracle | Starting center, cumulative radius and per-step guard, immutable dt and machine states. |
| [E1W-E](E1W-E-study.md) | 530 accepted prefixes on the N=64 FE shock tube at 192 bits and planning CFL 0.5. The next comparison exceeded the historic error budget. | Original decoded data, the timestep word, the shadow reference, transform and separate radius and native discrepancy. The decoded time of the 530th step is about 3.499466836. |
| [HO64](../reviews/CONTRACTS/HO-BINARY64-Acceptance.md) | Two methods, native and independent exact-arithmetic replay, and the original budget and qualification controls | Native initial and final words, five ordered slots, width, regularization word, audited selections and the traced dt. |
| [MD64](../docs/guides/md64.md) | Nine ordinary trajectories with 4 or 7 accepted steps per method and the established refusal controls | Six slots, the three FE visit rows, normal speed decisions and incidence/measure words. The existing native recorder recomputes the tableau from the saved input and compares its final slot with the observed successor. |

The historical controls establish the baseline for the segmented mode.
For the new capture, record the actual values emitted by both driver
paths, including both blends. Check that the successor and clock words
of a complete segment match the start of the next. The existing MD64
re-evaluation is an independent cross-check for the capture. Store the
new cursor, ordered segment identities and verifier enclosure in the
versioned checkpoint. F6B supplies the proof for this continuation.

Use per-command RSS and wall time, and the MD64 solver and checker
measurements in the receipt. Report queue delay separately from worker
time. The proposal's native arithmetic pilot ran 1,000 B1 MUSCL steps at
5120 bits in 499.28 seconds. That time excludes serialization, resume
and package replay. The existing Euler line stage checker ran the
100-step preflight at 320 bits in 84.68 seconds. These timings are one
host's sizing data. Recalibrate on hosted F6A and again after the F6B
resume paths are implemented, doubling step count and physical horizon
independently before using a cost model. Use actual measured stage counts,
spacing and precision for the estimate.

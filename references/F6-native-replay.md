# F6 native replay evidence

The [scope](../specifications/CONTRACTS-FV-LONG-HORIZON-proposal.md),
[bindings](../specifications/CONTRACTS-FV-LONG-HORIZON-bindings.json) and
[installed matrix](../specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json)
bind the arithmetic checks to the saved stage words.
The [shock amendment](../specifications/CONTRACTS-FV-LONG-HORIZON-euler-shock-proposal.md)
adds data for a later PDE comparison. Its physical validity remains
pending.

## Local calibration on installed copies

These measurements come from production builds at the F6 direct and
stability development stages. The verification column includes the
native attestation and interval replay in the driver. Capture and resume
also include executable digest computation. The results are development
pilots. The integrated candidate has its own exact-head acceptance run.

| Case | Verified steps | Exact unit time | Interval bits | Capture and continuation, seconds | Verification, seconds | Upper weighted L1 discrepancy |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 1D smooth Burgers, MUSCL | 1,000 | 125/32 | 5,120 | 11.79 | 834.30 | 3.085e-14 |
| 1D Euler contact, first order | 100 | 25/128 | 320 | 11.23 | 111.45 | 2.242e-14 |
| 2D Burgers sine, first order | 100 | 25/32 | 160 | 6.24 | 38.61 | 4.566e-15 |
| 2D Euler contact, first order | 100 | 25/32 | 160 | 6.53 | 219.30 | 1.036e-11 |
| 1D smooth Burgers, first order with checked shadow | 1,000 | 125/32 | 160 | 11.81 | 242.31 | 3.102e-14 |
| 1D Euler moving shock, first order | 8 | 1/128 | 320 |  | 13.36 | 5.906e-15 |

The 1,000-step direct MUSCL replay took about 71 times the combined
capture and continuation time and used 394,348 KiB peak resident memory.
The interval enclosure was widest near the final sampled prefix. The
verification cost includes the branch and CFL audits and exact rational
discrepancy sums. The earlier arithmetic-only pilot took 499.28 seconds,
so its duration underestimates the cost of the installed command.
The scalar shadow case exercises first order and a different precision,
so this comparison alone does not isolate a speedup at fixed method.
That development result used the pre-review radius transfer. The current candidate
implementation encloses the inherited radius at entry and uses the direct
interval audit at all six stages. Its own timings and bounds are in the
candidate's installed receipts.
At 5,120 bits, repeating the observed direct cost per step would put
10,000 steps outside the fixed 1,800-second cap. Cost and coverage beyond
1,000 steps are measured by the campaign with independently recorded
precision and first refusal.

On the characteristic-coordinate contact experiment, conservative replay
at 160 bits verified 90 steps. Promoting the last complete enclosure at
step 64 to 320 bits left the same first uncertain step. Recomputing from
genesis at 320 bits verified all 100 steps. With the E1W-E coordinates,
the 160-bit round-trip comparison verified 42 steps and became
inconclusive at slot 1 of step 43. This measurement compares interval
transport through the basis, with the same conservative Euler stage
operator and without the separate E1W-E derivative/Lipschitz bound.

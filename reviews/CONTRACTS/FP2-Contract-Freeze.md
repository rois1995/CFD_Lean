# FP2 scientific scope freeze

Claude Opus 5.5 at medium effort approved FP2-LOCAL and FP2-TRAJ at `7fd8da4072de6d2662acc170595078ade8a45557`. The targeted recheck compared all eleven arguments of the public indexed call with the private FE implementation. The Forward Euler tableau reduces to one FE step by `runAutonomous_fe`. The remaining production claim, FP2-RUN, requires a separately reviewed amendment tied to the accepted C2m commit. This verdict covers specifications. Implementation acceptance requires the kernel audit, comparator runs, numerical controls and integrated review.

| Input at the reviewed revision | SHA-256 |
| --- | --- |
| [Scope](../../specifications/CONTRACTS-FP2-proposal.md) | `5fc1bc078ec78edcc63db85c1a3f652b1c341e310a5dbfbe5463d2fa8f5e9e91` |
| [Promised results](../../specifications/CONTRACTS-FP2-results.json) | `98e482db1df38dc90634d05d835a7988d32510423edbbac77a8b21f24e5f273c` |
| Targeted review packet | `e5a4271624899e917bcca2e5a6c248aaaa96faca8a69e950598d42d5455dcbc8` |
| [Shared U5 replay](../../evidence/E1/u5-shadow-replay.json) | `d7d1a1a249292b6d39b224caf7af363f72c2537aac076db0ee639714556eef15` |

The accepted FP-1 arithmetic, the two public FE kernels and the common weighted L1 reference supply the proof inputs. The integrated review must include the archived U5 words, the [exact fraction oracle](../../benchmarks/ReviewCases/e1p_propagation_oracle.py) and the [time integrator dispatch](../../benchmarks/ReviewCases/e1w_b_burgers_oracle.py). Include the exact evaluated guards, theorem statements, staged source hashes, toolchain pins and measured runtime provenance prescribed in the scope.

Earlier reviews of `50a98af`, `81d4180` and `d99f003` requested the word-level arithmetic assumptions, conditional production binding, explicit resource and soundness tests, the operand-level finiteness proof for both kernels, the precise weighted norm and the full indexed call. The reviewed revision incorporates these changes.

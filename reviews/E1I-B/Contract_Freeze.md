# Independent E1I-B contract freeze

The independent reviewer accepted E1I-B-1 through E1I-B-4 as written in
[PR #131](https://github.com/rois1995/CFD_Lean/pull/131) at
`6a624a64c19bc6834c6426ead27ae59a2c4d20b0`. The develop base for the freeze record is
`3b64fb1cf7b92553280da857c14c4f267b150383`. All 14 source pins were rechecked on that base.

| Reviewed input | SHA-256 |
| --- | --- |
| [`specifications/E1I-B-interval-proposal.md`](../../specifications/E1I-B-interval-proposal.md) | `15c70ad16d374d540610cf3c2c8ab17052fb6e6ef60aa874e6605204cd391040` |
| [`specifications/E1I-B-results.json`](../../specifications/E1I-B-results.json) | `58773c9604b3ad2a38162bfff566a00548e269979c59907a03242be754f3f9c3` |
| [`benchmarks/ReviewCases/e1i_burgers_oracle.py`](../../benchmarks/ReviewCases/e1i_burgers_oracle.py) | `e64a9f9778a00c2ffae51551db9cd84b0f28509075166d1e3b360ecfb5756843` |

The result-map hash identifies the reviewed bytes before recording the freeze status and link.
The scope covers the dyadic backend, including the total maximum hull and tri-state comparisons,
and trajectory certification for uniform periodic first-order Burgers Forward Euler and SSPRK3.
The kernel snapshot is
`e15de8b9f8281032fd24206ff04305270f847b8e` with Lean v4.36.0.
The guarantee concerns arithmetic discrepancy against the exact-real discrete trajectory
at decoded inputs.

| Pinned source | SHA-256 |
| --- | --- |
| `CFDLean/Exec/Kernel.lean` | `5a01cf45d28ff448ef4a9e823d5c9c6ebb23819ebea49045139b953b90b692ac` |
| `CFDLean/Exec/RealScalar.lean` | `1ffa874a796385474f160a5508233bf91d48a356d655477beacb78e9ca5ad17c` |
| `CFDLean/Exec/Refinement.lean` | `11c3750b4cbc3df0d4f950980cf06d31890800a5da721c3a6d47afd247ff3e60` |
| `CFDLean/Exec/MusclKernel.lean` | `adf7819d7da436a969a52c76443f61b2661691da03f2d8dd7086f8aa9acac380` |
| `CFDLean/Exec/LimiterKernel.lean` | `ca3223409971be33a593ed31d8e28f64a55e74a083711393ed96db7c9bf32e50` |
| `CFDLean/Exec/E1/Binary64.lean` | `5741ec6216b01a748df80820180e7e2b058bba02666457a0d8dba84f294d5cbf` |
| `CFDLean/Exec/E1/ExactStep.lean` | `6ed302bb09ef4d901bef77466ae82d53c8fd68cb931e4b2cb4a0c1d9ee673567` |
| `CFDLean/Exec/E1/Budget.lean` | `5b42798dca6ff14d3d31b9f9bf7d727825fe116081707c805eb9626063402691` |
| `CFDLean/Exec/E1/Propagation.lean` | `d11d62a92dbff70bce08acaf8c75f686ad73020f6d48b71d303a569228c5c836` |
| `CFDLean/Exec/E1/PropagationChecker.lean` | `8ee3156a3adc48d8c024002a1c4db1e6dc84117935237e1eb8b273e2f3aa8a9d` |
| `CFDLean/Exec/E1/SSPRK3.lean` | `405c34b086e7ebe2b4a4f642afac339be1a6ff76869358306c523d96e7eca3c2` |
| `CFDLean/Exec/E1/SSPRK3Checker.lean` | `28a77b94a5510aee0b08d7e0dde8c7b33c13fc45a93c86b716883073d76fc804` |
| `benchmarks/ReviewCases/e1p_propagation_oracle.py` | `1658725a8bafc81c4d7b5db02c2ba2a15770a568d590c74e8aedadf8ce470623` |
| `benchmarks/ReviewCases/e1s_ssprk3_oracle.py` | `876ebcb5e342180ebb34bdd2b9977e31352c2d653d0a12a4943177bd0b750b3b` |

## Implementation review notes

- State E1I-B-2 success as absence of absorbing errors in every consumed result. Cover both
  division by an interval containing zero and the endpoint cap.
- Record the measured plateau maximum widths for FE and SSPRK3 alongside the cost matrix.
  The proposal oracle gives exact three-step maxima of `6·2^-80` and `22·2^-80`, respectively.

Implementation starts from develop after the freeze merges under the
[standing authorization](../Standing_Authorization.md). An independent implementation verdict
is required separately.

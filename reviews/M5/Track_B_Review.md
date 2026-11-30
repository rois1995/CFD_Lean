# M5 implementation review handoff

Agent technical assessment of merged develop at `a8f77fb30da85a28ec4d7db599d4c5ed04c8f147`.
Original mathematical candidate `9cf51ff4c2d37965c332ee1da724e8c097d1795c`.
Frozen scope `9ee58a9a0226844cda835ac0b8285d64891f1dd0`, after the independent proposal review.
[Contract](../../specifications/M5.md) · [Result map](../../specifications/M5-results.json) ·
[Proof map](../../references/M5.md) · [Original independent review handoff](implementation/README.md).

| Claim | Finding on the merged baseline |
| --- | --- |
| M5-U, M5-V | `meshStep` uses the old field in the entire M4 residual. At a used node it subtracts the integrated residual times the step divided by that node's M2 dual volume. The definition branches before division at unused nodes. Positivity comes from actual incidence and M2 geometry, and unused residual and volume vanish separately. |
| M5-B | Local cancellation of the actual volume reduces the common-step amount change to the old M4 global residual balance. Prescribed exterior Roe transfers remain in all components. Traction contributes zero mass and energy and retains old owner pressure times the area vector in momentum. The physical wrapper adds γ > 1, old used-node and prescribed exterior admissibility, and nonnegative time. |
| M5-L | An edge contributes `(τ_tail − τ_head) F` to the weighted residual, and a boundary patch contributes `τ_owner G`. Both enter the amount change with a minus sign. Equal used-node steps recover M5-B. General local steps can change the total even at zero net boundary transfer. |
| M5-C | Uses M4 closure on conforming geometry, γ > 1, an admissible common state, traction tangency, and matching prescribed exterior states before applying the zero-residual update. No general post-step admissibility follows. |
| M5-O | Transports used support, volumes, steps, nodal states, edge/boundary areas, boundary kinds and exterior data. M4 transports the actual residual. This is relabeling of the data of an actual mesh; reconstruction of new geometry is outside scope. |

M1 supplies the conservative state and pressure, M2 the actual dual measure and incidence, M3 the oriented Roe transfer,
and M4 assembly, boundary realization and compatible preservation. Inspected
[update and balance declarations](../../CFDLean/Time/ExplicitEuler.lean) and
[exact controls](../../CFDLean/Time/Controls.lean) against the 43 bindings. The frozen contract and result-map files
are byte-identical to the mathematical candidate. The two M5 source diffs show import relocations and proof-script port
edits. The theorem headers and numerical definitions relevant to these claims are unchanged.

The unequal-step control changes the amount by `r / 48`, where the residuals are `r,0,0,−r` and
`r=(1/6,0,0,1/6,5/12)`. This gives `(1/288,0,0,1/288,5/576)`. The hot/cold open-face control uses volume
`1/24` and subtracts 24 times the actual residual `(1/12,1/6,0,0,1/3)` from `(1,0,0,0,3)`, yielding
`(−1,−4,0,0,−5)`. This disproves unrestricted admissibility. The unused allocation and nonconstant
relabeling controls detect an unguarded all-node update and incomplete data transport, respectively.

**Mandatory findings from the agent assessment:** none. **Non-blocking:** keep the original source-edition inspection
limit in the proposal review. **Independent external implementation verdict:** pending. CI, the
[archived original replay](../../evidence/M5-source-replay/replay.json), and this technical assessment are separate
evidence. M6, CFL/stability, output positivity, time accuracy, and machine arithmetic remain outside the freeze.

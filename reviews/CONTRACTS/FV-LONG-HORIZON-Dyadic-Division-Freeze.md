# F6 exact dyadic division · independent scope freeze

Independent reviewer: claude-poli, Claude Opus 5.5, medium effort.

- Verdict: **FREEZE**, with no mandatory findings.
- Proposal head: `2867f537a218f4aad5779638fb0e1b3f9a3ecfb2`.
- Proposal tree: `a1556edd9710e858212d20b7e49d63d039dc4825`.
- Base: `c6a92d61667885fde6fa51da46234765aebeba5e`.

## Independent freeze checklist

- [x] Principles compliance checked against the exact proposal head. The E1 backend and principles 11, 12, 14 and 18 apply. The sole design change is the exact integer evaluation of dyadic division, with the previous rational expression retained as the equality specification. There are no exceptions.
- [x] No-copy model and mesh check passed. The scope adds no model, mesh, limiter, reconstruction, lift, transfer, residual/scatter or time layer. There are no exceptions.

The reviewer verified the exact predecessor source and closure pins, retained F6 case and campaign limits, preserved classification and evidence, mandatory comparator and cost limit, and the complete equality obligation including negative and zero-containing denominators. The reviewer independently checked the corner-selection formula in 117,612 small examples. The Lean proof and the native, closure and evidence checks remain implementation acceptance obligations.

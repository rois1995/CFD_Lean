# Indexed FV state materialization acceptance

The [independent review](https://github.com/rois1995/CFD_Lean/pull/225#issuecomment-7562663849)
approved `d3050c3e178932e41fb4d0fee84d561e82f71150` under the
[frozen scope](../../specifications/FV-state-materialization-proposal.md).
[PR #225](https://github.com/rois1995/CFD_Lean/pull/225) merged as
`286f3097c1577cce970ee0539304297509748bec`.

The review accepted the generic round trip `Components.materialize_eq` and
the whole indexed step equality `Fixed2D.firstOrderStepStored_eq`. The
same driver loop uses the stored step for Euler and the original step for
scalar advection. [Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48368284668)
and [Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/48368284323)
passed on the approved head and the inherited raw types were preserved.

The [exact-head paired replay](https://github.com/rois1995/CFD_Lean/actions/runs/48368284585)
passed every native gate. Its [artifact](https://github.com/rois1995/CFD_Lean/actions/runs/48368284585/artifacts/16315652519)
has SHA-256 `76148ffa4ace7aff3e98a3a51a9c67d666dd7ec53380a672c98f0745e7aacb4f`.
The [qualification report](FV-State-Materialization-2D.md) explains the
procedure and records the first qualifying run.

Each digest below hashes the four-step array of word records in the artifact,
serialized as UTF-8 compact JSON with lexicographically sorted object keys.
The records include every component of every cell and face transfer.
The independent oracle reproduced those words.

| Four-step fixture | SHA-256 of records |
| --- | --- |
| `fixed-euler-triangles-4.json` | `d3cccd35a72f3f149cb8418ce450e704c1602d4b9b691aa8ab2c5fab0bcbba48` |
| `fixed-euler-patch-4.json` | `e18b6330a3de7c2c825d44c9bcbcd8f41a100c47139f4e0e2a47b1844b261248` |
| `fixed-euler-grid16-4.json` | `1a2c36894712b2827c9c6b724ebb10aa20dfc4b258549b6655382a7be7c48337` |

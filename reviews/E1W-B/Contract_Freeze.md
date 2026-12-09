# Independent E1W-B contract freeze

The independent review of [PR #145](https://github.com/rois1995/CFD_Lean/pull/145) at
`0eca4a87e63ca957a546d18a2f08c55e0633e8d7` accepted E1W-B-1 through E1W-B-4,
subject to the rough-data rejection row and explicit CFL and weighted-budget
scope. Amendment `1148c2c7e66cc08f93410d76778d39f6f20b6fed` records those conditions.
The develop and kernel base is `1be86f2990fa3a67151d2ad77ea1f92a7389c0c6`. The
toolchain is Lean v4.36.0. The draft result map at the amendment pins the
accepted dependencies, exact gate inputs and qualification oracle.

| Reviewed input | SHA-256 at the reviewed head | SHA-256 at the amendment |
| --- | --- | --- |
| [Proposal](../../specifications/E1W-B-proposal.md) | `73b365c95d908de34bfac61eae4b523fb252cd66e1883809152acaf46db33f34` | `4a9a808aff848a9db2cd0a1e2a87ea668d5f2792bbda3997404b2c393143740b` |
| [Result map before recording freeze status](../../specifications/E1W-B-results.json) | `c269277d31e787e1fd117f0ae1781851fe481806450ba7a62701673dba10a276` | `7555198f3e7e006ebbed6e7a71b4f51f31879a2d924324be69fbe0f061878249` |
| [Oracle](../../benchmarks/ReviewCases/e1w_b_burgers_oracle.py) | `4bc95660c0f7b529059629296250a0dccadaab73074a46709463bd32e01b0372` | `a3e5640fbba90417cae6f6c8f84d70d172f17bc8d3297b740734349ec0b156e2` |

The accepted claim covers the uniform periodic first-order Burgers FE and
SSPRK3 trajectories at decoded inputs. The budget limits dx-weighted L¹
discrepancy. The checker returns a separate per-cell corollary. CFL above
0.5 is excluded. Steps above CFL 0.25 require the stage-local guard.
The two positive 64-cell fixtures and both methods accepted 1,000 steps
under the fixed gate. The 64-cell rough FE trace met the decoded CFL cap
and rejected with `contraction-guard` at prefix 1.
[Hosted freeze replay](https://github.com/rois1995/CFD_Lean/actions/runs/47408833283/job/145306567276)

## Implementation conditions

1. Add new checker, proof and replay modules. Preserve the accepted
   E1P, E1S and E1I-B baseline blobs byte for byte.
2. Prove the guard-to-monotonicity and product-box contraction theorems
   as new public statements. Bound types must use public definitions.
3. Replay the exact controls and full gate matrix with the compiled
   checker. Verify each positive prefix, its weighted bound and per-cell
   output, and the negative row's rejection reason and first failing
   prefix. Record checker timings, revision, toolchain, executable
   digest and the hosted run URL and job.
4. Preserve the raw types of accepted theorems. The inherited
   `evidence/raw-types.json` SHA-256 is
   `31c09861e7a9f57cfb33c93eb17c2ea99604f9469de7809ef6124c674b01374e`.

The review recommends keeping this milestone offline and handling any
`fv1d` integration in a case-file follow-up. It also recommends diagnosing
stage guard failures that arise from the conversion of a full L¹ radius
to a per-cell radius. These recommendations are recorded in the proposal.

Implementation starts after this freeze merges under the
[standing authorization](../Standing_Authorization.md). An independent
implementation verdict is required separately.

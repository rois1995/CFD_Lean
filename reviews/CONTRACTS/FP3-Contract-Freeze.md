# FP3 independent scope freeze

Claude Opus 5.5 at medium effort approved `5c76410e756286fc2b6f43b872755b55de43dd78`. The [proposal](../../specifications/CONTRACTS-FP3-proposal.md) has SHA-256 `3b65983749d7270f7f0efcd71db04289d8511558634bd94fd571a7e864677e28`. The review dossier has SHA-256 `196c234310620fc2586499777badddfcecb9c75d37436d535c94416b3c5ad6a2`.

The reviewer approved the staged envelope, use of the FP2 bound and E1S contraction, separate coefficient and rounding defects, the product underflow allowance and the native trust boundary.

The initial values are finite decoded words in the stated initial box. The quantifier covers every finite decoded schedule whose timesteps are in the stated range. The width and step words used in the theorem must be the words passed to the executable observation. Bind the actual coefficient words used by that observation. The later runtime qualification must account for the two individually rounded products and the rounded sum.

The [coefficient-word clarification](https://github.com/rois1995/CFD_Lean/commit/137b7e12)
changed the proposal SHA-256 from `3b65983749d7270f7f0efcd71db04289d8511558634bd94fd571a7e864677e28`
to `7ed6a5d6d13db33a5179c4538e014636161efd391ce43c76ff1272ea66181847`.
It makes the modeled coefficient equality explicit in the stage and trajectory
statements. The run proof discharges that equality with `fp3_coefficient_words`.
The native replay still checks the four words observed in the compiled path.

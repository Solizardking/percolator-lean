# Per-binary composition worklist (upstream #105)

This is a research worklist, not a certificate. It records six exact build targets from scripts/build-and-test.sh and candidate existing source theorems, which have different scopes. No ELF hashes or composed theorem names are asserted until actual builds and kernel checks succeed.

| ELF | Entrypoint | Candidate source theorem (under Percolator.Verify) |
| --- | --- | --- |
| percolator.so | Percolator.Core.entrypoint | TypedComposition.programAgaveTrace_preserves_globalInv |
| oracle_adapter.so | Percolator.OracleAdapter.entrypoint | TypedOracleAdapterSpecs.oracleAdapter_crank_respects_pin_and_auth |
| reward_module.so | Percolator.RewardModule.entrypoint | TypedRewardModuleSpecs.rewardModule_deposit_claim_conserved |
| insurance_module.so | Percolator.InsuranceModule.entrypoint | TypedInsExitLiveness.ins_trace_sequential_redemptions_solvent |
| oracle_amm_matcher.so | Percolator.OracleAmmMatcher.entrypoint | TypedOracleAmmSpecs.oracleAmm_match_bounds_and_return_header |
| percolator_vault.so | Percolator.PercolatorVault.entrypoint | TypedVaultExitLiveness.pv_trace_sequential_redemptions_solvent |

For each row:

1. Verify the candidate theorem's statement, assumptions, and axiom footprint. Establish dispatcher-level coverage and prove a bridge to the compiler observation boundary. A handler theorem or multi-step economic theorem cannot simply be substituted for a single invocation property.
2. Establish semantic lowering correspondence (#69), general ELF execution refinement (#70), and coverage of faults and runtime premises. Halting-only relational composition is insufficient for total liveness.
3. Reproduce certification on the exact pinned source/compiler revisions. Check the exact byte array, manifest version and entrypoint. Do not infer semantic validity from a hash.
4. Compose the concrete dispatcher theorem with checked executable refinement. Bind evidence to the ELF digest; retain all hypotheses, including CPI/host, memory-layout and runtime premises.
5. Independently check the composed declarations; deployment readback and loader authority evidence are separate requirements.

The current Lake pin is unchanged. The experimental compiler branch is not a dependency of the project. The JSON alongside this document deliberately uses null for unestablished evidence; it must never be ingested as a production certificate.

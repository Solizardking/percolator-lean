# `percolator-lean` Verification & TCB Reference

This is the canonical map of the proof stack in this checkout: what each file proves, about which object
(compiled Lean handler, abstract model, or certified ELF), under which hypotheses, and what is **not** proved.
The user-facing summary is [`README.md`](README.md), the threat model is [`INVARIANTS.md`](INVARIANTS.md), the
Core audit guide is [`AUDIT_CORE.md`](AUDIT_CORE.md) and the wire reference is
[`ARCHITECTURE.md`](ARCHITECTURE.md).

**Research software. No independent production audit is claimed.**

## 1. How to read a theorem name here

Every statement in this repository is one of five kinds. The kind decides how much a reader may conclude.

| Kind | Object it talks about | What it lets you conclude |
|---|---|---|
| **Compiled (backward)** | A Lean handler or kernel run on `SvmState`: `handler input s = .ok () t → …` | A transaction that **succeeded** passed the listed guards and made the listed writes. It does not say a transaction succeeds. |
| **Compiled (forward)** | Same object, `premises → handler … = .ok …` | The run succeeds from the stated premises. Only a few of these remain (§4.6). |
| **Model** | A small `Nat`/`Int` state machine written for auditing (`CoreWorld`, `Percolator6World`, `Lp`, `Trader`, …) | A property of the model. It transfers to compiled code only through a refinement that is proved or assumed separately. |
| **Conditional bridge** | A theorem with a named hypothesis (`WaveHandlers`, `RefinesStep`, `CheckedArtifact`, …) | The conclusion, **if** somebody supplies the hypothesis. Section 8 lists which hypotheses nobody supplies yet. |
| **Witness** | A closed concrete instance | The statement family is inhabited. It is one case, not a general result. |

"Compiled" means the Lean program executed in the pinned `lean-svm` runtime model. It is not a claim about
deployed bytes. Section 5 covers the ELF boundary.

## 2. Measured scale

Measured on this working tree with `wc -l` over the listed files.

| Quantity | Value | How measured |
|---|---:|---|
| Implementation (`Percolator/` outside `Verify/`) | `13,098` LOC, `18` files | `wc -l` |
| Verification stack (`Percolator/Verify/`) | `24,261` LOC, `99` files | `wc -l` |
| Legacy byte-tower stack it replaces | `417,123` LOC, `1,970` files | `git grep -c ''` on the `HEAD` commit |
| Reduction | `17.2x` fewer proof lines | `417,123 / 24,261` |
| File accounting | `1,970 − 1,886 deleted = 84` kept, `+ 15` new `Promise*` files `= 99` | `git status` |
| Proof lines per implementation line | `1.85` | `24,261 / 13,098` |
| Theorems audited by `TypedHygieneCheck` | `5,499` | reported by the build-time audit, not recounted here |
| ... under `Percolator.Verify.` | `5,050` | same |
| ... under `Percolator.Core.Kernels.Specs.` | `449` | same |
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound` | same audit |
| Lean toolchain | `leanprover/lean4:v4.36.0` | [`lean-toolchain`](lean-toolchain) |

The three theorem counts and the axiom result come from the last `lake build --wfail Percolator
Percolator.Verify.TypedHygieneCheck` run on this tree. This document was written without re-running the build.
The pinned compiler and runtime model is **`lean-svm` revision `24dcb4613872e17d7a796bc093d31999d5f03157`**
([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)).

**The reduction removed proofs, not only lines.** The legacy stack contained constructive byte-level traces
and forward-existence witnesses on compiled code. Most of them are gone and are not re-proved in the new stack.
Section 8 lists them. A smaller stack is easier to audit. It is not a stronger result.

## 3. The four-layer architecture

`99` files in `Percolator/Verify/`: four layers (`97` files) plus the hygiene driver [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean)
and its one-line alias [`HygieneCheck`](Percolator/Verify/HygieneCheck.lean).

| Layer | Files | LOC | Contents | Kind |
|---|---:|---:|---|---|
| **0. Compiled handler & kernel specs** | `67` | `17,777` | Specs of the Lean handlers and kernels of Core and the ten companions, plus the generic frameworks | Compiled (backward), a few forward, generic lemmas |
| **1. Certified ELF bridges** | `15` | `2,665` | One leaf per `--certify` ELF target, the shared bridge, the index and non-vacuity witnesses | Conditional bridge |
| **2. Core user promises** | `8` | `1,935` | `CoreWorld` model promises and compiled Core summaries | Model, compiled (backward), conditional bridge |
| **3. Companion & 6-program promises** | `7` | `1,587` | LP exit games, companion promise bundles, `Percolator6World` | Model, compiled (backward), conditional bridge |

Dependencies point downward only: Layer 2 and 3 import Layer 0 and 1, never the reverse. The single entry point
for an auditor is [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean), which imports every promise file and proves
[`master_promise_layers_inhabited`](Percolator/Verify/PromiseMasterIndex.lean#L61) (three of the model layers are inhabited at once).

### 3.1 Layer 0 file list (`67` files)

| Group | Files | LOC | Subject |
|---|---:|---:|---|
| `AbstractKernelSpecs*` | `7` | `1,606` | Core kernels: settle, firewall, realize, sync, margin math, leg loops |
| `AbstractSimpleSpecs*` | `4` | `1,023` | Core Ops 0, 2, 4, 5, 14, 16, 19, 22 |
| `AbstractVaultSpecs*` | `4` | `986` | Core Ops 6, 7, 8, 9, 21, 24, 25 |
| `AbstractTradeAndLiqSpecs*` | `3` | `667` | Core Ops 10, 11, 12, 13, 17, 23 |
| `AbstractToken2022VaultCpi*` | `8` | `1,820` | Token-2022 `TransferChecked` commit and frames |
| `AbstractCompanionSuite*` | `4` | `1,055` | Vault, LimitMatcher, OracleAmm handler checks |
| `AbstractGovernanceSpecs*` | `6` | `1,050` | GovernanceModule |
| `AbstractInsuranceSpecs*` | `7` | `1,821` | InsuranceModule |
| `AbstractIncentivesSpecs*` | `8` | `2,120` | IncentivesModule |
| [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) | `1` | `923` | `TypedWorld`, `WaveHandlers`, conditional chain theorems |
| [`TypedRewardModuleSpecs`](Percolator/Verify/TypedRewardModuleSpecs.lean) | `1` | `783` | RewardModule |
| [`TypedToken2022Guard`](Percolator/Verify/TypedToken2022Guard.lean) | `1` | `424` | Token-2022 CPI guards |
| [`TypedEwmaAndOcoSpecs`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean) | `1` | `414` | EwmaOracle, LimitMatcher OCO |
| [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) | `1` | `343` | Companion regression fixes |
| [`TypedMatcherSpecs`](Percolator/Verify/TypedMatcherSpecs.lean) | `1` | `335` | Matcher |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | `1` | `298` | Oracle-censorship window arithmetic |
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | `1` | `297` | `AbstractWorld`, `AbsRel`, `RefinesStep`, `sim_lifts_inv` |
| [`TypedOracleAmmSpecs`](Percolator/Verify/TypedOracleAmmSpecs.lean) | `1` | `266` | OracleAmmMatcher |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | `1` | `244` | Generic `Game` / `Contract` / `ValueContract` |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | `1` | `227` | ADL arithmetic model |
| [`TypedOracleAdapterSpecs`](Percolator/Verify/TypedOracleAdapterSpecs.lean) | `1` | `226` | OracleAdapter and Core Op 4 clamp |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | `1` | `181` | Generic `RGModule` composition |
| [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean) | `1` | `123` | Pure trade-core definitions |
| [`TypedInsCpiForward`](Percolator/Verify/TypedInsCpiForward.lean) | `1` | `435` | Support: forward CPI marshalling for insurance withdraw |
| [`TypedToken2022InitFixture`](Percolator/Verify/TypedToken2022InitFixture.lean) | `1` | `110` | Support: concrete KYC-mint `InitDex` fixture |

The first 23 rows are the `65` named spec files (`17,232` LOC). The last two are support files imported by them.

### 3.2 Layers 1 to 3 file list

| Layer | File | LOC |
|---|---|---:|
| 1 | [`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) | `273` |
| 1 | [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean) | `236` |
| 1 | [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) | `193` |
| 1 | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | `205` |
| 1 | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | `134` |
| 1 | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | `143` |
| 1 | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | `143` |
| 1 | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | `157` |
| 1 | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | `121` |
| 1 | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | `146` |
| 1 | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | `206` |
| 1 | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | `216` |
| 1 | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | `237` |
| 1 | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | `122` |
| 1 | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | `133` |
| 2 | [`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) | `279` |
| 2 | [`PromiseCoreConservation`](Percolator/Verify/PromiseCoreConservation.lean) | `219` |
| 2 | [`PromiseCoreCustodyNi`](Percolator/Verify/PromiseCoreCustodyNi.lean) | `204` |
| 2 | [`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean) | `151` |
| 2 | [`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean) | `276` |
| 2 | [`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean) | `276` |
| 2 | [`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean) | `274` |
| 2 | [`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) | `256` |
| 3 | [`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean) | `276` |
| 3 | [`PromiseVaultLp`](Percolator/Verify/PromiseVaultLp.lean) | `274` |
| 3 | [`PromiseInsuranceLp`](Percolator/Verify/PromiseInsuranceLp.lean) | `279` |
| 3 | [`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) | `211` |
| 3 | [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) | `189` |
| 3 | [`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) | `278` |
| 3 | [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean) | `80` |

## 4. Layer 0: compiled handler and kernel specs

Unless a row says otherwise, every theorem in this section is **compiled (backward)**: it starts from a
successful run of the named Lean handler and derives guards and effects.

### 4.1 Core: all 21 live opcodes

| Op | Handler | Backward spec |
|---:|---|---|
| 0 | `handleInitDex` | [`handleInitDex_spec`](Percolator/Verify/AbstractSimpleSpecsC.lean#L204) |
| 2 | `handleCreateMarket` | [`handleCreateMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L113) |
| 4 | `handleUpdateOracle` | [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecsB.lean#L152), [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36) |
| 5 | `handleInitPortfolio` | [`handleInitPortfolio_spec`](Percolator/Verify/AbstractSimpleSpecsA.lean#L188) |
| 6 | `handleDepositCollateral` | [`handleDepositCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L85) |
| 7 | `handleWithdrawCollateral` | [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L182) |
| 8 | `handleDepositInsurance` | [`handleDepositInsurance_gen_noWrap`](Percolator/Verify/AbstractVaultSpecsTransfers.lean#L181) |
| 9 | `handleWithdrawInsurance` | [`handleWithdrawInsurance_gen`](Percolator/Verify/AbstractVaultSpecsTransfers.lean#L184) |
| 10 | `handleRefreshLeg` | [`handleRefreshLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecsB.lean#L138) |
| 11 | `handleTrade` | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecsA.lean#L185) |
| 12 | `handleLiquidate` | [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecsB.lean#L42) |
| 13 | `handleClearDeadLeg` | [`handleClearDeadLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecsB.lean#L244) |
| 14 | `handleStartWindDown` | [`handleStartWindDown_spec`](Percolator/Verify/AbstractSimpleSpecsA.lean#L123) |
| 16 | `handleResolveMarket` | [`handleResolveMarket_spec`](Percolator/Verify/AbstractSimpleSpecsB.lean#L74) |
| 17 | `handleClaimResolved` | [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecsB.lean#L96) |
| 19 | `handleCloseAccount` | [`handleCloseAccount_spec`](Percolator/Verify/AbstractSimpleSpecsB.lean#L253) |
| 21 | `handleClaimReward` | [`handleClaimReward_complete`](Percolator/Verify/AbstractVaultSpecsTransfers.lean#L202) |
| 22 | `handleSetPortfolioMatcher` | [`handleSetPortfolioMatcher_spec`](Percolator/Verify/AbstractSimpleSpecsA.lean#L266) |
| 23 | `handleTradeWithMatcher` | [`handleTradeWithMatcher_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L48), [`handleTradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L108) |
| 24 | `handleDepositBuffer` | [`handleDepositBuffer_gen`](Percolator/Verify/AbstractVaultSpecsTransfers.lean#L190) |
| 25 | `handleWithdrawBuffer` | [`handleWithdrawBuffer_gen`](Percolator/Verify/AbstractVaultSpecsTransfers.lean#L199) |

Dispatcher structure: [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L171) splits a successful `Core.dispatch` into the 21
opcode/handler pairs, [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L128) rejects the dead opcodes and
[`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L140) rejects empty instruction data.

**What these specs do not give.** They are per-handler statements about the bytes each handler reads and
writes. They are **not** assembled into the per-opcode invariant-preservation interface `WaveHandlers`
(§4.3), and they do not prove that a transaction succeeds.

### 4.2 Core kernels (`Percolator.Core.Kernels.Specs`, `449` audited theorems)

| Kernel | Spec |
|---|---|
| `settleAndRefreshLeg` | [`settleAndRefreshLeg_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L184), [`settleAndRefreshLeg_core`](Percolator/Verify/AbstractKernelSpecs.lean#L127) |
| `settleFirewallLoss` | [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecsFirewall.lean#L155), [`firewall_outcome`](Percolator/Verify/AbstractKernelSpecsFirewall.lean#L134) |
| `realizeWinnerPnl`, `realizeFrontedPnl` | [`realizeWinnerPnl_spec`](Percolator/Verify/AbstractKernelSpecsRealize.lean#L155), [`realizeFrontedPnl_spec`](Percolator/Verify/AbstractKernelSpecsRealize.lean#L90) |
| `writeOffShortfall` | [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecsRealize.lean#L205) |
| `creditMarketFromLoser` | [`creditMarketFromLoser_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L61) |
| `syncLegMargins` | [`syncLegMargins_spec`](Percolator/Verify/AbstractKernelSpecsSync.lean#L49), [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecsSync.lean#L151) |
| Margin math | [`computeMarginReq_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L162), [`computeMarginWithAdlFloor_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L179), [`mulDiv64CeilSat_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L131) |
| ADL scale | [`deriveAdlU64_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L183), [`proportionalRawRedU64_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L214), [`postAdlRawAddU64_spec`](Percolator/Verify/AbstractKernelSpecsMath.lean#L225) |
| Leg loops | [`findLegLoop_spec`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L94), [`checkAllLegsFreshLoop_spec`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L214), [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L178) |
| Effective quantity, close cap | [`effQtyCeil_spec`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L30), [`legCloseCap_spec`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L35), [`sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L234) |
| Freshness | [`verifyLegFreshAgainstMkt_spec`](Percolator/Verify/AbstractKernelSpecsRealize.lean#L16) |

### 4.3 Core chain composition: conditional on `WaveHandlers`

[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) defines the trusted world record [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L312), the compiled
trace relation and the interface [`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L468): one `HandlerPres w op` obligation for
each of the 21 live opcodes, saying that a successful handler run preserves the global invariant `w.Inv`.

Given `H : WaveHandlers w`, these hold for every compiled trace from an invariant state:

- [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L667): `w.Inv` and frozen authorities.
- [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L676): `liabilities = vaultBal ≤ splBal`.
- [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L681): the SPL vault balance falls only on
  opcodes `7, 9, 12, 21, 25`.
- [`typedChainTrace_bounty_not_claimable`](Percolator/Verify/TypedChainComposition.lean#L715): the closed inflow/outflow ledger.
- [`programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L671): the same for Agave traces, additionally
  under [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) seed-domain coverage.

**`WaveHandlers` is not constructed anywhere in this stack.** The legacy stack built it from byte-level wire
proofs of all 21 handlers. Those files were removed. Every theorem in this subsection, and every theorem in
Layers 1 to 3 that takes `H : WaveHandlers …`, is therefore a conditional bridge with an undischarged
hypothesis. Some source docstrings still describe it as "discharged by the wire layer" or call a theorem taking
it "unconditional". Read the hypothesis list, not the docstring. This is gap **G1** in §8.

`TypedChainComposition` also keeps conditional no-saturation arithmetic
([`typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L888)) and a late-depositor insurance floor
([`typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L789)), both under their own explicit premises. Those premises include the per-handler hypotheses
`HandlerInsDeposit` and `HandlerKRate`, which are not discharged either.

### 4.4 Generic frameworks

| File | What it provides |
|---|---|
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | Typed view `abstractOf` of an `AccountDb`, the relation [`AbsRel`](Percolator/Verify/AbstractWorld.lean#L50) (total: [`AbsRel.total`](Percolator/Verify/AbstractWorld.lean#L141), functional: [`AbsRel.unique`](Percolator/Verify/AbstractWorld.lean#L73)), [`RefinesStep`](Percolator/Verify/AbstractWorld.lean#L242) and the transport lemma [`sim_lifts_inv`](Percolator/Verify/AbstractWorld.lean#L273) |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | [`RGModule`](Percolator/Verify/AbstractRelyGuarantee.lean#L33), two-module and n-module composition ([`rg_parallel_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L64), [`rg_n_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L114)) and the conditional compiled lift [`rg_lifts_multi_compiled`](Percolator/Verify/AbstractRelyGuarantee.lean#L170) |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | Alternating owner/environment [`Game`](Percolator/Verify/AbstractExitGame.lean#L53) with [`Contract`](Percolator/Verify/AbstractExitGame.lean#L69) (bounded exit: [`bound`](Percolator/Verify/AbstractExitGame.lean#L99)) and [`ValueContract`](Percolator/Verify/AbstractExitGame.lean#L186) (value floor: [`valued_play_floor`](Percolator/Verify/AbstractExitGame.lean#L192)) |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | Window survival arithmetic [`window_survival`](Percolator/Verify/AbstractCensorshipBounds.lean#L123), tied to the compiled oracle clamp by [`compiled_handleUpdateOracle_is_reach_step`](Percolator/Verify/AbstractCensorshipBounds.lean#L200) |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | ADL arithmetic: [`rawB_le_thousand_eff`](Percolator/Verify/TypedAdlSafety.lean#L68), [`reduced_adl_five_move_keeper_firewall_unconditional`](Percolator/Verify/TypedAdlSafety.lean#L160) (arithmetic over a model, not a chain theorem) |

### 4.5 Companion programs

| Program | Representative backward specs |
|---|---|
| PercolatorVault | [`percolatorVault_init_pins_authorities`](Percolator/Verify/AbstractCompanionSuiteVault.lean#L32), [`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuiteVault.lean#L257), [`pv_dust_burn_exit_gate_passes`](Percolator/Verify/AbstractCompanionSuiteVault.lean#L160) |
| InsuranceModule | [`compiled_deposit_pricing_and_cpi`](Percolator/Verify/AbstractInsuranceSpecsDeposit.lean#L82), [`compiled_withdraw_exact_payout`](Percolator/Verify/AbstractInsuranceSpecsWithdraw.lean#L202), [`compiled_withdraw_timer_gate`](Percolator/Verify/AbstractInsuranceSpecsWithdraw.lean#L197), [`compiled_requestWithdraw_locks_timer`](Percolator/Verify/AbstractInsuranceSpecsWithdraw.lean#L232) |
| InsuranceModule ledger | [`compiled_insDeposit_refines_insPoolStep`](Percolator/Verify/AbstractInsuranceSpecsDeposit.lean#L85), [`compiled_insWithdraw_refines_insPoolStep`](Percolator/Verify/AbstractInsuranceSpecsWithdraw.lean#L218), [`combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecs.lean#L171) |
| RewardModule | [`rewardModule_init_pins_authorities`](Percolator/Verify/TypedRewardModuleSpecs.lean#L132), [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L39), [`rewardModule_token2022_rejects_unsafe_extensions`](Percolator/Verify/TypedCompanionFixes.lean#L289) |
| GovernanceModule | [`gov_lock_credits_exact_amount`](Percolator/Verify/AbstractGovernanceSpecsClose.lean#L51), [`gov_castVote_no_double_vote_and_locks_past_end`](Percolator/Verify/AbstractGovernanceSpecsVote.lean#L180), [`gov_unlock_owner_only_and_disjoint_from_voting`](Percolator/Verify/AbstractGovernanceSpecsVote.lean#L221), [`gov_no_mint_authority_or_treasury`](Percolator/Verify/AbstractGovernanceSpecsStory.lean#L65) |
| IncentivesModule | [`incentives_claimEpoch_strictly_bounded`](Percolator/Verify/AbstractIncentivesSpecsSchedule.lean#L196), [`incentives_only_cpi_is_capped_mint`](Percolator/Verify/AbstractIncentivesSpecsMint.lean#L86), [`incentives_target_indexed_global_issuance`](Percolator/Verify/AbstractIncentivesSpecs.lean#L118), [`incentives_applyGov_rejects_vetoed`](Percolator/Verify/AbstractIncentivesSpecsClose.lean#L185) |
| OracleAdapter | [`oracleAdapter_crank_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L92), [`oracleAdapter_init_pins_feed_and_market`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L172) |
| EwmaOracle | [`ewmaOracle_crank_price_clamp_and_horizon`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L187), [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L280) |
| Matcher | [`matcher_init_pins_authorities`](Percolator/Verify/TypedMatcherSpecs.lean#L63), [`matcher_match_return_header_and_bounds`](Percolator/Verify/TypedMatcherSpecs.lean#L262) |
| LimitMatcher | [`limitMatcher_place_requires_owner_signer`](Percolator/Verify/AbstractCompanionSuiteLimit.lean#L48), [`limitMatcher_trigger_price_sound`](Percolator/Verify/AbstractCompanionSuiteLimit.lean#L114), [`limitMatcher_oco_cancel_clears_slot`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L32) |
| OracleAmmMatcher | [`quoteBody_risk_and_header`](Percolator/Verify/TypedOracleAmmSpecs.lean#L97), [`ammImEntryCap`](Percolator/Verify/TypedOracleAmmSpecs.lean#L86), [`oracleAmm_blackout_fail_closed`](Percolator/Verify/AbstractCompanionSuiteAmm.lean#L261) |
| Core matcher interface | [`matcherHeader_valid`](Percolator/Verify/AbstractTradeAndLiqSpecsA.lean#L24), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecsA.lean#L30), [`matcherCpi_single_preserves`](Percolator/Verify/AbstractTradeAndLiqSpecsB.lean#L219), [`dispatch_tradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L161) |
| Token-2022 | [`handleInitDex_rejects_accounting_extensions`](Percolator/Verify/AbstractSimpleSpecs.lean#L127), [`handleInitDex_accepts_kyc_extension`](Percolator/Verify/AbstractSimpleSpecs.lean#L164), [`tokenTransferChecked_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L106), [`tokenTransferCheckedSigned_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L125) |

**Scope notes on these specs** (carried over from before the reduction; the theorems are unchanged):

- **Handlers with no spec theorem in this stack.** `PercolatorVault`: `SetVaultMatcher`, `RequestWithdrawVault`,
  `CancelWithdrawVault`, `SettleMaturedWithdrawVault`, `RequestVaultAmmExit`, `CancelVaultAmmExit`.
  `RewardModule`: `SettleEpoch` (and `StartEpoch` only through its tail computation). `LimitMatcher`:
  `InitBook`, `CancelAll`. `OracleAmmMatcher`: `RequestAmmExit`, `CancelAmmExit`. `IncentivesModule`:
  `InitWithGenesisTargets`. Their certified leaves cover opcode routing only.
- **Vault NAV bounds.** [`percolatorVault_deposit_withdraw_nav_bounds`](Percolator/Verify/AbstractCompanionSuiteVault.lean#L257) states the
  checks over existentially quantified intermediate states. The NAV-load input state is not tied to the entry
  state, and it is not mechanized that the handler's earlier writes leave the vault portfolio untouched.
- **EwmaOracle terminal state.** [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L280) shows a crank runs only
  in the live or settling state and relates the final state byte and settled price to an intermediate state
  of the same crank. Whole-lifecycle monotonicity is not proved.
- **OracleAmmMatcher config.** The program has no config opcode. `oracleAmm_config_requires_authority` is a
  statement about the shape of a successful dispatch (opcodes `0, 2, 3, 4`) with existential witnesses.
- **Matcher.** `Matcher` has no caller check. The discount theorems in [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) are arithmetic
  mirrors of the on-chain scan.
- **OracleAdapter hybrid horizon** ([`oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L106)) is
  helper-level: it is not linked to Core's `lastOracleSlot` or to wind-down.
- **LimitMatcher OCO.** [`limitMatcher_oco_fill_cancels_sibling`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L299) only shows that an
  inactive slot does not fill. It is not evidence that a fill clears its sibling (gap **G7**).

The insurance ledger refinement [`combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/AbstractInsuranceSpecs.lean#L171) interleaves the
compiled `Deposit` / `Withdraw` handlers with Core market steps. Each Core step enters as the hypothesis
`MktInsStepLaw`. That law is no longer derived from the Core handlers in this stack (gap **G5**).

### 4.6 The forward (existence) results that remain

Forward results conclude that a run **succeeds**. The ones in this stack are local: helper kernels, CPI
marshalling stages and concrete fixtures. They include:

- [`cpiWithdrawInsurance_exists`](Percolator/Verify/TypedInsCpiForward.lean#L292): the PDA-signed 7-account insurance/buffer withdraw CPI
  returns `.ok` when the callee contract succeeds on the marshalled call. [`cpiDepositBuffer_ok`](Percolator/Verify/AbstractInsuranceSpecsDeposit.lean#L260)
  and [`Kit.cpiDepositCore_ok`](Percolator/Verify/AbstractInsuranceSpecsCpi.lean#L9) are the deposit-side CPI stages.
- [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L85): the whole `handleInitDex` handler
  succeeds and commits on **one concrete** KYC Token-2022 mint fixture.
- [`transferChecked_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L120) and
  [`initializeAccount3_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L110): the guarded Token-2022 syscalls exist.
- [`pv_dust_burn_exit_gate_passes`](Percolator/Verify/AbstractCompanionSuiteVault.lean#L160) and
  [`vault_hysteresis_headroom`](Percolator/Verify/PromiseVaultLp.lean#L116): the vault exit-gate kernel `pvRequireExitGate` succeeds under
  the stated arithmetic premises. These are about the gate kernel, not the whole `WithdrawVault` handler.
- [`checkAllLegsFlatLoop_succeeds`](Percolator/Verify/AbstractKernelSpecsLegs.lean#L121): the flat-leg loop kernel.
- [`rewardModule_maxEpochPot_at_maxRate`](Percolator/Verify/TypedCompanionFixes.lean#L158) and
  [`startEpochTail_terminal_dust_succeeds`](Percolator/Verify/TypedRewardModuleSpecs.lean#L527): RewardModule pot-cap and start-epoch tail
  computations.

There is **no general forward theorem** for a whole Core withdrawal, trade, liquidation or wind-down sequence,
for a vault or insurance withdrawal, for a governance unlock or for a reward claim. See **G3** in §8.

## 5. Layer 1: certified ELF bridges

### 5.1 Certification & TCB Boundary

`scripts/build-and-test.sh` compiles 13 ELFs with `lean-svm build … --certify`: the 12 targets below plus
`noop.so` from `Examples.Noop`, which has no leaf here. `--certify` makes the pinned compiler run its lowering,
optimization, refinement and emitted-ELF validators during the build. Layer 1 states, in Lean, what a certified
artifact would imply for each program.

**The vocabulary.** All of these are defined in the pinned `lean-svm`, not in this repository.

- `ProgramMachine` is the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact env entry opts sz hex` is the older artifact record. It carries a proof that strict
  certified compilation of the Lean entrypoint `entry` in environment `env` produced the ELF. The legacy leaves
  took one as a parameter. **The current leaves no longer mention `StrictElfArtifact`.**
- `CheckedArtifact sz hex` is its environment-independent replacement: a compile result whose lowering,
  optimization, machine and image validators all returned `true`, whose ELF has byte size `sz` and whose
  SHA-256 digest is fixed. **It does not itself say which Lean program the ELF was compiled from.** That link
  is the separate premise `SourceCorrespondenceOn`.
- `FullCursorReplayCertificate` (cursor-scratch ABI, 11 targets) and `FullReplayCertificate` (direct ABI,
  `EvilMatcher`) are replayable certificates from which a `CheckedArtifact` and its runtime obligations are
  derived ([`checkedCursor_halts_of_spec`](Percolator/Verify/TypedCertifiedElfBridge.lean#L199),
  [`checkedArtifact_halts_of_spec`](Percolator/Verify/TypedCertifiedElfBridge.lean#L178)).

**What every leaf proves.** For its program, given `art : CheckedArtifact expectedElfSize expectedSha256Hex`
and per-input runtime obligations `obs` (`CheckedCursorRuntimeObligations`, or `DirectRuntimeObligations` for
`EvilMatcher`):

1. a successful Lean `dispatch` run is matched by a `ProgramMachine` run of the artifact that never traps,
   halts deterministically with return code `0`, and ends in a state that agrees with the Lean post-state on
   account memory and on host metadata (`CheckedCursorMachineOutcome`; for the cursor-scratch ABI the host
   comparison ignores the stack pointer);
2. unknown opcodes are rejected by the artifact;
3. the committed `Chain` state after the machine run equals the Lean transaction semantics
   (`…_chain_txn_commit`);
4. the same commit lemma stated directly from a replay certificate (`…_full_cursor_replay_chain_commit`).

**What stays a parameter.** `art`, `obs`, the replay certificate `c` and the source-correspondence premise
`SourceCorrespondenceOn` are universally quantified in every leaf. **No concrete `CheckedArtifact` or replay
certificate for any of the 12 Percolator programs is constructed in Lean.** The only closed instances are the
toy programs in [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean)
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`direct_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L172),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)). All 12 bridges are therefore
conditional (gap **G6**).

**The five companion leaves changed meaning.** In the legacy stack `PercolatorVault`, `InsuranceModule`,
`RewardModule`, `GovernanceModule` and `IncentivesModule` lifted byte-level forward-existence witnesses
(a named operation runs to completion on the ELF). They now lift **backward soundness specs**
`certified_<mod>_<op>_sound`: if the Lean handler succeeded, the artifact halts with code `0` in an agreeing
state and the Layer 0 post-conditions hold. They no longer show that any operation can succeed.

| Target | ELF | `expectedElfSize` | Leaf | Operation-level theorems (all conditional on `art`, `obs`) |
|---|---|---:|---|---|
| `Core` | `percolator.so` | `113,664` | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | [`certified_core_refines_dispatch_ok`](Percolator/Verify/TypedCertifiedCore.lean#L29), [`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L89) (also needs `WaveHandlers`) |
| `PercolatorVault` | `percolator_vault.so` | `69,120` | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | [`certified_percolatorVault_deposit_sound`](Percolator/Verify/TypedCertifiedPercolatorVault.lean#L46), [`certified_percolatorVault_withdraw_sound`](Percolator/Verify/TypedCertifiedPercolatorVault.lean#L61) |
| `InsuranceModule` | `insurance_module.so` | `28,056` | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | [`certified_insuranceModule_withdraw_sound`](Percolator/Verify/TypedCertifiedInsuranceModule.lean#L46), [`certified_insuranceModule_requestWithdraw_sound`](Percolator/Verify/TypedCertifiedInsuranceModule.lean#L68) |
| `RewardModule` | `reward_module.so` | `38,280` | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | [`certified_rewardModule_init_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L41), [`certified_rewardModule_submitBid_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L57), [`certified_rewardModule_claimQuote_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L72) |
| `GovernanceModule` | `governance_module.so` | `24,912` | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | [`certified_governanceModule_lock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L49), [`certified_governanceModule_unlock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L65), [`certified_governanceModule_castVote_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L81) |
| `IncentivesModule` | `incentives_module.so` | `38,760` | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | [`certified_incentivesModule_claimEpoch_sound`](Percolator/Verify/TypedCertifiedIncentivesModule.lean#L46) |
| `OracleAdapter` | `oracle_adapter.so` | `25,152` | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | [`certified_oracleAdapter_init_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L60), [`certified_oracleAdapter_crank_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L35) |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` | `35,472` | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | [`certified_oracleAmm_quote_sound`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean#L39), [`certified_oracleAmm_config_requires_authority`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean#L97) |
| `EwmaOracle` | `ewma_oracle.so` | `27,008` | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | [`certified_ewmaOracle_init_pins_authorities`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L37), [`certified_ewmaOracle_crank_sound`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L92) |
| `Matcher` | `matcher.so` | `12,256` | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | [`certified_matcher_config_requires_authority`](Percolator/Verify/TypedCertifiedMatcher.lean#L48), [`certified_matcher_quote_bounds`](Percolator/Verify/TypedCertifiedMatcher.lean#L99) |
| `LimitMatcher` | `limit_matcher.so` | `20,168` | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | [`certified_limitMatcher_cancel_clears_slot`](Percolator/Verify/TypedCertifiedLimitMatcher.lean#L41) |
| `EvilMatcher` | `evil_matcher.so` (test fixture) | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | [`certified_evilMatcher_refines_runEntry`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L28), [`certified_evilMatcher_unknown_attackMode_rejects`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L37) (direct ABI) |

Every leaf also has `…_unknown_opcode_rejects` and the two commit lemmas. Sizes and digests are pinned in
[`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) and proved equal to the leaf constants by
[`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L159) and
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L175). `python3 -B scripts/check_certified_artifacts.py`
re-checks that parity from source, and with `--check-build-dir build` compares real `.so` files against the
pinned size and digest.

**Outside the model entirely:** the Agave loader, interpreter and JIT, and every deployment fact: that the
bytes on chain are these ELFs, that each program's upgrade authority has been removed, and the quote mint's
freeze and Token-2022 policy.

## 6. Layer 2: Core user promises

### 6.1 The `CoreWorld` model (four files)

[`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) defines a readable ledger model of Core: the state [`CoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L65), 21
broad actions [`CoreAction`](Percolator/Verify/PromiseCoreWorld.lean#L132) (one per opcode family plus `externalNoise`) and the step relation
[`CoreStep`](Percolator/Verify/PromiseCoreWorld.lean#L160).

**Read these four modelling choices before any theorem below.**

1. **It is an abstract protocol model, not the compiled program.** Nothing in this stack proves that compiled
   `Core.dispatch` refines `CoreStep`.
2. **Prices, funding indices and PnL formulas are not modelled.** Every re-mark of a leg is the
   nondeterministic [`SettleOk`](Percolator/Verify/PromiseCoreWorld.lean#L111): any outcome that conserves value between that one portfolio
   and the pools is allowed. The model says where value may move, not how much.
3. **Pools are global, not per market.** `insurancePool`, `bankruptcyBuffer`, `payoutPot` and `feePool` are
   single numbers for the whole DEX. The compiled program keeps them per market. Per-market isolation of pools
   is not expressible in this model.
4. **Conservation is an inequality.** [`FiveBucketConserved`](Percolator/Verify/PromiseCoreWorld.lean#L86) is
   `vaultBalance ≥ totalUserCash + insurancePool + bankruptcyBuffer + payoutPot + feePool`. Donations make it
   strict.

| Promise (model) | Theorem | Statement in one line |
|---|---|---|
| Five-bucket conservation | [`core_five_bucket_conservation`](Percolator/Verify/PromiseCoreConservation.lean#L128) | Holds at every state reachable from [`GenesisCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L241) |
| Solvency | [`core_solvency_from_genesis`](Percolator/Verify/PromiseCoreConservation.lean#L132) | The vault covers total user cash and each user's cash |
| Vault debit restriction | [`core_vault_debits_restricted`](Percolator/Verify/PromiseCoreConservation.lean#L142) | A step that lowers the vault is one of the five outflow actions |
| Frozen rules and authorities | [`core_rules_and_authorities_frozen`](Percolator/Verify/PromiseCoreConservation.lean#L208) | Existing markets keep their rules and four authority keys |
| Owner-scoped non-interference | [`other_users_cannot_reduce_flat_cash`](Percolator/Verify/PromiseCoreCustodyNi.lean#L133) | Any history `u` did not sign leaves a flat `u` flat with at least the same cash |
| One unsigned action | [`hostile_counterparty_cannot_unilaterally_modify_flat`](Percolator/Verify/PromiseCoreCustodyNi.lean#L50) | Cannot open, close, reprice or debit a flat portfolio |
| Trade consent | [`trade_requires_signature_or_opt_in`](Percolator/Verify/PromiseCoreCustodyNi.lean#L103) | A trade changes `u` only if `u` signed or delegated a matcher |
| Withdrawal signature | [`withdrawal_requires_owner_signature`](Percolator/Verify/PromiseCoreCustodyNi.lean#L148) | A successful withdraw from `u` was signed by `u` |
| Sibling-market isolation | [`hostile_sibling_cannot_touch_locked_mm`](Percolator/Verify/PromiseCoreCustodyNi.lean#L178) | An action on market `m₂` leaves every leg's `lockedMm` on `m₁ ≠ m₂` |
| Flat-cash exit | [`flat_cash_unconditional_exit`](Percolator/Verify/PromiseCoreFlatExit.lean#L62) | A reachable flat user with cash has one signed withdraw paying all of it, with no oracle premise |
| Exit after others act | [`flat_cash_after_other_user_history`](Percolator/Verify/PromiseCoreFlatExit.lean#L69) | The exit still exists and pays at least the starting cash |

Witnesses: [`genesis_deposit_trade_withdraw`](Percolator/Verify/PromiseCoreWorld.lean#L259) (a concrete init, deposit, trade, withdraw
history) and [`outage_exit_witness`](Percolator/Verify/PromiseCoreFlatExit.lean#L86) (a reachable state where the only market's oracle is
stale and the flat user still exits with `100`).

Sibling isolation covers `lockedMm` only. Shared free cash can still be consumed by a loss on another market.

**The bridge to compiled code is conditional.** [`flat_exit_lifts_to_compiled`](Percolator/Verify/PromiseCoreFlatExit.lean#L111) takes a
relation `R : AccountDb → CoreWorld → Prop` and the hypothesis
`RefinesStep R (compiled Core step) CoreTrace`. From them it concludes that the model state related to the end
of a compiled trace satisfies the invariant and has the model exit. **No `R` is constructed and the hypothesis
is not discharged** (gap **G2**). Even with it, the conclusion is the existence of a model step, not of a
successful compiled `handleWithdrawCollateral` run.

Two grounding lemmas tie the model's shape to compiled facts:

- [`compiled_withdraw_guards_match_model`](Percolator/Verify/PromiseCoreFlatExit.lean#L134) (compiled, backward, under transaction bounds and the CPI policy only): a
  successful `handleWithdrawCollateral` had the owner's signature, a positive amount within capital and
  `totalIm ≤ capital − amount + totalLockedMm`.
- [`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L124): along a vault-scoped Agave trace the SPL balance
  covers the five `Dex` buckets. Its docstring says "unconditional". It takes `H : WaveHandlers tw`, so it is
  conditional on **G1**.

### 6.2 Outage, liquidation, multi-DEX and compiled summaries (four files)

**[`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean).** Sections 1 to 4 are a one-trader lifecycle model
([`Trader`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L36), [`Step`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L46)) in `Nat` arithmetic.

| Promise | Theorem | Kind |
|---|---|---|
| Permissionless progress | [`outage_winddown_permissionless_progress`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L156) | Model |
| Bounded exit game (`legs + 2` cranks, payout floor) | [`winddown_bounded_exit_game`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L169), [`exit_value_cases`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L181) | Model, instance of [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) |
| `K = 4` censorship window, `m ≤ 200` bps | [`censorship_window_health_preservation`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L220) | Arithmetic over the compiled clamp rule |
| Wind-down needs a stale oracle | [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L237) | Compiled (backward) |
| Withdraw needs the owner | [`compiled_withdraw_needs_owner_signature`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L252) | Compiled (backward) |
| Model payout equals compiled claim formula | [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L229) | Definitional link |

The censorship bound is for a position with `1000` bps maintenance margin and a `50` bps liquidation fee, over
one four-slot window after a gap of at least two slots. It is not a bound for other parameters or longer
windows. **That a third party can actually run each crank on compiled code is a model statement**: the Core
specs are backward, so existence of a successful compiled `StartWindDown`, `ClearDeadLeg`, `ResolveMarket` or
`ClaimResolved` is not proved (gap **G3**).

**[`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| A successful liquidation passed the guard | [`compiled_liquidate_passes_guard`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L60) | Compiled (backward), symbolic execution of `handleLiquidate` |
| Healthy position immunity | [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L97) | Compiled: if settling at the sampled clock leaves the leg healthy, `handleLiquidate` cannot return `.ok` |
| Waterfall conservation | [`liquidation_waterfall_conserves_value`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L135) | Generic arithmetic over [`waterfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L124) |
| Firewall exhausts equity first | [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L149) | Compiled kernel |
| Buffer absorbs shortfall | [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L163) | Compiled kernel |
| ADL scale monotone and bounded | [`adl_scale_monotone_and_bounded`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L198) | Arithmetic over the `TypedAdlSafety` model |
| Dust-leg boundary | [`dust_leg_keeps_exposure_and_deletion_inflates`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L224) | Generic arithmetic |
| Reduce-only never increases risk | [`reduce_only_never_increases_risk`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L247), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L267) | Arithmetic, plus compiled close kernel |

Health in the immunity theorem is "no shortfall and `cachedMm ≤ capital + lockedMm + posPnl`" **after** the
handler's own settlement at its own clock sample. It is not a statement about health at an earlier price. The
generic `waterfall` has an insurance tier; the compiled bankruptcy path draws nothing directly from insurance,
so that tier is zero there (stated in the source next to `compiled_buffer_absorbs_shortfall`).

**[`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| Read-only accounts are untouched by a commit | [`dexStep_frame`](Percolator/Verify/PromiseCoreMultiDex.lean#L55) | Derived from `commitTx_readOnly_eq` in the runtime model |
| Disjoint-DEX isolation | [`multi_dex_disjoint_isolation`](Percolator/Verify/PromiseCoreMultiDex.lean#L87) | Frame theorem, assumes each step's writable metas stay inside the DEX's key domain |
| Parallel composition | [`multi_dex_parallel_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L142) | `RGModule` composition |
| Two-DEX solvency | [`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L171) | Conditional on `WaveHandlers` for both worlds (**G1**) |
| Frozen loader authority stays frozen | [`frozen_upgrade_authority_preserved`](Percolator/Verify/PromiseCoreMultiDex.lean#L235) | Model of the loader rule [`loaderAuthorized`](Percolator/Verify/PromiseCoreMultiDex.lean#L200) |

`loaderAuthorized` restates the BPF Upgradeable Loader authority rule. It is not verified loader code. Whether
a deployed ProgramData account is frozen to begin with is an operational check (**G9**).

**[`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean).**

- [`absRel_total_unique`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L38) and
  [`absRel_refines_image`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L50): every compiled step relation refines its own abstract
  image. This is generic and proves nothing about a hand-written model such as `CoreWorld`.
- Compiled (backward) summaries: [`initDex_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L117),
  [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L125), [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L134),
  [`depositCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L150),
  [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L159), [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L174),
  [`collateral_mint_freeze_guard`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L198).
- Conditional on `WaveHandlers` (**G1**):
  [`compiled_trace_abstract_solvency`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L103) and
  [`compiled_trace_vault_no_delegate`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L216).
- Witness: [`absRel_witness`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L247).

## 7. Layer 3: companion and six-program promises

### 7.1 LP exit games, vault and insurance

**[`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean)** is a small model of one LP leaving a share pool through the queued-exit path
([`Lp`](Percolator/Verify/PromiseLpExitGame.lean#L69), [`attempt`](Percolator/Verify/PromiseLpExitGame.lean#L94)). The headline is
[`queued_exit_bounded_and_fair`](Percolator/Verify/PromiseLpExitGame.lean#L261): every play of at least `delay + 3` owner attempts ends
withdrawn, paying at least the starting pro-rata cash claim and at most the request-time cap.

Its assumptions are explicit in [`Env`](Percolator/Verify/PromiseLpExitGame.lean#L105), the **rely** on everybody else:

1. nobody else changes this LP's receipt;
2. the timer never moves backwards;
3. nobody adds open initial margin (the matcher is armed reduce-only);
4. nobody burns below this LP's shares;
5. **`cash` per share never falls.**

Clause 5 excludes realized trading losses and insurance fronting draws. When it fails, only the bounded-exit
half applies, not the value floor. The model's `derisk` attempt sets open margin to zero: **that a reducing
fill is available is assumed, not proved** (it needs a willing counterparty).

**[`PromiseVaultLp`](Percolator/Verify/PromiseVaultLp.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| No dilution, equity conserved | [`vault_deposit_withdraw_no_dilution`](Percolator/Verify/PromiseVaultLp.lean#L80) | Model ledger [`VaultStep`](Percolator/Verify/PromiseVaultLp.lean#L46) priced by the program's own `pvMintSharesNat` / `pvWithdrawPayoutNat` |
| Genesis bootstrap | [`vault_genesis_bootstrap`](Percolator/Verify/PromiseVaultLp.lean#L94) | Arithmetic over the program's share functions |
| 10% / 20% hysteresis headroom | [`vault_hysteresis_headroom`](Percolator/Verify/PromiseVaultLp.lean#L116) | Compiled (forward) for the gate kernel `pvRequireExitGate` |
| Dust burns always pass the gate | [`vault_dust_burn_always_exits`](Percolator/Verify/PromiseVaultLp.lean#L135) | Compiled: gate kernel forward, `handleWithdrawVault` backward |
| Takeover authorization | [`vault_takeover_authorization`](Percolator/Verify/PromiseVaultLp.lean#L187) | Compiled (backward) for `handleVaultTakeoverLiquidate` |
| Sovereign exit game | [`vault_sovereign_exit_game`](Percolator/Verify/PromiseVaultLp.lean#L237) | Model, under the `Env` rely |

The vault ledger `VaultStep` has no loss step: it covers deposits, withdrawals, queue operations and fee
sweeps. Trading losses lower NAV per share and are outside the no-dilution statement. The takeover theorem
proves the vault side only (a reduce-only vault, its pinned portfolio, ending at or below the 10% IM entry
cap). Whether the victim was liquidatable is checked by Core behind the CPI and is not restated. The compiled
vault share ledger is **not** shown to refine `VaultStep` (**G4**).

**[`PromiseInsuranceLp`](Percolator/Verify/PromiseInsuranceLp.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| Share conservation, no dilution | [`ins_lp_share_conservation`](Percolator/Verify/PromiseInsuranceLp.lean#L78) | Model over `InsPoolStep`, live traces only |
| The same on compiled traces | [`ins_lp_share_conservation_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L99) | Compiled via `CombinedInsTrace`; Core steps enter as `MktInsStepLaw` hypotheses (**G5**) |
| Over-fronted / wind-down deposit block | [`ins_blocks_overfronted_or_winddown_deposit`](Percolator/Verify/PromiseInsuranceLp.lean#L131) | Compiled: `handleDeposit` cannot succeed |
| Request locks the cap | [`ins_request_locks_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L143) | Compiled (backward) |
| Delayed withdraw pays at most the cap | [`ins_delayed_withdraw_pays_at_most_cap_compiled`](Percolator/Verify/PromiseInsuranceLp.lean#L174) | Compiled (backward), under layout and CPI-contract premises |
| Delayed exit game | [`ins_delayed_exit_request_cap_fair`](Percolator/Verify/PromiseInsuranceLp.lean#L222) | Model, under the `Env` rely |
| Fronting only moves value between `I` and `F` | [`ins_fronting_and_buffer_conserved`](Percolator/Verify/PromiseInsuranceLp.lean#L235) | Model |

A resolve-sweep writes the fronted receivable `F` off, which is why conservation is stated for live traces. A
fronting draw is not an admissible environment move of the exit game ([`ins_step_admissible`](Percolator/Verify/PromiseInsuranceLp.lean#L205)
requires `F` not to grow).

### 7.2 Governance, incentives, reward, oracles and matchers

[`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) and [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) are **bundles**. Each promise is one
theorem whose statement is the literal conjunction of Layer 0 theorems, so auditing a bundle means reading the
conjunct list in its docstring. Every conjunct that names a handler is a backward spec.

| Bundle | Where | Contents |
|---|---|---|
| [`gov_lock_vote_unlock_promise`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L148) | Governance | Lock, vote, unlock, close specs plus the escrow exit game [`gov_vote_then_full_exit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L88) |
| [`gov_vote_weight_and_veto_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L163) | Governance | Vote weight, strict majority, veto threshold |
| [`gov_record_lifecycle_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L175) | Governance | Record close cannot reopen a vote |
| [`inc_registry_claim_conserved`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L201) | Incentives | Issuance caps, receipts, timelocked governance application |
| [reward_module_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L53) | RewardModule | Init pins, bid cap, claim conservation, Token-2022 extension rejection |
| [oracle_adapter_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L76) | OracleAdapter | Core Op 4 authority and clamp, adapter pins and staleness |
| [ewma_oracle_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L95) | EwmaOracle | Step clamp, crank state step, after-hours band |
| [matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L116) | Matcher | Authority, quote bounds, discount arithmetic |
| [limit_matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L134) | LimitMatcher | Owner control, trigger direction, OCO cancel |
| [oracle_amm_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L158) | OracleAmmMatcher | Pins, quote bounds, 10% IM entry cap, fail-closed feed |

Scope notes that the bundles themselves state:

- **Governance unlock liveness is a model statement.** [`govExit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L38) is an exit
  game on the escrow ledger. The compiled `UnlockVoteCoins` spec is backward, so a compiled unlock-and-pay
  witness is not proved.
- **Incentives "conservation" is an issuance cap.** Rewards are minted against a schedule, not paid from a
  pre-funded pool.
- **OCO partner decrement is arithmetic only.** The LimitMatcher bundle includes the pure arithmetic of the
  partner sync. That a compiled fill performs exactly that decrement is **not** among the conjuncts (**G7**).
- **Core funding.** `core_op4_oracle_auth_and_clamp` bounds the mark move. A compiled bound on the funding
  rate against its cap is not in these bundles (**G8**).
- Witness: [`companion_kernels_witness`](Percolator/Verify/PromiseRewardAndOracles.lean#L177) evaluates the pure kernels on concrete values.

### 7.3 Six-program composition

[`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) defines one ledger [`Percolator6World`](Percolator/Verify/PromiseCrossProgram6.lean#L23) and six step relations.
The six modules are **Core, PercolatorVault, InsuranceModule, RewardModule, GovernanceModule, and
OracleAdapter together with the matchers** (one module). IncentivesModule is not one of the six.

| Result | Theorem | Kind |
|---|---|---|
| All 30 ordered pairs are rely-guarantee compatible | [`percolator6_pairwise_compatible`](Percolator/Verify/PromiseCrossProgram6.lean#L186) | Model |
| Global safety over any interleaving | [`percolator6_global_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L219) | Model, [`GlobalSafe`](Percolator/Verify/PromiseCrossProgram6.lean#L193) |
| No identity steps | [`percolator6_no_identity_step`](Percolator/Verify/PromiseCrossProgram6.lean#L237) | Model: every step of every module changes state |
| Ten-step trace through all six programs | [`percolator6_trace_witness`](Percolator/Verify/PromiseCrossProgram6.lean#L259) | Witness |
| Compiled lift | [`percolator6_compiled_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L226) | **Conditional** on six `RefinesStep` hypotheses |

`Percolator6World` is a ledger of 28 natural numbers. Each step is a hand-written balance delta with its guard.
**`percolator6_compiled_safety` needs one forward simulation `RefinesStep` per program, from the compiled
program to its model step. None of the six is discharged.** This is tracked as `#176` and is gap **G2**.

## 8. Known proof gaps

These are deferred to post-reduction gap work. None of them is hidden behind a passing build: each is either a
named hypothesis of a theorem above or a statement that does not exist.

| Id | Gap | Where it shows up |
|---|---|---|
| **G1** | **`WaveHandlers` is undischarged.** No file constructs the 21 `HandlerPres` obligations. | `typedChainTrace_*`, `certified_core_chain_step_preserves_globalInv`, `compiled_trace_backs_five_buckets`, `compiled_trace_abstract_solvency`, `compiled_trace_vault_no_delegate`, `two_dex_solvency_compose` |
| **G2** | **`RefinesStep` is undischarged.** Compiled `Core.dispatch` is not shown to refine `CoreStep`, and none of the six programs is shown to refine its `Percolator6World` step (`#176`). | `flat_exit_lifts_to_compiled`, `percolator6_compiled_safety` |
| **G3** | **No general forward-existence (liveness) theorems on compiled code.** What exists is local: helper kernels, CPI stages and concrete fixtures (§4.6). Exit, wind-down, liquidation, claim and LP-withdraw liveness are model statements. | Layers 2 and 3 exit games; the five companion `certified_<mod>_<op>_sound` leaves |
| **G4** | The compiled PercolatorVault share ledger is not shown to refine `VaultStep`, and the reducing-fill step of the LP exit game is assumed. | `vault_deposit_withdraw_no_dilution`, `vault_sovereign_exit_game` |
| **G5** | `MktInsStepLaw` (what a Core step may do to a market's insurance fields) is a hypothesis of each Core step in `CombinedInsTrace`. | `ins_lp_share_conservation_compiled` |
| **G6** | No concrete `CheckedArtifact`, `FullCursorReplayCertificate` or `FullReplayCertificate`, and no discharged `SourceCorrespondenceOn` or runtime obligations, for any of the 12 Percolator ELFs. Tracked by `#169`. | All 12 `TypedCertified*` leaves |
| **G7** | Compiled OCO partner decrement: the fill path is not shown to perform the partner sync. | `limit_matcher_user_promises` |
| **G8** | Compiled funding-cap bound for Core Op 4. | `oracle_adapter_clamp_promises` |
| **G9** | Deployed-byte identity and upgrade-authority freeze are operational checks. The loader rule is a model. | `frozen_upgrade_authority_preserved`, §5.1 |
| **G10** | `CoreWorld` abstracts prices, funding and PnL to value-conserving settlements and models pools globally. Price-dependent claims (margin adequacy, per-market pool isolation, PnL solvency) are not expressible in it. | All of §6.1 |

**Removed with the legacy stack and not re-proved.** The following results existed as byte-level proofs on
compiled code before the reduction. They are absent from this working tree and remain available in git history:

- construction of `WaveHandlers` for all 21 opcodes, and with it the unconditional compiled-trace conservation,
  authorization and frozen-rule theorems;
- genesis-based flat-cash exit, owner-scoped non-interference and multi-DEX exit on compiled traces;
- portfolio and market account sums from genesis;
- constructive wind-down sequences (single-leg, losing-leg, mixed, multi-market) and outage exit on compiled
  dispatch;
- constructive multi-leg liquidation, reduce-only matcher/Core execution and open-leg withdrawal witnesses;
- exact per-rule Core theorems (opening spread, fee and margin calculation, combined price/funding budget);
- linked Core CPI end-to-end witnesses for vault and insurance payments, the vault dispatch share-ledger traces,
  withdrawal-queue non-interference, dust settle and sovereign-exit compiled routes;
- RewardModule account-database traces and claim liveness;
- Token-2022 chain preservation, scoped history and thaw witnesses;
- governance escrow redemption and incentives notice composition files.

Earlier known boundaries still apply: there is no whole-trace PnL-solvency theorem, no chain-wide no-saturation
guarantee without raw-basis and keeper-rate hypotheses, and no general unwind progress without supplied
liquidity.

## 9. Trusted computing base

| Item | Status |
|---|---|
| Lean 4 kernel | Trusted. `v4.36.0`. |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only, checked transitively by the hygiene audit over the two prefixes `Percolator.Verify.` and `Percolator.Core.Kernels.Specs.` |
| `lean-svm` runtime model | Trusted at the pinned revision: `SvmState`, `SolanaM`, account serialization, `commitTx`, CPI model, SPL Token and Token-2022 rules, PDA derivation, `ProgramMachine`. |
| `lean-svm` compiler and `--certify` validators | Trusted to the extent described in §5.1. No Percolator artifact is instantiated in Lean. |
| `TypedWorld` fields | Assumptions: off-curve vault PDA, scoped seed uniqueness, signer policy. |
| Named hypotheses | `WaveHandlers`, `RefinesStep`, `MktInsStepLaw`, CPI contracts, the `Env` rely. See §8. |
| Hygiene audit | [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) also runs a **syntactic** heuristic for vacuous existentials. It is not a semantic non-vacuity proof. |
| Model adequacy | That `CoreWorld`, `Percolator6World`, `Lp`, `Trader` and `Escrow` describe the real protocol is a matter of human review. That is the point of keeping them short. |

## 10. Reproduce

```bash
# Proofs and the hygiene audit (axioms, sorry, theorem counts).
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Every module is imported, and the certified index matches the 12 leaves.
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py

# Documentation anchors, declaration labels and compiler pins.
python3 -B scripts/check_docs.py

# Compile and --certify the 13 ELFs, then run the LiteSVM suites and Rust tests.
./scripts/build-and-test.sh
```

The three Python checks read source text only. They do not run Lean, the compiler or any test.

import Percolator.Verify.PureTradeCore
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.PromiseCoreWorld
import Percolator.Verify.PromiseCoreConservation
import Percolator.Verify.PromiseCoreCustodyNi
import Percolator.Verify.PromiseCoreFlatExit
import Percolator.Verify.PromiseCoreOutageWindDown
import Percolator.Verify.PromiseCoreLiqAndAdl
import Percolator.Verify.PromiseCoreMultiDex
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.PromiseLpExitGame
import Percolator.Verify.PromiseVaultLp
import Percolator.Verify.PromiseInsuranceLp
import Percolator.Verify.PromiseGovernanceAndIncentives
import Percolator.Verify.PromiseRewardAndOracles
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.PromiseCoreBackwardSafety
import Percolator.Verify.PromiseCoreWindDownFwd
import Percolator.Verify.PromiseCertifiedForward
import Percolator.Verify.PromiseToken2022Trace
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseCompBackwardSafety
import Percolator.Verify.PromiseVaultWithdrawStack
import Percolator.Verify.PromiseGovIncRewardFwd
import Percolator.Verify.PromiseGovIncRewardFwdKit
import Percolator.Verify.PromiseCompanionFootprints
import Percolator.Verify.PromiseInsuranceTxSpecs
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.PromiseCoreMatcherFootprints
import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseDelayedExitFwdKit
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.Promise6ProgCompiledRefinement
import Percolator.Verify.Promise6ProgRg
import Percolator.Verify.PromiseCoreWaveHandlers
import Percolator.Verify.PromiseCoreWaveHandlersVault
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore
import Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
import Percolator.Verify.PromiseCoreWaveHandlersLiqFee
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreMktInsLaw

/-!
# Executive Audit Index — High-Level User Promises (`percolator-lean`)

Single-page entry point for auditing the `< 40K` LOC verification stack. Every user-level
protocol promise is covered by a cohesive `Promise*.lean` module built on top of
the Layer 0 compiled handler/kernel specs and Layer 1 certified-ELF bridges (`TypedCertified*`).

1. **Core Safety & Conservation** (`PromiseCoreWorld`, `PromiseCoreConservation`):
   5-bucket conservation, vault debit restriction, frozen rules and authorities, genesis solvency.
2. **Custody & Non-Interference** (`PromiseCoreCustodyNi`, `PromiseCoreFlatExit`):
   owner-scoped non-interference, owner-signature withdrawal, model flat-cash exit
   including during oracle outage, hostile sibling-market `lockedMm` isolation.
3. **Outage, Liquidation, Multi-DEX & Grounding** (`PromiseCoreOutageWindDown`,
   `PromiseCoreLiqAndAdl`, `PromiseCoreMultiDex`, `PromiseCoreCompiledBridge`):
   permissionless wind-down exit game, K=4 censorship window (`m ≤ 200` bps), compiled
   healthy-position liquidation immunity, waterfall conservation, multi-DEX parallel composition,
   loader freeze preservation, and `AbsRel` compiled-handler summaries.
4. **Vault & Insurance LP Promises** (`PromiseLpExitGame`, `PromiseVaultLp`, `PromiseInsuranceLp`):
   no-dilution share ledgers, 10%/20% hysteresis & dust-burn exit gate, compiled takeover guard,
   over-fronted/wind-down deposit block, delayed-exit request cap, and progress/value exit games.
5. **Companions & 6-Program Composition** (`PromiseGovernanceAndIncentives`,
   `PromiseRewardAndOracles`, `PromiseCrossProgram6`):
   governance lock/vote/unlock, incentives issuance caps, reward conservation & Token-2022 guard,
   oracle/EWMA clamps, matcher/OCO/AMM risk caps, and 6-program Rely-Guarantee global safety.
6. **Certified ELF Bridges** (`TypedCertifiedIndex`, `TypedCertifiedElfNonVacuity`):
   all 12 `--certify` ELF targets (`CheckedArtifact` + `FullCursorReplayCertificate` /
   `FullReplayCertificate`) with zero legacy byte-tower dependencies.
7. **Compiled `#200` / `#176` leaves** (partial: each file header lists what it does not prove):
   backward safety read from one successful run (`PromiseCoreBackwardSafety`, `PromiseCompBackwardSafety`
   with its stack kit `PromiseVaultWithdrawStack`), forward existence of Core Ops 14, 16 (only with
   `totalPosPnl ≠ 0`) and 19 and of the Governance `UnlockVoteCoins` exit (`PromiseCoreWindDownFwd`,
   `PromiseGovIncRewardFwd` with `PromiseGovIncRewardFwdKit`), handler-success lifts and `WaveHandlers`-free
   Core traces on a certified ELF (`PromiseCertifiedForward`), Token-2022 custody traces relative to
   `Token2022HandlerPres` (`PromiseToken2022Trace`), and the linked Core CPI run (`PromiseLinkedCoreCpi`).
8. **Serialized-transaction Insurance specs, `#201`** (`PromiseInsuranceTxSpecs`): no `accCallerWritable` premise.
9. **Core market-field frame, `#139` and `#178` / `#182`** (21 of 21 opcodes: Op 12 `Liquidate` in both modes for
   oracle fields, Mode 1 takeover `ix[1] = 1` for `cumBadDebtPaid` and `buffer`, retirement only when `ix[0] = 19`
   `CloseAccount`): the three `core_dispatch_*_21` headlines over `core_dispatch_market_fields_kept`
   (`PromiseCoreWaveHandlersLiq`), derived from the `WaveHandlers` step proofs of item 16. The kernel and prep-loop
   write walls and the matcher CPI stack frame those proofs use are in `PromiseCoreKernelFootprints` and
   `PromiseCoreMatcherFootprints`.
10. **Core kernel forward layer and `#199`**: success of the leg, reduce, spread and IM-gate kernels
    (`PromiseCoreKernelFwd`), and the `handleTrade` wire with the compiled mode-1 bilateral reduce-only close,
    partial or full on each side, off-mark included (`PromiseCoreTradeFwd`). An off-mark reduce whose payer keeps
    an open leg, ADL-reduced sides and unsettled legs are open.
11. **Insurance and buffer exit queue, `#200` G3**: InsuranceModule request, cancel, re-request and maturity for both
    pool kinds, on the shared kit (`PromiseDelayedExitFwdKit`, `PromiseInsBufDelayedExitFwd`). The delayed `Withdraw`
    step is open.
12. **Vault exit queue, `#200` G3**: PercolatorVault request with its exit-cap snapshot on an open portfolio (legs
    behind the `Fresh` scan premise, discharged for leg-free portfolios), maturity, cancel and re-request
    (`PromiseVaultDelayedExitFwd`). The delayed `WithdrawVault` step (Core CPI payout) is open.
13. **Companion footprints and CPI write wall, `#176`** (`PromiseCompanionFootprints`): `OwnData`/`HandlerFoot` kit
    over `TxCpiFrameAuto.ActFrame`, all six `LimitMatcher` and four `OracleAmmMatcher` opcodes, and `TxCpiWallAuto`'s
    `cpi_wall` / `cpi_wall_direct` for arbitrary CPI handlers (7 CPI companions have no dispatch footprint).
14. **Core leg cranks and flat withdraw, `#200` G3**: forward existence of Ops 10 (`RefreshLeg`, one-byte form),
    13 (`ClearDeadLeg`, zero open interest) and 17 (`ClaimResolved`, `posPnl < totalPosPnl`) with concrete
    witnesses (`PromiseCoreCranksFwd`), and of a flat Op 7 `WithdrawCollateral` on classic SPL Token
    (`PromiseCoreFlatWithdrawFwd`).
15. **Compiled rely-guarantee & 6-program refinement, `#176` / `#206` G2 / `#220` Stage 1** (`Promise6ProgRg`,
    `Promise6ProgCompiledRefinement`, `PromiseCrossProgram6`): both matchers are `AgaveExternalIxStep`s,
    `coreOpContract` / `CoreOpStep` provide explicit per-opcode auth (`SimpleAuth`, `VaultOpSpec` non-stutter on
    `isTrackedDex`, `TradeAuth`, `MatcherAuth`, `LiqMode1Auth`, `DmpAuth`) and opcode-indexed concrete `CoreStep`
    refinement (zero `coreRebalance`, zero `lowerVNav`, `s.vNav = 0` & `s.iReserved = 0`, `SweepTrace` for Op 16,
    residual-only `ClaimResolvedCoreStep` with `fromIns = 0` for Op 17, `CoreOpTrace (opDexOk ix o)` for Ops
    10/11/13/23 and mode-separated `CoreOpTrace (liqDexOk ix)` for Op 12), via `core_committed_opStep` and
    `core_compiled_refines_opStep` (with `core_compiled_refines_star`, `core_txTrace_refines_star`,
    `percolator6_compiled_trace_safe`, `percolator6_multiProg_*`), while `CoreRely` on the 5 CPI-bearing companions
    and linking `s.vNav`/`s.iReserved` remain `#220` Stage 2, while Op 7 (`100 → 60`) + `LimitMatcher` witness
    (`compiled_6prog_refinement_witness`) connects directly through `core_compiled_refines_opStep`.
    connects directly through `core_compiled_refines_opStep`.
16. **`WaveHandlers`, `#200` G1, and `MktInsStepLaw`/`MktBufStepLaw`, `#220` Stage 1** (all 21 `HandlerPres`, no
    hypothesis): commit kit and foreign-account frame (`PromiseCoreWaveHandlers`), `VaultOpsPres` and `VaultOpSpec`
    for ops 6, 7, 8, 9, 21, 24, 25 (`PromiseCoreWaveHandlersVault`), `SimpleOpsPres` and `SimpleAuth` for ops 0, 2,
    4, 5, 14, 16, 19, 22 (`PromiseCoreWaveHandlersSimple`), leg cranks 10, 13, 17 (`PromiseCoreWaveHandlersTrade`), op
    11 and `TradeAuth` on `TR` (`PromiseCoreWaveHandlersTradeCore`), op 23 and `MatcherAuth`
    (`PromiseCoreWaveHandlersTradeMatcher`), op 12 and `LiqMode1Auth` with `core_wave_handlers : WaveHandlers w`,
    `core_handler_kept`, and unconditional Core trace corollaries (`PromiseCoreWaveHandlersLiqFee`,
    `PromiseCoreWaveHandlersLiq`), plus both `MktInsStepLaw` and `MktBufStepLaw` for all 21 Core opcodes
    (`core_op_mktStepLaws`, `core_dispatch_mktInsStepLaw`, `core_dispatch_mktBufStepLaw`) and insurance and
    non-bad-debt buffer LP share conservation (`ins_lp_share_conservation_unconditional_core`,
    `buf_lp_share_conservation_noBadDebt_core` in `PromiseCoreMktInsLaw`).
-/

set_option autoImplicit false

namespace Percolator.Verify.PromiseMasterIndex

open Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCoreWorld
open Percolator.Verify.PromiseCoreFlatExit
open Percolator.Verify.PromiseCrossProgram6

/-- Master non-vacuity witness confirming Core outage exit, Vault LP ledger, and
    6-program Rely-Guarantee composition are all simultaneously inhabited. -/
theorem master_promise_layers_inhabited :
    (∃ w w' u m, CoreTrace GenesisCoreWorld w ∧
      (∃ mk, w.markets m = some mk ∧ ¬ w.Fresh mk) ∧
      FullExit u w w' ∧ w'.paidOut u = 100) ∧
    (∃ sₙ, Star (MultiModuleStep (percolator6 7 9 2000)) genesis sₙ ∧
      GlobalSafe 7 9 2000 sₙ ∧ sₙ.coreVault = 205 ∧ sₙ.vNav = 40 ∧
      sₙ.insurance = 75 ∧ sₙ.gEscrow = 10) ∧
    (AbstractWorld.AbstractTrace PromiseVaultLp.VaultStep
      ⟨1_000, 2_000, 0, 0⟩ ⟨1_200, 2_400, 500, 300⟩) :=
  ⟨by
      obtain ⟨w, w', h1, h2, h3, h4⟩ := outage_exit_witness
      exact ⟨w, w', _, _, h1, h2, h3, h4⟩,
    by
      obtain ⟨sₙ, hTr, hSafe, h1, _, h3, _, h5, _, _, _, _, h9, _, _⟩ := percolator6_trace_witness
      exact ⟨sₙ, hTr, hSafe, h1, h3, h5, h9⟩,
    PromiseVaultLp.vault_ledger_witness⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseMasterIndex."

end Percolator.Verify.PromiseMasterIndex

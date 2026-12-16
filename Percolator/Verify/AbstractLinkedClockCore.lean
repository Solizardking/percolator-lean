import Percolator.Verify.AbstractLinkedClockAuto
import Percolator.Core.Dispatch
import LeanSVM.Verify.Hygiene

/-!
`ClockReplaySafe` for the whole compiled Core dispatcher (Issue #176).

Every `SolanaM` kernel of `Percolator.Core.Kernels`, every recursive loop the 21 handlers reach, each of the
21 handlers and `Core.dispatch` itself replay under `ClockStateEq` (`cr_derive`, see
`AbstractLinkedClockAuto`). `linked_dispatch_replay` is the consequence used by the linked-CPI replays: a
successful run of the clock-carrying callee `coreDispatchClock c` on a marshaled callee state that is
`CoreVaultStateEq` to the top-level `serializeTx` state of a commit of `c` is matched by a successful
top-level `Core.dispatch` run on that state with the same final memory, for any Core opcode.
-/
namespace Percolator.Verify.AbstractLinkedClockCore

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedClockAuto

cr_derive LeanSVM.CPI.zeroWords LeanSVM.Token2022.scanExtensions
cr_derive Kernels.pubkeyIsZero Kernels.checkTokenProg Kernels.checkSysProg Kernels.checkDexVaultAndMint
  Kernels.loadOptU8 Kernels.loadOptU64 Kernels.checkFundingCfg Kernels.zeroWordsLoop Kernels.checkOracleFresh
  Kernels.sweepResolvedDust Kernels.findLegLoop Kernels.findEmptySlotLoop Kernels.mulDiv64CeilSat Kernels.effQtyCeil
  Kernels.legCloseCap Kernels.sideCloseCap Kernels.sideEffQty Kernels.computeMarginReq Kernels.computeMarginWithFloor
  Kernels.computeMarginWithAdlFloor Kernels.verifyLegFreshAgainstMkt Kernels.findMktInArrLoop
  Kernels.findMktInTrailLoop Kernels.verifyLegMktFresh Kernels.checkAllLegsFreshLoop Kernels.requirePortfolioIm
  Kernels.findOrAllocLegSlot
cr_derive Kernels.freeLegIfEmpty Kernels.checkAllLegsFlatLoop Kernels.deriveAdlU64 Kernels.closeSingleLegSide
  Kernels.proportionalRawRedU64 Kernels.postAdlRawAddU64 Kernels.proportionalOiForRawU64 Kernels.activeEffQty
  Kernels.legEffectiveQty Kernels.syncLegMargins Kernels.creditMarketFromLoser Kernels.realizeFrontedPnl
  Kernels.realizeWinnerPnl Kernels.writeOffShortfall Kernels.mulDiv64Sat Kernels.creditSatGain
  Kernels.updatePremiumEwma Kernels.settleFirewallLoss Kernels.settleAndRefreshLeg Kernels.applyExecSpread
  Kernels.creditTradeFee Kernels.creditLegRaw Kernels.debitLegRaw Kernels.sideCapAndRedU64 Kernels.bilateralReduceCore
  Kernels.tradeCore Kernels.legCloseCapU64 Kernels.tradeNettedCore
cr_derive TradeAndLiqOps.checkDistinctMarketIdLoop TradeAndLiqOps.prepMatcherOffersLoop
  TradeAndLiqOps.settleMatcherOffersLoop TradeAndLiqOps.cpiCallMatcher TradeAndLiqOps.validateMatcherHeader
  TradeAndLiqOps.validateMatcherLeg
cr_derive SimpleOps.handleInitDex
cr_derive SimpleOps.handleCreateMarket
cr_derive SimpleOps.handleUpdateOracle
cr_derive SimpleOps.handleInitPortfolio
cr_derive VaultOps.handleDepositCollateral
cr_derive VaultOps.handleWithdrawCollateral
cr_derive VaultOps.handleDepositInsurance
cr_derive VaultOps.handleWithdrawInsurance
cr_derive TradeAndLiqOps.handleRefreshLeg
cr_derive TradeAndLiqOps.handleTrade
cr_derive TradeAndLiqOps.handleLiquidate
cr_derive TradeAndLiqOps.handleClearDeadLeg
cr_derive SimpleOps.handleStartWindDown
cr_derive SimpleOps.handleResolveMarket
cr_derive TradeAndLiqOps.handleClaimResolved
cr_derive SimpleOps.handleCloseAccount
cr_derive VaultOps.handleClaimReward
cr_derive SimpleOps.handleSetPortfolioMatcher
cr_derive TradeAndLiqOps.handleTradeWithMatcher
cr_derive VaultOps.handleDepositBuffer
cr_derive VaultOps.handleWithdrawBuffer
cr_derive Core.dispatch

/-- **Linked Core Dispatch Replay (all 21 opcodes)**: a successful clock-carrying callee run on a marshaled
    state `cs` that is `CoreVaultStateEq` to the top-level `serializeTx` state of a commit of `c` gives a
    successful top-level `Core.dispatch` run on that state, ending in the same memory. -/
theorem linked_dispatch_replay {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {sMid cs cs' : SvmState}
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {cpiIx : ByteArray} {coreId : Pubkey}
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId))
    (hRun : coreDispatchClock c ACC_MEM_LO cs = .ok () cs') :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) =
        .ok () t ∧ cs'.mem = t.mem :=
  clock_replay (cr_dispatch ACC_MEM_LO) hEq hRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedClockCore."
end Percolator.Verify.AbstractLinkedClockCore

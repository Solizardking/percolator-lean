import Percolator.Verify.AbstractOp23SettledOracleAmmDispatch

/-!
Named corollaries of `dispatch_oracleAmm_reducing_settled_exists` for **closing a Short**
(taker buys to close Short) at Op 23 / `Core.dispatch` / `Core.entrypoint` WITHOUT
`entryK = kSide` or `posPnl = 0` assumptions (covering arbitrary unsettled gains/losses),
returning exact `SettledTradeOutcome` (including exact `PortfolioHeader.capital` and `posPnl`
deltas for BOTH portfolios):
1. `dispatch_oracleAmm_close_short_mode1_settled_exists` (`mode = 1`, `tradeCore`)
2. `dispatch_oracleAmm_close_short_mode4_settled_exists` (`mode = 4`, `tradeNettedCore`)
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledCloseShortCor

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledOracleAmmHyps

/-- **Close Short, Mode 1 (`tradeCore`), Arbitrary Unsettled PnL**:
    Taker buys to close a Short leg (`q.mode = 1`, `q.takerIsLong = 0`), executing compiled
    `OracleAmmMatcher`, real `sysInvokeSignedC`, `tradeCore f.dData mCore f.lpData f.takerData`,
    `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`, returning exact
    `SettledTradeOutcome` (including exact capital/`posPnl`/spread deltas for BOTH portfolios). -/
close_cor_settled_theorem dispatch_oracleAmm_close_short_mode1_settled_exists 1 0
  f.lpData f.takerData (tradeCore f.dData mCore f.lpData f.takerData)

/-- **Close Short, Mode 4 (`tradeNettedCore`), Arbitrary Unsettled PnL**:
    Taker buys to close a Short leg (`q.mode = 4`, `q.takerIsLong = 1`), executing compiled
    `OracleAmmMatcher`, real `sysInvokeSignedC`, `tradeNettedCore f.dData mCore f.takerData f.lpData`,
    `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`, returning exact
    `SettledTradeOutcome` (including exact capital/`posPnl`/spread deltas for BOTH portfolios). -/
close_cor_settled_theorem dispatch_oracleAmm_close_short_mode4_settled_exists 4 1
  f.lpData f.takerData (tradeNettedCore f.dData mCore f.takerData f.lpData)

end Percolator.Verify.AbstractOp23SettledCloseShortCor

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledCloseShortCor."

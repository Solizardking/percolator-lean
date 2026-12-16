import Percolator.Verify.AbstractResolveDebtNetted
import Percolator.Verify.AbstractResolveDebtTradeOpen
import Percolator.Verify.AbstractResolveDebtTradeClose
import LeanSVM.Verify.Hygiene
/-!
# Hypothesis-free debt steps of `tradeCore`, `tradeNettedCore` and the trade dispatch (Issue #171)

Instantiates the parametric theorems of `AbstractResolveDebtNetted` with the mode-0 and mode-1 debt
steps derived from their own factorizations (`AbstractResolveDebtTradeOpen.mode0_debt`,
`AbstractResolveDebtTradeClose.mode1_debt`). The three statements are those of the legacy
`tradeCore_debt`, `tradeNettedCore_debt` and `trade_dispatch_debt`.
-/
namespace Percolator.Verify.AbstractResolveDebtNettedTop
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition LeanSVM.Verify.MathSpecs AbstractTradeWire3
open Percolator.Core.Kernels hiding getClockSlot
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeCoreA AbstractResolveDebtNetted

/-- The mode-0 debt step, from the open-trade factorization. -/
theorem mode0 : ModeDebt 0 := fun qf ctx room hm hk hr h =>
  AbstractResolveDebtTradeOpen.mode0_debt qf ctx room hm hk hr h

/-- The mode-1 debt step, from the close-trade factorization. -/
theorem mode1 : ModeDebt 1 := fun qf ctx room hm hk hr h =>
  AbstractResolveDebtTradeClose.mode1_debt qf ctx room hm hk hr h

/-- `tradeCore` is a trade debt step in every mode (statement of the legacy `tradeCore_debt`). -/
theorem tradeCore_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t :=
  AbstractResolveDebtNetted.tradeCore_debt mode0 mode1 qf ctx room hKeyPtr hKeyRd h

/-- `tradeNettedCore` is a trade debt step (statement of the legacy `tradeNettedCore_debt`). -/
theorem tradeNettedCore_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pB pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pB pS) (ctx : MktKeyCtx pid c mk d m pB pS mktKey)
    (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeNettedCore d m pB pS args s = .ok () t) :
    StackStep s t 3368 ∧ TradeDebtStep pid c mk m pB pS s t :=
  AbstractResolveDebtNetted.tradeNettedCore_debt mode0 mode1 qf ctx room hKeyPtr hKeyRd h

/-- The trade dispatch is a trade debt step (statement of the legacy `trade_dispatch_debt`). -/
theorem trade_dispatch_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (ctx : MktKeyCtx pid c mk d m pL pS mktKey) (room : StackRoom s 5600)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () t) :
    TradeDebtStep pid c mk m pL pS s t :=
  AbstractResolveDebtNetted.trade_dispatch_debt mode0 mode1 tl qf ctx room hKeyPtr hKeyRd run

end Percolator.Verify.AbstractResolveDebtNettedTop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtNettedTop."

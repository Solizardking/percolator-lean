import Percolator.Verify.AbstractMarketSumsTransport
import Percolator.Verify.AbstractExactCoreSpecSettleRel
import Percolator.Verify.AbstractCoreRelWireTrace
/-! `msLaw`: the market-credit measure is a `SumLaw`, so `MarketSums` inherits the `AbstractCoreRelWire` wiring. -/
namespace Percolator.Verify.AbstractMarketSumsT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame AbstractMarketSumsTransport
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
open AbstractCoreRelWireBase AbstractCoreRelWireLaw
theorem claim_tail_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : Delta ms s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have next := sweep_delta pf h
    rw [hd, hm, c.rd, c.rm] at next
    exact next
local macro "ms_alg" : tactic => `(tactic| (
  intro D M a
  intros
  have vbLt := D.vaultBalance.toNat_lt
  simp only [DexBucketsConserved, ms, dexMarketCredit, mc, UInt64.toNat_add, UInt64.toNat_sub] at *
  omega))
/-- The market-credit measure satisfies every obligation of the relational keystone. -/
theorem msLaw : SumLaw ms where
  create := create_zero
  closed := mc_closeZero
  oracle := fun r => by
    have e := congrArg mc r.2.2.2.2.2.2.2.2.2.2
    exact e
  status := fun _ _ => rfl
  resolve := fun _ => rfl
  book := fun _ _ _ _ _ _ _ _ => rfl
  capital := fun _ _ _ => rfl
  ids := fun _ _ _ => rfl
  premium := fun _ _ => rfl
  tradeFee := by ms_alg
  depIns := by ms_alg
  wdIns := by ms_alg
  depBuf := by ms_alg
  wdBuf := by ms_alg
  reward := by ms_alg
  sweep := fun pf h => sweep_delta pf h
  settle := fun pf hi room h => AbstractExactCoreSpecSettleRel.settleAndRefreshLeg_credit_states pf hi _ _ room h
  claim := fun pf hi pay pp h => claim_tail_mktDelta pf hi pay pp h
end Percolator.Verify.AbstractMarketSumsT1
namespace Percolator.Verify.AbstractMarketSumsT2
export TypedCoreLiveOpsDischarge.FinancialLiquidation (adl_step prop_step)
end Percolator.Verify.AbstractMarketSumsT2
namespace Percolator.Verify.AbstractMarketSumsT3Rules
export TypedCoreLiveOpsDischarge.FinancialTrade (oracle_rule oracle_ite postAdl_rule marginReq_rule sideCap_rule)
export AbstractCoreRelWireRules (rule_of pfl_wall findLeg_rule)
export Percolator.Verify.AbstractCoreSpecDefs (step_clock)
end Percolator.Verify.AbstractMarketSumsT3Rules
namespace Percolator.Verify.AbstractMarketSumsT3Core
export TypedCoreLiveOpsDischarge.FinancialTrade (legCap_rule)
end Percolator.Verify.AbstractMarketSumsT3Core
namespace Percolator.Verify.AbstractMarketSumsT3
export TypedCoreLiveOpsDischarge.FinancialTrade (owned_valid owned_quad)
end Percolator.Verify.AbstractMarketSumsT3
namespace Percolator.Verify.AbstractMarketSumsT4
export TypedCoreLiveOpsDischarge.FinancialTrade (qf_cond op23_setup')
export AbstractCoreRelWireT4Loop (prepLink)
export AbstractCoreRelWireT4Commit (mkt_post sumListMap_eq_of_zero_off sumListMap_map')
end Percolator.Verify.AbstractMarketSumsT4
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsT1."

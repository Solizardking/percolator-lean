import Percolator.Verify.AbstractExactCoreSpecLiquidate
import Percolator.Verify.AbstractExactCoreSpecLiquidateFeePrep
import LeanSVM.Verify.Hygiene
/-!
# Liquidation prefix split for the debt tower, from the keystone (Op 12) (Issue #171)

`liq_prefix_debt` has the same statement as the legacy `AbstractResolveDebtT2C.liq_prefix_debt`, but
it does not step `handleLiquidate`: it projects the one-time factorization `LiqSplit`
(`handleLiquidate_split`) and the exact fee computation spec (`liqFeePrep_exact`) onto the legacy
`LiqPrefix` bundle plus the five decoded-value facts the debt proof needs.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqPrefix
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedLiqPhases AbstractLiqMode1Base AbstractLiqMode1HeadlineA TypedLiqMeta
open AbstractExactCoreSpecLiquidate AbstractExactCoreSpecLiquidateFeePrep

/-- A `LiqSplit` yields the legacy `LiqPrefix` bundle (stack, invariant-keeping and fee facts)
    without re-running the handler. -/
theorem liqPrefix_of_split {input : Ptr} {s sPost : SvmState}
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {mode side : UInt8} {n reqQty rawB slotIdx curSlot mid shortfall freshCtx liqFee : UInt64}
    {sIn sSettle sFresh sFeeIn sFee : SvmState}
    (pf : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (r : LiqSplit input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
      curSlot mid shortfall freshCtx liqFee sIn sSettle sFresh sFeeIn sFee) :
    LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
      curSlot mid shortfall freshCtx sIn sSettle sFresh := by
  have keep := (settle_keeps pf r.hi curSlot (mode == 0) (r.roomIn.mono (by omega)) r.settle).1
  have fp := liqFeePrep_exact mkt _ _ _ _ _ _ _ _ _ (r.roomFresh.mono (by omega)) pf.vm r.prep
  exact ⟨r.unpack, r.num, r.dmp, r.mktDex, r.pflDex, r.vaultMint, r.tokNe, r.modeLe, r.hi, r.sideNe, r.rawPos,
    r.slotEq, r.clockStk, r.find, r.settle, r.freshStk, r.steps,
    (LiqKeeps.of_stk pf r.clockStk).trans (keep.trans (LiqKeeps.of_stk pf r.freshStk)),
    liqFee, sFeeIn, sFee, fp.step, r.metaFresh.trans fp.quiet, fp.bound, fp.modeOk, r.feeRun, r.tail⟩

/-- Extended prefix split of `handleLiquidate` retaining `mode`, `mid`, `side`, `rawB`, and
    `Leg.require_market` (statement identical to the legacy theorem, derived from the keystone). -/
theorem liq_prefix_debt {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
      mid = (Market.read sIn mkt.dataPtr).marketId ∧
      Leg.require_market (legPtrAt victim.dataPtr slotIdx) mkt.keyPtr PErr.marketMismatch sIn = .ok () sIn ∧
      side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side ∧
      rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, liqFee, sIn, sSettle, sFresh, sFeeIn, sFee, r⟩ :=
    handleLiquidate_split hSp hPF h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid r.unpack r.dmp r.mktDex r.pflDex
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, liqPrefix_of_split pf r, r.modeLoad, r.midEq,
    r.legMarket, r.sideEq, r.rawEq⟩

end Percolator.Verify.AbstractResolveDebtLiqPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqPrefix."

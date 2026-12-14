import Percolator.Verify.TypedOp23LpGrowDispatch
import Percolator.Verify.TypedOp23SettledOracleAmmDispatch

/-!
Two-transaction compiled LP-flip building blocks (Issue #157 Astra P0 #1 & P0 #2):
1. `dispatch_oracleAmm_reducing_mode1_entry_exists`: Tx 1 (`mode = 1` reducing close to flat)
   through FULL compiled `OracleAmmMatcher.entrypoint`, `sysInvokeSignedC`, `validateMatcherHeader`,
   `matcherBackSetup`, `validateMatcherLeg`, `matcherOfferWrite`, `dispatchOfferCore`,
   `handleTradeWithMatcher`, `Core.dispatch`, and `Core.entrypoint`.
2. `SameAccounts`: exact byte-level / struct-level account-state link from Tx 1's post-state
   `sMid` to Tx 2's pre-state `s2Pre` (same Dex, Market, Taker, LP, and all 8 leg slots).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowTwoTxLink

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.CPI
open Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedLiqMode1Exists (Below)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23OracleAmmDispatch
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedOp23SettledOracleAmmDispatch

/-- Account-state link between Tx 1's post-state `sMid` and Tx 2's pre-state `s2Pre`:
    every Core account (Dex, Market, Taker Portfolio, LP Portfolio, and all 8 leg slots of both
    portfolios) carries over verbatim from `sMid` to `s2Pre`. -/
def SameAccounts (sMid s2Pre : SvmState) (dData mCore takerData lpData : Ptr) : Prop :=
  Dex.read s2Pre dData = Dex.read sMid dData ∧
  Market.read s2Pre mCore = Market.read sMid mCore ∧
  PortfolioHeader.read s2Pre takerData = PortfolioHeader.read sMid takerData ∧
  PortfolioHeader.read s2Pre lpData = PortfolioHeader.read sMid lpData ∧
  (∀ j : UInt64, j.toNat < 8 →
    Leg.read s2Pre (legPtrAt takerData j) = Leg.read sMid (legPtrAt takerData j) ∧
    Leg.read s2Pre (legPtrAt lpData j) = Leg.read sMid (legPtrAt lpData j))

/-- Full compiled `OracleAmmMatcher.entrypoint` + `Core.dispatch` / `Core.entrypoint` for Tx 1
    (`mode = 1` inventory-reducing close, returning exact `SettledTradeOutcome` and sibling-leg
    preservation on `sMid`). -/
theorem dispatch_oracleAmm_reducing_mode1_entry_exists
    {input ammInput ammCtx : Ptr} {s sM sC sAmm0 tAmm : SvmState} {f : MatcherFront}
    {mCore : Ptr} {px fq : UInt64} {side : UInt8}
    (front : matcherFront input s = .ok f sM)
    (ammEntry : OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm))
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (retAgree : sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (ammCtx + AmmOff.magic) ∧
      sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (ammCtx + AmmOff.status) ∧
      sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (ammCtx + AmmOff.seq) ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (ammHdr : tAmm.readU32 (ammCtx + AmmOff.magic) = MAGIC_MRET ∧
      tAmm.readU32 (ammCtx + AmmOff.status) = 0 ∧
      tAmm.readU64 (ammCtx + AmmOff.seq) = f.reqSeq ∧
      tAmm.readU64 (ammCtx + AmmOff.quotesBase) = px ∧
      tAmm.readU64 (ammCtx + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hCtxSpan : SpanValid f.mcData AmmOff.size)
    (hMode : tail.offer.mode = 1) (hSide : tail.offer.takerIsLong = side)
    (hMkt : AccountView.dataPtr tail.offer.mkt = mCore)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 side)
    (H : SettledMultiHyps 752 1 f.dData mCore
      (offerLongPfl f.takerData f.lpData 1 side) (offerShortPfl f.takerData f.lpData 1 side)
      tail.offer.argsBuf tail.sCore)
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let pL := offerLongPfl f.takerData f.lpData 1 side
    let pS := offerShortPfl f.takerData f.lpData 1 side
    ∃ sMid : SvmState,
      OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm) ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      handleTradeWithMatcher input s = .ok () sMid ∧
      Core.dispatch input s = .ok () sMid ∧
      Core.entrypoint input s = (0, sMid) ∧
      dispatchOfferCore f.dData mCore f.takerData f.lpData tail.offer.argsBuf 1 side tail.sCore = .ok () sMid ∧
      SettledTradeOutcome f.dData mCore pL pS H.qty H.execPrice tail.sCore.slot
        H.D H.M H.HL H.HS H.LL H.LS H.slotL H.slotS sMid ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read sMid (legPtrAt pL j) = Leg.read tail.sCore (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read sMid (legPtrAt pS j) = Leg.read tail.sCore (legPtrAt pS j)) := by
  have hdr := validateMatcherHeader_of_oracleAmm (retAgree.1.trans ammHdr.1)
    (retAgree.2.1.trans ammHdr.2.1) (retAgree.2.2.1.trans ammHdr.2.2.1)
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 = f.mcData + AmmOff.quotesBase := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 = f.mcData + 16
      simp
    rw [h0, rd64 tail.frame hCtxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact retAgree.2.2.2.1
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 + 8 = f.mcData + (AmmOff.quotesBase + 8) := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 + 8 = f.mcData + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc]
    rw [h0, rd64 tail.frame hCtxSpan (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact retAgree.2.2.2.2
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (pxLoop.symm ▸ ⟨hQuoteOk.1, hQuoteOk.2.1⟩) (fqLoop.symm ▸ ⟨hQuoteOk.2.2.1, hQuoteOk.2.2.2.1⟩)
      (pxLoop.symm ▸ hMode.symm ▸ hSide.symm ▸ hQuoteOk.2.2.2.2)
    simpa only [pxLoop, fqLoop] using hG
  have qfM : QuadFrame f.dData mCore (offerLongPfl f.takerData f.lpData 1 side)
      (offerShortPfl f.takerData f.lpData 1 side) := by
    rw [← hMkt, ← hMode, ← hSide]
    exact tail.quad
  obtain ⟨sMid, hCore, _, hBel, _, _, hOut, hSibL, hSibS⟩ :=
    dispatchOfferCore_settled_exists (Or.inl rfl) qfM H
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hBelOffer : Below tail.sCore sMid
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)
        (offerShortPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)) := by
    rw [hMkt, hMode, hSide]
    exact hBel
  have hKDone : sMid.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBelOffer).trans hKLoop
  have hDone : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 1 sMid = .ok () sMid :=
    settleMatcherOffersLoop_done (k := 1) hKDone
  have hCoreOffer : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong
      tail.sCore = .ok () sMid := by
    rw [hMkt, hMode, hSide]
    exact hCore
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop = .ok () sMid :=
    settleMatcherOffersLoop_step (i := 0)
      (by
        rw [tail.count]
        decide)
      (by
        rw [tail.count]
        decide)
      tail.read (Or.inl hMode) hLeg tail.write hCoreOffer hDone
  have hHandler : handleTradeWithMatcher input s = .ok () sMid := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () sMid := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  exact ⟨sMid, ammEntry, syscall, hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp,
    hCore, hOut, hSibL, hSibS⟩

end Percolator.Verify.TypedOp23LpGrowTwoTxLink

#print axioms Percolator.Verify.TypedOp23LpGrowTwoTxLink.dispatch_oracleAmm_reducing_mode1_entry_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowTwoTxLink."

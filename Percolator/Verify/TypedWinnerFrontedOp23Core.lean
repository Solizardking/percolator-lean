import Percolator.Verify.TypedWinnerFrontedOp23Helpers
import LeanSVM.Verify.Hygiene

/-!
Abstract `SvmState`-level Op 23 (`handleTradeWithMatcher` + `OracleAmmMatcher` CPI) dispatch and
`QuadWall` frame theorem, plus `TxSlotBundle` pointer/opcode extraction lemmas for Issue #162.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedOp23Core

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchDispatch Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23OracleAmmDispatch Percolator.Verify.TypedOp23SettledDeltas
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.TypedWinnerFrontedOp23Helpers

theorem bundle_ix0_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 23) :
    (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 23 := by
  have h0 : (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 23 :=
    (serializeTxWithCpi_readU8 c metas sg ix pid hCpi _).trans
      ((ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid b.hB 0 hLen).trans hOp)
  rwa [u64_add_0] at h0

theorem front_ptrs_of_bundle {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {f : MatcherFront} {sM : SvmState}
    (b : TxSlotBundle c metas sg ix pid 8) (hLen : 6 ≤ metas.length)
    (front : matcherFront ACC_MEM_LO (b.sPreCpi hCpi) = .ok f sM) :
    f.dData = b.dataPtr 0 ∧ f.takerData = b.dataPtr 1 ∧ f.lpData = b.dataPtr 3 ∧
    f.mcData = b.dataPtr 5 ∧ MemStackOr (b.sPreCpi hCpi) sM (fun _ => False) := by
  obtain ⟨_, _, _, _, hFd, hFt, hFlp, hFmc, _, _, _, hMem, _⟩ := matcherFront_wire b.hB hLen front
  exact ⟨hFd, hFt, hFlp, hFmc, fun x hx => hMem x (Nat.le_of_not_lt (not_or.mp hx).1)⟩

/-- Abstract `SvmState`-level Op 23 dispatch + `QuadWall` frame (keeps `s` opaque to avoid `whnf`
    on `serializeTxWithCpi`). -/
theorem op23_dispatch_abstract {input ammCtx : Ptr} {s sM sC tAmm : SvmState}
    {f : MatcherFront} {px fq : UInt64} {n : UInt64} {acc : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCtxSpan : SpanValid f.mcData AmmOff.size)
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
    (hMode : tail.offer.mode = 1) (hSide : tail.offer.takerIsLong = 1)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 1)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore)
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    ∃ t1 : SvmState,
      handleTradeWithMatcher input s = .ok () t1 ∧
      Core.dispatch input s = .ok () t1 ∧
      Core.entrypoint input s = (0, t1) ∧
      MemStackOr tail.sLoop tail.sCore (fun _ => False) ∧
      MemStackOr tail.sCore t1 (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData) ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData
        H.qty H.execPrice tail.sCore.slot H.D H.M H.HL H.HS H.LL H.LS H.slotL H.slotS t1 ∧
      H.qty = fq ∧ H.execPrice = px ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read t1 (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) := by
  have hHdr := validateMatcherHeader_of_oracleAmm
    (retAgree.1.trans ammHdr.1) (retAgree.2.1.trans ammHdr.2.1) (retAgree.2.2.1.trans ammHdr.2.2.1)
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
  have hBuys : offerTakerBuys 1 1 = false := rfl
  have qfM : QuadFrame f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 1) (offerShortPfl f.takerData f.lpData 1 1) := by
    have hq := tail.quad
    rw [hMode, hSide] at hq
    exact hq
  obtain ⟨t1, hCore, hCoreMem, hBel, _, _, hOut, hSibL, _⟩ :=
    dispatchOfferCore_settled_exists (Or.inl rfl) qfM H
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hBelOffer : TypedLiqMode1Exists.Below tail.sCore t1
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)
        (offerShortPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)) := by
    rw [hMode, hSide]
    exact hBel
  have hKDone : t1.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBelOffer).trans hKLoop
  have hCoreOffer : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong
      tail.sCore = .ok () t1 := by
    rw [hMode, hSide]
    exact hCore
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop = .ok () t1 :=
    settleMatcherOffersLoop_step (i := 0) (tail.count.symm ▸ by decide) (tail.count.symm ▸ by decide)
      tail.read tail.modeOk hLeg tail.write hCoreOffer (settleMatcherOffersLoop_done (k := 1) hKDone)
  have hHandler : handleTradeWithMatcher input s = .ok () t1 := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hHdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () t1 := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hWrFacts := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail.argsBound (Nat.le_trans tail.ctxAbove (by
      have := tail.ctxHi
      omega))) (Nat.le_refl _) tail.write
  have hWrMem : MemStackOr tail.sLoop tail.sCore (fun _ => False) := fun x hx =>
    hWrFacts.1 x (fun h => h.elim (fun hlt => (not_or.mp hx).1 hlt) False.elim)
  have hQtyEq : H.qty = fq := H.argsRead.2.2.1.symm.trans hWrFacts.2.2.2.2.2.2.1
  have hPxEq : H.execPrice = px := H.argsRead.2.2.2.1.symm.trans hWrFacts.2.2.2.2.2.2.2.1
  simp only [offerLongPfl, offerShortPfl, hBuys, Bool.false_eq_true, ↓reduceIte] at hCoreMem hOut hSibL
  exact ⟨t1, hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp, hWrMem, hCoreMem, hOut, hQtyEq, hPxEq, hSibL⟩

#print axioms op23_dispatch_abstract
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedOp23Core."

end Percolator.Verify.TypedWinnerFrontedOp23Core

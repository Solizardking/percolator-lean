import Percolator.Verify.TypedWinnerFrontedOp23Core
import Percolator.Verify.TypedWinnerFrontedSetup
import LeanSVM.Verify.Hygiene

/-!
Abstract `SvmState`-level Op 23 (`handleTradeWithMatcher` + `OracleAmmMatcher` CPI) dispatch
for `mode = 1` and BOTH taker directions (`takerIsLong = 1` closing Long, `takerIsLong = 0`
closing Short), plus post-trade taker/LP projections and short-header metadata preservation
(Issue #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core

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
open Percolator.Verify.TypedOp23OracleAmmDispatch Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.TypedOp23SettledDeltas Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledHyps Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23Core
open Percolator.Verify.TypedWinnerFrontedSetup

/-- Taker's post-trade `PortfolioHeader` for `mode = 1`, supporting both `takerIsLong = 1` and `0`. -/
def postTradeTakerHdr (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) (takerIsLong : UInt8) : PortfolioHeader :=
  if takerIsLong = 1 then postTradeHdrL M HL HS LL LS fq px curSlot
  else postTradeHdrS M HL HS LL LS fq px curSlot

/-- LP's post-trade `PortfolioHeader` for `mode = 1`, supporting both `takerIsLong = 1` and `0`. -/
def postTradeLpHdr (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) (takerIsLong : UInt8) : PortfolioHeader :=
  if takerIsLong = 1 then postTradeHdrS M HL HS LL LS fq px curSlot
  else postTradeHdrL M HL HS LL LS fq px curSlot

/-- Taker's post-trade `Leg` for `mode = 1`, supporting both `takerIsLong = 1` and `0`. -/
def postTradeTakerLeg (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq curSlot : UInt64) (takerIsLong : UInt8) : Leg :=
  if takerIsLong = 1 then postTradeLegL M HL HS LL LS fq curSlot
  else postTradeLegS M HL HS LL LS fq curSlot

/-- Metadata preservation for `postTradeHdrS` (short side). -/
theorem postTradeHdrS_meta_eq (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) :
    let H1 := postTradeHdrS M HL HS LL LS fq px curSlot
    H1.magic = HS.magic ∧ H1.dex = HS.dex ∧ H1.owner = HS.owner := by
  have hRealH (H' : PortfolioHeader) (M' : Market) (pp : UInt64) :
      let rh := TypedOp23SettledMath.realizeH H' M' pp
      rh.magic = H'.magic ∧ rh.dex = H'.dex ∧ rh.owner = H'.owner := by
    unfold TypedOp23SettledMath.realizeH
    refine ⟨?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have hRedH (H' : PortfolioHeader) (L' : Leg) (M' : Market) (red : UInt64) :
      (applySpreadToShortHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).magic = H'.magic ∧
      (applySpreadToShortHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).dex = H'.dex ∧
      (applySpreadToShortHdr (reducedHdrAdl H' L' M' red) fq px M.markPrice).owner = H'.owner := by
    unfold applySpreadToShortHdr reducedHdrAdl
    refine ⟨?_, ?_, ?_⟩
    all_goals repeat (first | rfl | split)
  have rH := hRedH (settleFullH (settleFullM M HL LL) HS LS)
    (settleFullL (settleFullM M HL LL) HS LS curSlot)
    (postTradeMkt M HL HS LL LS fq) (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)
  have sH := hRealH (settleMidH HS LS (settleFullM M HL LL))
    (settleMidM (settleFullM M HL LL) HS LS) (settleMidPnl LS (settleFullM M HL LL))
  exact ⟨rH.1.trans sH.1, rH.2.1.trans sH.2.1, rH.2.2.trans sH.2.2⟩

/-- Symmetry of `QuadWall` in its two portfolio pointers. -/
private theorem quadWall_swap {d m p1 p2 x : Ptr} (h : QuadWall d m p1 p2 x) :
    QuadWall d m p2 p1 x := by
  rcases h with hD | hM | h1 | h2
  · exact Or.inl hD
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr (Or.inr h1))
  · exact Or.inr (Or.inr (Or.inl h2))

/-- Abstract `SvmState`-level Op 23 dispatch for `mode = 1` and BOTH taker directions
    (`takerIsLong = 1` closing Long, `takerIsLong = 0` closing Short). -/
theorem op23_dispatch_both_sides {input : Ptr} {s sM sC : SvmState}
    {f : MatcherFront} {px fq : UInt64} {n : UInt64} {acc : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCtxSpan : SpanValid f.mcData AmmOff.size)
    (mcRet : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hMode : tail.offer.mode = 1)
    (hSide : tail.offer.takerIsLong = 1 ∨ tail.offer.takerIsLong = 0)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 tail.offer.takerIsLong)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      tail.offer.argsBuf tail.sCore)
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let side := tail.offer.takerIsLong
    let slotT := if side = 1 then H.slotL else H.slotS
    ∃ t1 : SvmState,
      handleTradeWithMatcher input s = .ok () t1 ∧
      Core.dispatch input s = .ok () t1 ∧
      Core.entrypoint input s = (0, t1) ∧
      MemStackOr tail.sLoop tail.sCore (fun _ => False) ∧
      MemStackOr tail.sCore t1 (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData) ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData 1 side) (offerShortPfl f.takerData f.lpData 1 side)
        H.qty H.execPrice tail.sCore.slot H.D H.M H.HL H.HS H.LL H.LS H.slotL H.slotS t1 ∧
      H.qty = fq ∧ H.execPrice = px ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotT →
        Leg.read t1 (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) := by
  have hHdr := validateMatcherHeader_of_oracleAmm mcRet.1 mcRet.2.1 mcRet.2.2.1
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 = f.mcData + AmmOff.quotesBase := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 = f.mcData + 16
      simp
    rw [h0, rd64 tail.frame hCtxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact mcRet.2.2.2.1
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    have h0 : tail.offer.mcData + 16 + 0 * 16 + 8 = f.mcData + (AmmOff.quotesBase + 8) := by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 + 8 = f.mcData + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc]
    rw [h0, rd64 tail.frame hCtxSpan (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact mcRet.2.2.2.2
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (pxLoop.symm ▸ ⟨hQuoteOk.1, hQuoteOk.2.1⟩) (fqLoop.symm ▸ ⟨hQuoteOk.2.2.1, hQuoteOk.2.2.2.1⟩)
      (pxLoop.symm ▸ hMode.symm ▸ hQuoteOk.2.2.2.2)
    simpa only [pxLoop, fqLoop] using hG
  have qfM : QuadFrame f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong) := by
    have hq := tail.quad
    rw [hMode] at hq
    exact hq
  obtain ⟨t1, hCore, hCoreMem, hBel, _, _, hOut, hSibL, hSibS⟩ :=
    dispatchOfferCore_settled_exists (Or.inl rfl) qfM H
  have hKLoop : tail.sLoop.readU64 (f.ctxBuf + 24) = 1 :=
    (matcherOfferRead_k tail.read).trans tail.count
  have hBelOffer : TypedLiqMode1Exists.Below tail.sCore t1
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)
        (offerShortPfl f.takerData f.lpData tail.offer.mode tail.offer.takerIsLong)) := by
    rw [hMode]
    exact hBel
  have hKDone : t1.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write hBelOffer).trans hKLoop
  have hCoreOffer : dispatchOfferCore f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.offer.mode tail.offer.takerIsLong
      tail.sCore = .ok () t1 := by
    rw [hMode]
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
  have hMemNorm : MemStackOr tail.sCore t1
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData) := by
    rcases hSide with h1 | h0
    · have hB : offerTakerBuys 1 tail.offer.takerIsLong = false := by
        rw [h1]
        rfl
      simpa only [offerLongPfl, offerShortPfl, hB, Bool.false_eq_true, ↓reduceIte] using hCoreMem
    · have hB : offerTakerBuys 1 tail.offer.takerIsLong = true := by
        rw [h0]
        rfl
      have hSw : MemStackOr tail.sCore t1
          (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.lpData f.takerData) := by
        simpa only [offerLongPfl, offerShortPfl, hB, ↓reduceIte] using hCoreMem
      exact hSw.weaken (fun _ hx => quadWall_swap hx)
  have hSibT : ∀ j : UInt64, j.toNat < 8 →
      j ≠ (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) →
      Leg.read t1 (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j) := by
    rcases hSide with h1 | h0
    · have hB : offerTakerBuys 1 tail.offer.takerIsLong = false := by
        rw [h1]
        rfl
      simp only [h1, ↓reduceIte]
      simpa only [offerLongPfl, hB, Bool.false_eq_true, ↓reduceIte] using hSibL
    · have hB : offerTakerBuys 1 tail.offer.takerIsLong = true := by
        rw [h0]
        rfl
      have hNe : (0 : UInt8) ≠ 1 := by decide
      simp only [h0, hNe, ↓reduceIte]
      simpa only [offerShortPfl, hB, ↓reduceIte] using hSibS
  exact ⟨t1, hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp, hWrMem, hMemNorm,
    hOut, hQtyEq, hPxEq, hSibT⟩

#print axioms op23_dispatch_both_sides
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core."

end Percolator.Verify.TypedWinnerFrontedMultiLegOp23Core

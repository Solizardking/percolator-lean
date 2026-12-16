import Percolator.Verify.TypedOp23LpGrowAmmQuote
import Percolator.Verify.TypedOp23LpGrowAmmEntry

/-!
Compiled `OracleAmmMatcher` non-reducing (LP open-from-flat / LP grow-same-side) quote bundle
`AdlLpGrowMatcher`, its execution theorem `AdlLpGrowMatcher.exec_ok` (automatically satisfying
Core's `execPriceClamp` divergence guard in `mode = 4` via `lpGrow_within_core_guard`), and the
shared single-offer `k = 1` tail setup structure `LpGrowTailReady`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowMatcher

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyMatcherCpi Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23OracleAmmQuote Percolator.Verify.TypedOp23LpGrowAmmBody
open Percolator.Verify.TypedOp23LpGrowAmmQuote Percolator.Verify.TypedOp23LpGrowAmmEntry

/-- General live Oracle AMM input data for a `mode = 4` LP-opening / LP-growing quote
    (Case A unallocated/flat LP OR Case B same-side LP, both close-Long and close-Short,
    active ADL allowed). -/
structure AdlLpGrowMatcher (s : SvmState) where
  ctx : Ptr
  slotPtr : Ptr
  pfl : Ptr
  feed : AccountView
  reqSeq : UInt64
  mid : UInt64
  maxQty : UInt64
  limitPrice : UInt64
  mark : UInt64
  imBps : UInt64
  mmBps : UInt64
  mSlot : UInt64
  nAllowed : UInt64
  takerIsLong : UInt8
  ramping : UInt8
  st : SvmState
  legSlot : UInt64
  feedP : UInt64
  feedC : UInt64
  imMm : mmBps ≤ imBps
  slip : limitPrice = 0 → coreMaxSlipNat mark.toNat imBps.toNat mmBps.toNat < mark.toNat
  limitSat : ∀ curVol curFlow : UInt64, curVol.toNat ≤ 10 ^ 9 →
    let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (ctx + AmmOff.confMultBps)))
    let fillQty := if maxQty < s.readU64 (slotPtr + AmmSlotOff.maxFillQty) then maxQty
      else s.readU64 (slotPtr + AmmSlotOff.maxFillQty)
    let edge := lpGrowEdgeVal ctx slotPtr (isBuyingB 4 takerIsLong) (ammInvU64 s pfl legSlot)
      fillQty (s.readU64 (slotPtr + AmmSlotOff.maxInvQty)) (s.readU64 (ctx + AmmOff.maxSkewBps))
      mark feedP (s.readU16 (ctx + AmmOff.ewmaDecaySlots)).toUInt64 curVol curFlow s
    offerLimitOk (lpGrowExecPxVal (isBuyingB 4 takerIsLong) mark feedP pad edge)
      limitPrice 4 takerIsLong
  hyps : LpGrowQuoteHyps ctx slotPtr pfl feed reqSeq mid maxQty mark (imBps - mmBps) mSlot nAllowed
    4 takerIsLong ramping s st legSlot feedP feedC

def AdlLpGrowMatcher.quote {s : SvmState} (q : AdlLpGrowMatcher s) : SolanaM Unit :=
  oracleAmmQuoteBody q.ctx q.slotPtr q.pfl q.feed q.reqSeq q.mid q.maxQty q.mark
    (q.imBps - q.mmBps) q.mSlot q.nAllowed 4 q.takerIsLong q.ramping

private theorem lpGrow_priceOk_to_guard {isBuying : Bool} {markP feedP confPad markLo markHi edgeBps : UInt64}
    (hp : if isBuying then
        let refP := (if markP > feedP then markP else feedP) + confPad
        let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
        (if markP > feedP then markP else feedP).toNat + confPad.toNat < 2 ^ 64 ∧ dlt < 2 ^ 64 ∧
        refP.toNat + dlt < 2 ^ 64 ∧ ((4 : UInt8) ≠ 1 → refP + UInt64.ofNat dlt ≤ markHi) ∧
        0 < (refP + UInt64.ofNat dlt).toNat ∧ (refP + UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat
      else
        let lo := if markP < feedP then markP else feedP
        let dlt := ceilMulDiv (lo - confPad).toNat edgeBps.toNat BPS_DEN.toNat
        lo > confPad ∧ dlt < 2 ^ 64 ∧ (lo - confPad) > UInt64.ofNat dlt ∧
        ((4 : UInt8) ≠ 1 → (lo - confPad) - UInt64.ofNat dlt ≥ markLo) ∧
        0 < ((lo - confPad) - UInt64.ofNat dlt).toNat ∧ ((lo - confPad) - UInt64.ofNat dlt).toNat ≤ MAX_PRICE.toNat) :
    if isBuying then
      let refP := (if markP > feedP then markP else feedP) + confPad
      let dlt := ceilMulDiv refP.toNat edgeBps.toNat BPS_DEN.toNat
      (if markP > feedP then markP else feedP).toNat + confPad.toNat < 2 ^ 64 ∧ dlt < 2 ^ 64 ∧
      refP.toNat + dlt < 2 ^ 64 ∧ refP + UInt64.ofNat dlt ≤ markHi
    else
      let lo := if markP < feedP then markP else feedP
      let dlt := ceilMulDiv (lo - confPad).toNat edgeBps.toNat BPS_DEN.toNat
      lo > confPad ∧ dlt < 2 ^ 64 ∧ (lo - confPad) > UInt64.ofNat dlt ∧
      (lo - confPad) - UInt64.ofNat dlt ≥ markLo := by
  have h41 : (4 : UInt8) ≠ 1 := by decide
  cases isBuying
  · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1 h41⟩
  · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1 h41⟩

/-- Compiled `oracleAmmQuoteBody` succeeds on any `AdlLpGrowMatcher`, writing exact fill
    `min maxQty maxFillQty`, valid `execPrice`, Core divergence guard satisfaction, and
    `MatcherReturn` header `(MAGIC_MRET, 0, reqSeq)`. -/
theorem AdlLpGrowMatcher.exec_ok {s : SvmState} (q : AdlLpGrowMatcher s) :
    ∃ tM, q.quote s = .ok () tM ∧ MemStackOr s tM (inSpan q.ctx AmmOff.size) ∧
      0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ∧
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat ∧
      tM.readU64 (q.ctx + (AmmOff.quotesBase + 8)) =
        (if q.maxQty < s.readU64 (q.slotPtr + AmmSlotOff.maxFillQty) then q.maxQty
          else s.readU64 (q.slotPtr + AmmSlotOff.maxFillQty)) ∧
      0 < (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ∧
      (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      offerLimitOk (tM.readU64 (q.ctx + AmmOff.quotesBase)) q.limitPrice 4 q.takerIsLong ∧
      absDiffNat (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat q.mark.toNat ≤
        coreMaxSlipNat q.mark.toNat q.imBps.toNat q.mmBps.toNat ∧
      tM.readU32 (q.ctx + AmmOff.magic) = MAGIC_MRET ∧
      tM.readU32 (q.ctx + AmmOff.status) = 0 ∧
      tM.readU64 (q.ctx + AmmOff.seq) = q.reqSeq := by
  obtain ⟨tM, run, mem, fqEq, vol, flow, hvol2, pxEq, pos, maxP, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_lpGrow_exists q.hyps
  have fillPos : 0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat := by
    rw [fqEq]
    split
    · exact q.hyps.hq
    · exact q.hyps.hmf
  have fillMax : (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat := by
    rw [fqEq]
    split
    · exact Nat.le_refl _
    · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›)
  have hPadNat : (UInt64.ofNat (confPadNat q.feedC (s.readU64 (q.ctx + AmmOff.confMultBps)))).toNat =
      confPadNat q.feedC (s.readU64 (q.ctx + AmmOff.confMultBps)) := Nat.mod_eq_of_lt q.hyps.cpb
  have hMdNat : (UInt64.ofNat (floorMulDiv q.mark.toNat (q.imBps - q.mmBps).toNat BPS_DEN.toNat)).toNat =
      floorMulDiv q.mark.toNat (q.imBps - q.mmBps).toNat BPS_DEN.toNat := Nat.mod_eq_of_lt q.hyps.mmb
  have hBr := q.hyps.branchOk _ _ vol flow hPadNat hMdNat hvol2
  have hDiv : absDiffNat (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat q.mark.toNat ≤
      coreMaxSlipNat q.mark.toNat q.imBps.toNat q.mmBps.toNat := by
    rw [pxEq]
    exact lpGrow_within_core_guard q.imMm q.hyps.mmb q.hyps.mhb (lpGrow_priceOk_to_guard hBr.priceOk)
  exact ⟨tM, run, mem, fillPos, fillMax, fqEq, pos, maxP, pxEq ▸ q.limitSat vol flow hvol2,
    hDiv, hMag, hSt, hSeq⟩

/-- Full compiled `OracleAmmMatcher.entrypoint` execution on any `AdlLpGrowMatcher` satisfying
    `OracleAmmEntryPre` (allowlist, ownership, and portfolio-context validation included). -/
theorem AdlLpGrowMatcher.entrypoint_ok {ammInput : Ptr} {ctxAcc lpAcc : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} (q : AdlLpGrowMatcher s)
    (hCtx : AccountView.dataPtr ctxAcc = q.ctx)
    (hSlot : q.ctx + AmmOff.slotsBase + q.mSlot * AmmOff.slotStride = q.slotPtr)
    (hPfl : AccountView.dataPtr lpAcc = q.pfl)
    (E : OracleAmmEntryPre ammInput ctxAcc q.feed lpAcc ix progId q.reqSeq q.mid q.maxQty q.mark
      (q.imBps - q.mmBps) q.mSlot q.nAllowed 4 q.takerIsLong q.ramping s) :
    ∃ tM, handleOracleAmmQuote ammInput s = .ok () tM ∧
      OracleAmmMatcher.dispatch ammInput s = .ok () tM ∧
      OracleAmmMatcher.entrypoint ammInput s = (0, tM) ∧
      q.quote s = .ok () tM ∧ MemStackOr s tM (inSpan q.ctx AmmOff.size) ∧
      0 < (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ∧
      (tM.readU64 (q.ctx + (AmmOff.quotesBase + 8))).toNat ≤ q.maxQty.toNat ∧
      tM.readU64 (q.ctx + (AmmOff.quotesBase + 8)) =
        (if q.maxQty < s.readU64 (q.slotPtr + AmmSlotOff.maxFillQty) then q.maxQty
          else s.readU64 (q.slotPtr + AmmSlotOff.maxFillQty)) ∧
      0 < (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ∧
      (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      offerLimitOk (tM.readU64 (q.ctx + AmmOff.quotesBase)) q.limitPrice 4 q.takerIsLong ∧
      absDiffNat (tM.readU64 (q.ctx + AmmOff.quotesBase)).toNat q.mark.toNat ≤
        coreMaxSlipNat q.mark.toNat q.imBps.toNat q.mmBps.toNat ∧
      tM.readU32 (q.ctx + AmmOff.magic) = MAGIC_MRET ∧
      tM.readU32 (q.ctx + AmmOff.status) = 0 ∧
      tM.readU64 (q.ctx + AmmOff.seq) = q.reqSeq := by
  obtain ⟨tM, run, mem, fillPos, fillMax, fqEq, pos, maxP, limOk, divOk, hMag, hSt, hSeq⟩ :=
    q.exec_ok
  have hBody : oracleAmmQuoteBody (AccountView.dataPtr ctxAcc)
      (AccountView.dataPtr ctxAcc + AmmOff.slotsBase + q.mSlot * AmmOff.slotStride)
      (AccountView.dataPtr lpAcc) q.feed q.reqSeq q.mid q.maxQty q.mark (q.imBps - q.mmBps)
      q.mSlot q.nAllowed 4 q.takerIsLong q.ramping s = .ok () tM := by
    rw [hCtx, hSlot, hPfl]
    exact run
  obtain ⟨hH, hD, hE⟩ := E.entrypoint_of_body hBody
  exact ⟨tM, hH, hD, hE, run, mem, fillPos, fillMax, fqEq, pos, maxP, limOk, divOk, hMag, hSt, hSeq⟩

/-- Caller stack setup, offer decoding, and argument stores for a single-offer (`k = 1`) `mode = 4`
    LP-grow (`room = 1040`) or LP-flip (`room = 1760`) trade. -/
structure LpGrowTailReady (need : Nat) (f : MatcherFront) (sC : SvmState) (px fq : UInt64) where
  sLoop : SvmState
  sCore : SvmState
  offer : MatcherOffer
  setup : matcherBackSetup f sC = .ok () sLoop
  frame : MemStackOr sC sLoop (fun _ => False)
  read : matcherOfferRead f.ctxBuf 0 sLoop = .ok offer sLoop
  count : offer.k = 1
  modeEq : offer.mode = 4
  context : offer.mcData = f.mcData
  write : matcherOfferWrite offer px fq sLoop = .ok () sCore
  quad : QuadFrame f.dData (AccountView.dataPtr offer.mkt) f.takerData f.lpData
  stackLe : sLoop.stackSp.toNat ≤ sC.stackSp.toNat
  room : StackRoom sLoop need
  align : sLoop.stackSp.toNat % 8 = 0
  slot : sLoop.slot = sC.slot
  argsBound : offer.argsBuf.toNat + 40 ≤ sC.stackSp.toNat
  argsBase : offer.argsBuf = sC.stackSp - 40 - 40
  ctxAbove : sC.stackSp.toNat ≤ f.ctxBuf.toNat
  ctxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat

end Percolator.Verify.TypedOp23LpGrowMatcher

#print axioms Percolator.Verify.TypedOp23LpGrowMatcher.AdlLpGrowMatcher.exec_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowMatcher."

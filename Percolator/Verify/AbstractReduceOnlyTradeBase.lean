import Percolator.Verify.AbstractReduceOnlyPayingIm

/-! `tradeCore` mode-1 base hypotheses and prefix steps. -/

namespace Percolator.Verify.AbstractReduceOnlyTradeBase

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm

structure TradeCoreBaseHyps (needRoom : Nat) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
      (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
      (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
theorem tradeCore_clock_ok (s : SvmState) (room : MathSpecs.StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ sCk, Core.Kernels.getClockSlot s = .ok s.slot sCk ∧ StackStep s sCk 40 ∧
      MemStackOr s sCk (fun _ => False) ∧ HandlerAuto.MemBelowSpOr s sCk (fun _ => False) ∧
      sCk.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s room align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hSubCk : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) room.1)
  have hCkStep : StackStep s sCk 40 :=
    ⟨by rw [spCk, hSubCk]
        have := room.1
        omega,
     by rw [spCk, hSubCk]
        omega⟩
  obtain ⟨b1, b2⟩ := getClockSlot_belowSp room hClkExec.run
  exact ⟨sCk, hClk, hCkStep, hClkExec.mem, b1, b2⟩
theorem freeLeg_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {s t : SvmState} (w : StructMemWrites (legPtrAt p slot) [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (inSpan p PflOff.size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    rw [List.mem_singleton.mp hg] at hx
    exact legPtrAt_inSpan_pfl pf hi (by simpa [inFieldSpan] using hx)) w
theorem reqMkt_ok {p lp mktKey : Ptr} {s0 sCk : SvmState} {M : Market} {H : PortfolioHeader}
    {L : Leg} {D : Dex} {d m : Ptr} (c : Ctx s0 sCk d m p lp D M H L) (hMk : L.market = readPubkey s0 mktKey)
    (hValid : SpanValid mktKey 32) (hCkMem : MemStackOr s0 sCk (fun _ => False)) :
    Leg.require_market lp mktKey PErr.marketMismatch sCk = .ok () sCk := by
  refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
  have hm1 := hCkMem.readPubkey_outside hValid (off := 0) (by decide) fun _ _ h => h
  rw [u64_add_0] at hm1
  exact (congrArg Leg.market c.rl).trans (hMk.trans hm1.symm)
theorem tradeCore_paying_im_step {d m pP pR : Ptr} {slotP slotR : UInt64}
    (fP : Frame d m pP (legPtrAt pP slotP)) (fR : Frame d m pR (legPtrAt pR slotR))
    {s5 : SvmState} {D : Dex} {M_after : Market} {HP HR : PortfolioHeader} {LP LR : Leg}
    (c5P : Ctx s5 s5 d m pP (legPtrAt pP slotP) D M_after HP LP)
    (c5R : Ctx s5 s5 d m pR (legPtrAt pR slotR) D M_after HR LR)
    {freshCtx curSlot : UInt64}
    (hRun : ∃ s6, requirePortfolioIm pP freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False)) :
    ∃ s6, requirePortfolioIm pP freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = M_after ∧
      Leg.read s6 (legPtrAt pP slotP) = LP ∧ Leg.read s6 (legPtrAt pR slotR) = LR := by
  obtain ⟨s6, hReq, hMem⟩ := hRun
  exact ⟨s6, hReq, hMem, (Market.read_eq_of_memStackOr fP.vm hMem fun _ _ h => h).trans c5P.rm,
    (Leg.read_eq_of_memStackOr fP.vl hMem fun _ _ h => h).trans c5P.rl,
    (Leg.read_eq_of_memStackOr fR.vl hMem fun _ _ h => h).trans c5R.rl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyTradeBase."

end Percolator.Verify.AbstractReduceOnlyTradeBase

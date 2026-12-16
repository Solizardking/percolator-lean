import Percolator.Verify.AbstractReduceOnlyNetted
import Percolator.Verify.AbstractReduceOnlyMatcherCpi

/-! #118: multi-leg (`LockedPortfolio`) off-mark reducing `tradeCore`/`tradeNettedCore` forward existence. -/

namespace Percolator.Verify.AbstractReduceOnlyMultiCore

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
open Percolator.Verify.AbstractReduceOnlyTradeBase AbstractReduceOnlyTradeGates AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlyOffMark AbstractReduceOnlyNettedPrims AbstractReduceOnlyNetted
open Percolator.Verify.AbstractReduceOnlyMatcherFront AbstractReduceOnlyMatcherCpi
open LeanSVM.CPI LeanSVM.Verify.StructFrameAuto

theorem checkAllLegsFreshLoop_multi_locked_exists (p ctx cur : Ptr) (s : SvmState)
    (nz : ctx ≠ 0) (room : StackRoom s 320) (h : LockedPortfolio p ctx cur s) :
    ∃ t, checkAllLegsFreshLoop p ctx cur 0 true s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  let P (n : Nat) (t : SvmState) :=
    Below s t (fun _ => False) ∧ StackRoom t ((8 - n) * 40)
  obtain ⟨t, run, post⟩ := checkAllLegsFreshLoop_locked_compose p ctx cur 0 s P
    ⟨⟨fun _ hx => rfl, Nat.le_refl _⟩, room⟩ nz
    (fun j t _ _ ht => ⟨ht.1, ht.2.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => (h.2 t ht.1 j hj ha hs).1)
    (fun j t _ hj ht ha hs => ⟨(h.2 t ht.1 j hj ha hs).2.1, (h.2 t ht.1 j hj ha hs).2.2.1⟩)
    (fun j t _ hj ht ha hs => by
      obtain ⟨sup, im⟩ := (h.2 t ht.1 j hj ha hs).2.2.2
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_locked_exists sup (ht.2.mono (by omega)) im
      refine ⟨u, check, ht.1.trans (verifyLegMktFresh_locked_below (ht.2.mono (by omega)) check), ?_⟩
      exact step.1.room_after (ht.2.mono (by omega)))
  exact ⟨t, run, post.1.1.to_memStackOr room.2⟩
theorem requirePortfolioIm_multi_exists (p ctx cur : Ptr) (s : SvmState)
    (vp : SpanValid p PflOff.size) (nz : ctx ≠ 0) (room : StackRoom s 320)
    (h : LockedPortfolio p ctx cur s)
    (fit : (PortfolioHeader.read s p).capital.toNat +
      (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (cover : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨t, loop, mem⟩ := checkAllLegsFreshLoop_multi_locked_exists p ctx cur s nz room h
  have rh := PortfolioHeader.read_eq_of_memStackOr (SpanValid.mono (by decide) vp) mem (fun _ _ hf => hf)
  refine ⟨t, ?_, mem⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm rh) (bind_step (checkedAdd64_succeeds _ _ t fit)
    (bind_step (fieldRun PortfolioHeader.totalIm rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover
structure MultiOffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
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
  modeRead : reqMode = 1 → s.readU8 (args + TradeArgs.modeOff) = 1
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
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  multiGateL : execPrice ≠ 0 → execPrice < M.markPrice →
    let Hpost := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = Hpost →
      Leg.read t (legPtrAt pL slotL) =
        reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pL freshCtx s.slot t
  multiGateS : execPrice ≠ 0 → execPrice > M.markPrice →
    let Hpost := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    ∀ t : SvmState, Below s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = Hpost →
      Leg.read t (legPtrAt pS slotS) =
        reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot →
      Market.read t m = reducedMkt M LL LS qty →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio pS freshCtx s.slot t
abbrev MultiMode1Hyps := MultiOffMarkHyps 576 1
abbrev MultiNettedHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  MultiOffMarkHyps 616 4 d m pSeller pBuyer args s
theorem tradeCore_mode1_multi_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : MultiMode1Hyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeCore_mode1_of_imGates (by decide) qf
    { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
      slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
      execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
      hiL := H.hiL, hiS := H.hiS, room := H.room, align := H.align
      modeRead := H.modeRead rfl, argsRead := H.argsRead, cL := H.cL, cS := H.cS
      statusOk := H.statusOk, findL := H.findL, findS := H.findS
      mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS
      sideL := H.sideL, sideS := H.sideS, entryL := H.entryL, entryS := H.entryS
      pnlL := H.pnlL, pnlS := H.pnlS, noAdlL := H.noAdlL, noAdlS := H.noAdlS
      qtyPos := H.qtyPos, leL := H.leL, leS := H.leS, mktL := H.mktL, mktS := H.mktS
      cntL := H.cntL, cntS := H.cntS, fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
      fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS
      fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk, sprBound := H.sprBound
      payS := H.payS, recvL := H.recvL, payL := H.payL, recvS := H.recvS, freshNz := H.freshNz }
    (fun s5 h0 hGt' hNz room5 hBel05 c5S' hOtherS5 => by
      obtain ⟨hFit, hCov, hLocked⟩ := H.multiGateS h0 hGt' s5 hBel05 c5S'.rh c5S'.rl c5S'.rm hOtherS5
      exact requirePortfolioIm_multi_exists pS H.freshCtx s.slot s5 qf.pfS.vp hNz
        (room5.mono (by omega)) hLocked (c5S'.rh.symm ▸ hFit) (c5S'.rh.symm ▸ hCov))
    (fun s5 h0 hLt' hNz room5 hBel05 c5L' hOtherL5 => by
      obtain ⟨hFit, hCov, hLocked⟩ := H.multiGateL h0 hLt' s5 hBel05 c5L'.rh c5L'.rl c5L'.rm hOtherL5
      exact requirePortfolioIm_multi_exists pL H.freshCtx s.slot s5 qf.pfL.vp hNz
        (room5.mono (by omega)) hLocked (c5L'.rh.symm ▸ hFit) (c5L'.rh.symm ▸ hCov))
theorem netted_multiGate_lift {d m pL pS freshCtx : Ptr} {s0 s7 t : SvmState} {p : Ptr}
    {pf : PFrame d m p} {slot : UInt64} {Hpost : PortfolioHeader}
    {Lpost : Leg} {Mpost : Market} {cmp : Prop}
    (hSp : s7.stackSp.toNat ≤ s0.stackSp.toNat)
    (hB07 : HandlerAuto.MemBelowSpOr s0 s7 (QuadWall d m pL pS))
    (hMem07 : MemStackOr s0 s7 (fun _ => False))
    (hMemT : Below s7 t (QuadWall d m pL pS))
    (hPt : PortfolioHeader.read t p = Hpost)
    (hLt : Leg.read t (legPtrAt p slot) = Lpost)
    (hMt : Market.read t m = Mpost)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read t (legPtrAt p j) = Leg.read s7 (legPtrAt p j))
    (hg : cmp → ∀ u : SvmState, Below s0 u (QuadWall d m pL pS) →
      PortfolioHeader.read u p = Hpost → Leg.read u (legPtrAt p slot) = Lpost →
      Market.read u m = Mpost →
      (∀ j : UInt64, j.toNat < 8 → j ≠ slot → Leg.read u (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) →
      Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
      Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
      LockedPortfolio p freshCtx s0.slot u) :
    cmp →
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
    Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat ∧
    LockedPortfolio p freshCtx s0.slot t := by
  intro h0
  exact hg h0 t (Below.trans ⟨hB07, hSp⟩ hMemT) hPt hLt hMt (fun j hj hNe =>
    (hSib j hj hNe).trans (Leg.read_eq_of_memStackOr (pf.leg hj).vl hMem07 fun _ _ hf => hf))
theorem tradeNettedCore_reducing_multi_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : MultiNettedHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeNettedCore_reducing_of_mode1 (by decide) qf H.hiL H.hiS H.room H.align H.argsRead H.cL H.cS
    H.findL H.findS H.mktKeyValid H.sideL H.sideS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
    (fun subArgs s7 hRoom7 hAlign7 hSlot7 hSp7le hMem07 hMemB07 hRdMd hArgs7 cL7 cS7 hFL7 hFS7 hMk7 =>
      tradeCore_mode1_multi_exists qf
        { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
          slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
          execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
          hiL := H.hiL, hiS := H.hiS, room := hRoom7, align := hAlign7
          modeRead := fun _ => hRdMd, argsRead := hArgs7, cL := cL7, cS := cS7
          statusOk := H.statusOk, findL := hFL7, findS := hFS7
          mktKeyL := hMk7.symm ▸ H.mktKeyL, mktKeyS := hMk7.symm ▸ H.mktKeyS
          mktKeyValid := H.mktKeyValid, mktKeyNotStack := H.mktKeyNotStack
          actL := H.actL, actS := H.actS, sideL := H.sideL, sideS := H.sideS
          entryL := H.entryL, entryS := H.entryS, pnlL := H.pnlL, pnlS := H.pnlS
          noAdlL := H.noAdlL, noAdlS := H.noAdlS, qtyPos := H.qtyPos, leL := H.leL, leS := H.leS
          mktL := H.mktL, mktS := H.mktS, cntL := H.cntL, cntS := H.cntS
          fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
          fullMmL := hSlot7 ▸ H.fullMmL, fullImL := hSlot7 ▸ H.fullImL
          fullMmS := hSlot7 ▸ H.fullMmS, fullImS := hSlot7 ▸ H.fullImS
          fitsRedL := hSlot7 ▸ H.fitsRedL, fitsRedS := hSlot7 ▸ H.fitsRedS
          clampOk := H.clampOk, sprBound := H.sprBound
          payS := hSlot7 ▸ H.payS, recvL := hSlot7 ▸ H.recvL
          payL := hSlot7 ▸ H.payL, recvS := hSlot7 ▸ H.recvS, freshNz := H.freshNz
          multiGateL := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
            rw [hSlot7] at hPt hLt ⊢
            exact netted_multiGate_lift (pf := qf.pfL) hSp7le hMemB07 hMem07 hMemT hPt hLt hMt hSib
              (fun hC => H.multiGateL h0 hC) hCmp
          multiGateS := fun h0 hCmp t hMemT hPt hLt hMt hSib => by
            rw [hSlot7] at hPt hLt ⊢
            exact netted_multiGate_lift (pf := qf.pfS) hSp7le hMemB07 hMem07 hMemT hPt hLt hMt hSib
              (fun hC => H.multiGateS h0 hC) hCmp })

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMultiCore."

end Percolator.Verify.AbstractReduceOnlyMultiCore

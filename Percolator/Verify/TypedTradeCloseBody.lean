import Percolator.Verify.TypedTradeCloseCredit
import LeanSVM.Verify.Hygiene

/-!
Complete constructive execution of `Core.Kernels.tradeCore` (`mode = 2`, Long→Long hand-off
close at `execPrice = M.markPrice`, `fundingCfg = 0`) closing a winning Long seller (`pL`) to
`SIDE_FLAT` with **provably deferred** `posPnl = winGain LL M > 0` (`realizedPool = 0`,
`maxFrontBps = 0`) and handing off to an empty buyer (`pC`).
-/

namespace Percolator.Verify.TypedTradeCloseBody

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.TypedTradeOpenStep
open Percolator.Verify.TypedTradeOpenPhases Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedTradeClosePhases Percolator.Verify.TypedTradeCloseCredit

/-- Complete constructive execution of `Core.Kernels.tradeCore` (`mode = 2`) from `sArgs`
produced by `handleTrade_prefix_run`. -/
theorem tradeCore_close_long_handoff_exists {d m pL pC mktSlot progIdPtr : Ptr}
    (qf : QuadFrame d m pL pC)
    {qty curSlot : UInt64} {sArgs : SvmState} {D : Dex} {M : Market} {HL HC : PortfolioHeader}
    {LL : Leg} {mktKey : Pubkey}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88) (hSlotArgs : sArgs.slot = curSlot)
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hA0 : sArgs.readU64 (STACK_MEM_HI - 88 + 0) = AccountView.keyPtr mktSlot)
    (hA8 : sArgs.readU8 (STACK_MEM_HI - 88 + 8) = 2)
    (hA9 : sArgs.readU8 (STACK_MEM_HI - 88 + 9) = 1)
    (hA16 : sArgs.readU64 (STACK_MEM_HI - 88 + 16) = qty)
    (hA24 : sArgs.readU64 (STACK_MEM_HI - 88 + 24) = M.markPrice)
    (hA32 : sArgs.readU64 (STACK_MEM_HI - 88 + 32) = STACK_MEM_HI - 48)
    (hMkSpan : SpanValid (AccountView.keyPtr mktSlot) 32)
    (hMkDisjC : spansDisjoint (AccountView.keyPtr mktSlot) 32 pC PflOff.size)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pC) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hD : Dex.read sArgs d = D) (hM : Market.read sArgs m = M)
    (hHL : PortfolioHeader.read sArgs pL = HL) (hHC : PortfolioHeader.read sArgs pC = HC)
    (hLL0 : Leg.read sArgs (legPtrAt pL 0) = LL)
    (hLLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read sArgs (legPtrAt pL j) = zeroLeg)
    (hLC : ∀ j : UInt64, j.toNat < 8 → Leg.read sArgs (legPtrAt pC j) = zeroLeg)
    (hMagic : M.magic = MAGIC_MARKET) (data : CloseMode2Data D M HL HC LL mktKey qty curSlot) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.Kernels.tradeCore d m pL pC (STACK_MEM_HI - 88) sArgs = .ok () t ∧
      Below sArgs t (QuadWall d m pL pC) ∧
      Dex.read t d = closedDex D fee ∧ Market.read t m = closedMkt M LL fee ∧
      PortfolioHeader.read t pL = closedSellerHdr HL LL ∧
      PortfolioHeader.read t pC = openedHdr HC fee mm im ∧
      Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot ∧
      Leg.read t (legPtrAt pC 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pC j) = zeroLeg) := by
  have hRmArgs : StackRoom sArgs 4000 := ⟨hSpArgs ▸ by decide, hSpArgs ▸ by decide⟩
  obtain ⟨_, sClk, hClkEx, hClkRd, -⟩ :=
    fwd_getClockSlot sArgs (hRmArgs.mono (by omega)) (hSpArgs ▸ by decide)
  have hClk : Core.Kernels.getClockSlot sArgs = .ok curSlot sClk := by
    unfold Core.Kernels.getClockSlot
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkEx.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0, hSlotArgs, hClkRd] using next)))
  obtain ⟨-, stClk, memClk, -⟩ := getClockSlot_stepB (hRmArgs.mono (by omega)) hClk
  have hBClk : Below sArgs sClk (QuadWall d m pL pC) :=
    ⟨memClk.weaken (Nat.le_refl _) fun _ h => h.elim, stClk.2⟩
  have hQClk := MemBelowBoundOr.quad_unchanged qf hRmArgs.2 memClk
  have hRmClk : StackRoom sClk 3960 := stClk.room_after hRmArgs
  have hMClk : Market.read sClk m = M := hQClk.2.1.trans hM
  have hLLClk0 : Leg.read sClk (legPtrAt pL 0) = LL := (hQClk.2.2.2.2.1 0 (by decide)).trans hLL0
  have hMetaClk := hMeta sClk hBClk
  obtain ⟨sA1, sA2, sA3, s1, hAlC, hSideC, hSetL, hSetC, hRawS3, hDeb, hSpr,
      hB1, st1, hD1, hM1, hHL1, hHC1, hLL1, hLC1, hLLo1, hLCo1⟩ :=
    close_mode2_alloc_settle_debit qf (hQClk.1.trans hD) hMClk (hQClk.2.2.1.trans hHL)
      (hQClk.2.2.2.1.trans hHC) hLLClk0
      (fun j hj hne => (hQClk.2.2.2.2.1 j hj).trans (hLLo j hj hne))
      (fun j hj => (hQClk.2.2.2.2.2.1 j hj).trans (hLC j hj))
      hMkSpan hMkDisjC hMetaClk.1 (hRmClk.mono (by omega)) data
  have hRm1 : StackRoom s1 3912 := st1.room_after hRmClk
  obtain ⟨s2, hFeeRun, hB2, st2⟩ := computeMarginReq_below (qty := qty) (markPrice := M.markPrice)
    (bps := M.tradeFeeBps) data.qtyPos (hRm1.mono (by omega)) data.notFit data.feeFit
  have hQ2 := MemBelowBoundOr.quad_unchanged qf hRm1.2 hB2.1
  have hRm2 : StackRoom s2 3896 := st2.room_after hRm1
  obtain ⟨s3, hFeeBlk, hB3, sp3, hD3, hM3, hHL3, hHC3, hLL3, hLC3⟩ :=
    close_mode2_buyer_fee_block qf (hQ2.1.trans hD1) (hQ2.2.1.trans hM1)
      (hQ2.2.2.1.trans hHL1) (hQ2.2.2.2.1.trans hHC1) data.noFund
      data.feeFit data.capCGeFee data.totCapGeFee data.rewFit data.totRewFit
  have hBPre3 : Below sArgs s3 (QuadWall d m pL pC) :=
    ((hBClk.trans hB1).trans (hB2.weaken fun _ h => h.elim)).trans hB3
  obtain ⟨t, hTail, hB4, hDt, hMt, hHLt, hHCt, hLLt, hLCt, hLLot, hLCot⟩ :=
    close_mode2_credit_im_free qf hSpArgs hBPre3 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta hMagic
      ((hRm2.mono (by omega)).of_sp_eq sp3) data hD3 hM3 hHL3 hHC3
      ((hLL3 0 (by decide)).trans ((hQ2.2.2.2.2.1 0 (by decide)).trans hLL1))
      ((hLC3 0 (by decide)).trans ((hQ2.2.2.2.2.2.1 0 (by decide)).trans hLC1))
      (fun j hj hne => (hLL3 j hj).trans ((hQ2.2.2.2.2.1 j hj).trans (hLLo1 j hj hne)))
      (fun j hj hne => (hLC3 j hj).trans ((hQ2.2.2.2.2.2.1 j hj).trans (hLCo1 j hj hne)))
  have hFresh : checkOracleFresh m curSlot sClk = .ok () sClk := by
    unfold checkOracleFresh
    exact bind_step (fieldRun Market.lastOracleSlot hMClk)
      (bind_step (fieldRun Market.maxStaleness hMClk) (guard (decide_eq_true data.fresh)))
  have hPosB : decide (qty > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_zero.symm ▸ data.qtyPos))
  have hFindSell : findLegLoop pL M.marketId 0 sClk = .ok 0 sClk :=
    findLegLoop_slot0 hLLClk0 data.sellerLeg.1 data.sellerLeg.2.2.1
  have hReqMkt : Leg.require_market (legPtrAt pL 0) (AccountView.keyPtr mktSlot) PErr.marketMismatch sClk =
      .ok () sClk := by
    unfold Leg.require_market requireKeyEq
    have hEq : readPubkey sClk (legPtrAt pL 0 + Leg.marketOff) =
        readPubkey sClk (AccountView.keyPtr mktSlot) := by
      have h1 : readPubkey sClk (legPtrAt pL 0 + Leg.marketOff) = (Leg.read sClk (legPtrAt pL 0)).market := rfl
      rw [h1, hLLClk0, data.sellerLeg.2.2.2.1, hMetaClk.1]
    exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hEq).symm, rfl⟩) (guard rfl)
  have hSideSell : Leg.get_side (legPtrAt pL 0) sClk = .ok SIDE_LONG sClk :=
    (loadU8_ok_iff ..).mpr ⟨((congrArg Leg.side hLLClk0).trans data.sellerLeg.2.1).symm, rfl⟩
  have hOiLoad : loadU64 m Market.oiLongOff sClk = .ok qty sClk :=
    (loadU64_ok_iff ..).mpr ⟨((congrArg Market.oiLong hMClk).trans data.balLong.1).symm, rfl⟩
  have hRawLoad : loadU64 m Market.rawBasisLongOff sClk = .ok qty sClk :=
    (loadU64_ok_iff ..).mpr ⟨((congrArg Market.rawBasisLong hMClk).trans data.balLong.2).symm, rfl⟩
  have hRawS3Load : Leg.get_rawBasis (legPtrAt pL 0) sA3 = .ok qty sA3 :=
    (loadU64_ok_iff ..).mpr ⟨hRawS3.symm, rfl⟩
  refine ⟨t, ?_, hBPre3.trans hB4, hDt, hMt, hHLt, hHCt, hLLt, hLCt, hLLot, hLCot⟩
  unfold Core.Kernels.tradeCore
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨hA0.symm, rfl⟩)
    (bind_step ((loadU8_ok_iff ..).mpr ⟨hA8.symm, rfl⟩)
      (bind_step ((loadU8_ok_iff ..).mpr ⟨hA9.symm, rfl⟩)
        (bind_step ((loadU64_ok_iff ..).mpr ⟨hA16.symm, rfl⟩)
          (bind_step ((loadU64_ok_iff ..).mpr ⟨hA24.symm, rfl⟩)
            (bind_step ((loadU64_ok_iff ..).mpr ⟨hA32.symm, rfl⟩)
              (bind_step (guard hPosB) (bind_step (fieldRun Market.status hM)
                (bind_step hClk (bind_step (fieldRun Market.marketId hMClk) ?_)))))))))
  rw [ite_eq_right (by decide : ¬ (((2 : UInt8) == 0) = true)),
    ite_eq_right (by decide : ¬ (((2 : UInt8) == 1) = true)),
    ite_eq_left (by decide : (((2 : UInt8) == 2 || (2 : UInt8) == 3) = true))]
  refine bind_step (guard (by simp [data.active])) ?_
  rw [ite_eq_left (beq_iff_eq.mpr data.active)]
  refine bind_step hFresh ?_
  rw [ite_eq_left (by decide : ((2 : UInt8) == 2) = true),
    ite_eq_left (by decide : ((2 : UInt8) == 2) = true),
    ite_eq_left (by decide : ((2 : UInt8) == 2) = true)]
  refine bind_step hOiLoad (bind_step hRawLoad (bind_step (guard (by simp [hPosB]))
    (bind_step hFindSell (bind_step (guard (by decide)) (bind_step hReqMkt
      (bind_step hSideSell (bind_step (guard (by decide)) (bind_step hAlC
        (bind_step ((loadU8_ok_iff ..).mpr ⟨hSideC.symm, rfl⟩)
          (bind_step (guard (show (SIDE_FLAT == SIDE_FLAT || SIDE_FLAT == SIDE_LONG) = true from by decide))
            (bind_step hSetL (bind_step hSetC (bind_step hRawS3Load
              (bind_step (sideCapAndRedU64_bal data.qtyPos sA3) ?_))))))))))))))
  rw [UInt64.sub_self, ite_eq_right (UInt64.lt_irrefl 0)]
  dsimp only
  refine bind_step hDeb ?_
  rw [ite_eq_left (by decide : ((2 : UInt8) == 2) = true)]
  refine bind_step hSpr (bind_step (fieldRun Market.markPrice hM1)
    (bind_step (fieldRun Market.tradeFeeBps hM1) (bind_step hFeeRun (hFeeBlk hTail))))

#print axioms tradeCore_close_long_handoff_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseBody."

end Percolator.Verify.TypedTradeCloseBody

import Percolator.Verify.TypedTradeClosePhases
import LeanSVM.Verify.Hygiene

/-!
Tail phase of constructive `Core.Kernels.tradeCore` (`mode = 2`, Long→Long hand-off close):
credits buyer `pC` Long slot 0 (restoring `activeLegs`), verifies buyer IM (`run_im_bal_slot0`),
skips seller IM (`execPrice = markPrice`), and runs no-op `freeLegIfEmpty` on seller (since
deferred `posPnl > 0`).
-/

namespace Percolator.Verify.TypedTradeCloseCredit

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.TypedTradeOpenStep
open Percolator.Verify.TypedTradeOpenPhases Percolator.Verify.TypedTradeCloseStep

/-- Phase 2 of `tradeCore` (`mode = 2`): credits buyer `pC` Long slot 0 (restoring `activeLegs`),
verifies buyer IM (`run_im_bal_slot0`), skips seller IM (`execPrice = markPrice`), and runs no-op
`freeLegIfEmpty` on seller (since deferred `posPnl > 0`). -/
theorem close_mode2_credit_im_free {d m pL pC mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pC)
    {qty curSlot : UInt64} {sArgs s : SvmState} {D : Dex} {M : Market} {HL HC : PortfolioHeader}
    {LL : Leg} {mktKey : Pubkey}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelowPre : Below sArgs s (QuadWall d m pL pC))
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pC) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (room : StackRoom s 400)
    (data : CloseMode2Data D M HL HC LL mktKey qty curSlot)
    (hD : Dex.read s d = closedDex D (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)))
    (hM : Market.read s m =
      { M with
        totalPosPnl := M.totalPosPnl + winGain LL M
        activeLegs := M.activeLegs - 1
        rewardAccrued := M.rewardAccrued + UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) })
    (hHL : PortfolioHeader.read s pL = closedSellerHdr HL LL)
    (hHC : PortfolioHeader.read s pC =
      { HC with capital := HC.capital - UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) })
    (hLL0 : Leg.read s (legPtrAt pL 0) = closedSellerLeg LL M curSlot)
    (hLC0 : Leg.read s (legPtrAt pC 0) =
      { allocFlatLeg M.marketId mktKey with
        lastRefreshSlot := curSlot
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 })
    (hLLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt pL j) = zeroLeg)
    (hLCo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt pC j) = zeroLeg) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t,
      (do
        creditLegRaw m pC 0 SIDE_LONG qty curSlot
        requirePortfolioIm pC (STACK_MEM_HI - 48) curSlot
        if M.markPrice != 0 && M.markPrice != M.markPrice then
          let sellerPaid := ((2 : UInt8) == 2 && M.markPrice < M.markPrice) ||
            ((2 : UInt8) == 3 && M.markPrice > M.markPrice)
          if sellerPaid then
            requirePortfolioIm pL (STACK_MEM_HI - 48) curSlot
        freeLegIfEmpty pL 0) s = .ok () t ∧
      Below s t (QuadWall d m pL pC) ∧
      Dex.read t d = closedDex D fee ∧ Market.read t m = closedMkt M LL fee ∧
      PortfolioHeader.read t pL = closedSellerHdr HL LL ∧
      PortfolioHeader.read t pC = openedHdr HC fee mm im ∧
      Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot ∧
      Leg.read t (legPtrAt pC 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pC j) = zeroLeg) := by
  let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
  let M0 : Market :=
    { M with
      totalPosPnl := M.totalPosPnl + winGain LL M
      activeLegs := M.activeLegs - 1
      rewardAccrued := M.rewardAccrued + fee }
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit]
  have hSubAct : (M.activeLegs - 1).toNat = M.activeLegs.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr data.actGe1)
  have hActBack : M.activeLegs - 1 + 1 = M.activeLegs := UInt64.toNat_inj.mp (by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hLt := M.activeLegs.toNat_lt
    have hG := data.actGe1
    rw [u64_add_toNat_noWrap (by omega), hSubAct]
    omega)
  have hActFit : (M.activeLegs - 1).toNat + 1 < 2 ^ 64 := by
    have hLt := M.activeLegs.toNat_lt
    have hG := data.actGe1
    omega
  obtain ⟨s1, hCrC, hB1s, st1, hD1, hM1, hHC1, hHL1, hLC1, hLCo1, hLL1⟩ :=
    credit_bal_slot0_quad (quadSymm qf) (M := M) (M0 := M0) (side := SIDE_LONG) (by decide) data.qtyPos
      hFeeNat data.capCGeFee data.notFit data.mmFit data.imFit data.mmLeCapC data.buyer0 hActFit
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨data.balLong.1, data.balLong.2⟩ (room.mono (by omega)) hD hM hHC hLC0
  have hB1 : Below s s1 (QuadWall d m pL pC) := hB1s.weaken fun _ h => by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hM1Rd : Market.read s1 m = closedMkt M LL fee :=
    hM1.trans (by simp [M0, closedMkt, hActBack])
  have hRm1 : StackRoom s1 360 := st1.room_after room
  have hBArgs1 : Below sArgs s1 (QuadWall d m pL pC) := hBelowPre.trans hB1
  obtain ⟨t, hImRunC, hB2, -⟩ := run_im_opened_slot0 qf (Or.inr rfl) (by decide) data.qtyPos
    hSpArgs hBArgs1 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta hM1Rd hHC1 hLC1
    (fun j hj hne => (hLCo1 j hj hne).trans (hLCo j hj hne)) hMagic data.fresh
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨data.balLong.1, data.balLong.2⟩ data.notFit hFeeNat
    data.mmFit data.imFit data.capCGeFee data.mmLeCapC data.imLeCapC (hRm1.mono (by omega))
  have hQ2 := MemBelowBoundOr.quad_unchanged qf hRm1.2 hB2.1
  have hLLt0 : Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot :=
    (hQ2.2.2.2.2.1 0 (by decide)).trans ((hLL1 0 (by decide)).trans hLL0)
  have hFree : freeLegIfEmpty pL 0 t = .ok () t := freeLegIfEmpty_posPnl_noop hLLt0 (by
    change 0 < (LL.posPnl + winGain LL M).toNat
    rw [data.sellerLeg.2.2.2.2.2.1, UInt64.zero_add]
    exact data.winPnlPos)
  refine ⟨t, ?_, hB1.trans (hB2.weaken fun _ h => h.elim),
    hQ2.1.trans hD1, hQ2.2.1.trans hM1Rd, hQ2.2.2.1.trans (hHL1.trans hHL), hQ2.2.2.2.1.trans hHC1,
    hLLt0, (hQ2.2.2.2.2.2.1 0 (by decide)).trans hLC1,
    fun j hj hne => (hQ2.2.2.2.2.1 j hj).trans ((hLL1 j hj).trans (hLLo j hj hne)),
    fun j hj hne => (hQ2.2.2.2.2.2.1 j hj).trans ((hLCo1 j hj hne).trans (hLCo j hj hne))⟩
  refine bind_step hCrC (bind_step hImRunC ?_)
  rw [ite_eq_right (by simp [bne])]
  exact hFree

#print axioms close_mode2_credit_im_free

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseCredit."

end Percolator.Verify.TypedTradeCloseCredit

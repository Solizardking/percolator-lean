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
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedLiqMode1Exists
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
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  let M0 : Market :=
    { M with
      totalPosPnl := M.totalPosPnl + winGain LL M
      activeLegs := M.activeLegs - 1
      rewardAccrued := M.rewardAccrued + fee }
  let M1 : Market := { M0 with activeLegs := M0.activeLegs + 1 }
  let HC0 : PortfolioHeader := { HC with capital := HC.capital - fee }
  let flat := { allocFlatLeg M.marketId mktKey with
    lastRefreshSlot := curSlot
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }
  let L1C : Leg := { flat with
    side := SIDE_LONG, entryK := if SIDE_LONG = SIDE_LONG then M0.kLong else M0.kShort, rawBasis := qty }
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit]
  have hMmNat : mm.toNat = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.mmFit]
  have hImNat : im.toNat = balMarginNat qty M.markPrice M.imBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.imFit]
  have hCapCSub : (HC.capital - fee).toNat = HC.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeNat.symm ▸ data.capCGeFee))
  have hActBack : M.activeLegs - 1 + 1 = M.activeLegs := UInt64.toNat_inj.mp (by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hLe : (1 : UInt64) ≤ M.activeLegs := UInt64.le_iff_toNat_le.mpr data.actGe1
    have hSub : (M.activeLegs - 1).toNat = M.activeLegs.toNat - 1 := UInt64.toNat_sub_of_le _ _ hLe
    have hLt := M.activeLegs.toNat_lt
    have hG := data.actGe1
    rw [u64_add_toNat_noWrap (by omega), hSub]
    omega)
  have hActFit : (M.activeLegs - 1).toNat + 1 < 2 ^ 64 := by
    have hLe : (1 : UInt64) ≤ M.activeLegs := UInt64.le_iff_toNat_le.mpr data.actGe1
    have hSub : (M.activeLegs - 1).toNat = M.activeLegs.toNat - 1 := UInt64.toNat_sub_of_le _ _ hLe
    have hLt := M.activeLegs.toNat_lt
    have hG := data.actGe1
    omega
  have hSideC : L1C.side ≠ SIDE_FLAT := show SIDE_LONG ≠ SIDE_FLAT from by decide
  have hBalC : (if L1C.side = SIDE_LONG then M1.oiLong else M1.oiShort) = L1C.rawBasis ∧
      (if L1C.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort) = L1C.rawBasis := by
    refine ⟨?_, ?_⟩
    · change M.oiLong = qty
      exact data.balLong.1
    · change M.rawBasisLong = qty
      exact data.balLong.2
  have hMmC := newMarginNat_bal_eq L1C M1 M1.mmBps hSideC data.qtyPos hBalC
  have hImC := newMarginNat_bal_eq L1C M1 M1.imBps hSideC data.qtyPos hBalC
  have hSyncC : SyncFits L1C M1 HC0 :=
    syncFits_bal_open hSideC data.qtyPos hBalC data.notFit data.mmFit data.imFit ⟨rfl, rfl, rfl⟩ data.buyer0
  have cC0 : Ctx s s d m pC (legPtrAt pC 0) (closedDex D fee) M0 HC0 flat := ⟨hD, hM, hHC, hLC0, .refl s _⟩
  obtain ⟨s1, hCrC, st1, cC1⟩ := creditLegRaw_flat0_exists qf.pfS SIDE_LONG qty curSlot cC0
    (room.mono (by omega)) rfl rfl rfl rfl rfl data.buyer0 (by decide) data.qtyPos hActFit
    ⟨hSyncC, hMmC.symm ▸ (by change _ ≤ (HC.capital - fee).toNat
                             rw [hCapCSub, hFeeNat]
                             exact data.mmLeCapC)⟩
  obtain ⟨-, -, -, -, hOthC1, hMp1, -, -⟩ := creditLegRaw_pres qf.pfS (by decide) SIDE_LONG qty curSlot
    (hLC0.symm ▸ (by decide : (1 : UInt8) ≠ 0)) (room.mono (by omega)) hCrC
  have hB1 : Below s s1 (QuadWall d m pL pC) := below_mpS hMp1 st1.2
  obtain ⟨hHL1, hLL1, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr (quadSymm qf) room.2 (hMp1.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  have hM1Rd : Market.read s1 m = closedMkt M LL fee :=
    cC1.rm.trans (by simp [M0, closedMkt, hActBack])
  have hHC1Eq : PortfolioHeader.read s1 pC = openedHdr HC fee mm im := by
    rw [cC1.rh]
    change { HC0 with
      capital := HC0.capital - UInt64.ofNat (newMarginNat L1C M1 M1.mmBps)
      totalLockedMm := UInt64.ofNat (newMarginNat L1C M1 M1.mmBps)
      totalMm := UInt64.ofNat (newMarginNat L1C M1 M1.mmBps)
      totalIm := UInt64.ofNat (newMarginNat L1C M1 M1.imBps) } = _
    rw [hMmC, hImC]
    rfl
  have hLC1_0 : Leg.read s1 (legPtrAt pC 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot := by
    rw [cC1.rl]
    change { L1C with
      cachedMm := UInt64.ofNat (newMarginNat L1C M1 M1.mmBps)
      cachedIm := UInt64.ofNat (newMarginNat L1C M1 M1.imBps)
      lastRefreshSlot := curSlot, bankruptMark := 0
      postOracle := if (M0.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := UInt64.ofNat (newMarginNat L1C M1 M1.mmBps) } = _
    rw [hMmC, hImC]
    rfl
  have hCapAddC : (HC.capital - fee - mm).toNat + mm.toNat = HC.capital.toNat - fee.toNat := by
    have hLe : mm ≤ HC.capital - fee := UInt64.le_iff_toNat_le.mpr (by
      rw [hCapCSub, hMmNat, hFeeNat]
      exact data.mmLeCapC)
    rw [UInt64.toNat_sub_of_le _ _ hLe, hCapCSub]
    have hGe := UInt64.le_iff_toNat_le.mp hLe
    rw [hCapCSub] at hGe
    omega
  have hRm1 : StackRoom s1 360 := st1.room_after room
  have hBArgs1 : Below sArgs s1 (QuadWall d m pL pC) := hBelowPre.trans hB1
  have hMeta1 := hMeta s1 hBArgs1
  obtain ⟨t, hImRunC, hB2, -⟩ := run_im_bal_slot0 qf (Or.inr rfl) (by decide) data.qtyPos
    hSpArgs hBArgs1 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta1.1 hMeta1.2.1 hMeta1.2.2
    hM1Rd hHC1Eq hLC1_0 (fun j hj hne => (hOthC1 j hj hne).trans (hLCo j hj hne))
    hMagic data.fresh ⟨data.balLong.1, data.balLong.2⟩ data.notFit hMmNat hImNat ⟨rfl, rfl, rfl⟩
    (by change (HC.capital - fee - mm).toNat + mm.toNat < 2 ^ 64
        rw [hCapAddC]
        have := HC.capital.toNat_lt
        omega)
    (by change im.toNat ≤ (HC.capital - fee - mm).toNat + mm.toNat
        rw [hCapAddC, hImNat, hFeeNat]
        exact data.imLeCapC) (hRm1.mono (by omega))
  have hQ2 := MemBelowBoundOr.quad_unchanged qf hRm1.2 hB2.1
  have hLLt0 : Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot :=
    (hQ2.2.2.2.2.1 0 (by decide)).trans ((hLL1 0 (by decide)).trans hLL0)
  have hFree : freeLegIfEmpty pL 0 t = .ok () t := freeLegIfEmpty_posPnl_noop hLLt0 (by
    change 0 < (LL.posPnl + winGain LL M).toNat
    rw [data.sellerLeg.2.2.2.2.2.1, UInt64.zero_add]
    exact data.winPnlPos)
  refine ⟨t, ?_, hB1.trans (hB2.weaken fun _ h => h.elim),
    hQ2.1.trans cC1.rd, hQ2.2.1.trans hM1Rd, hQ2.2.2.1.trans (hHL1.trans hHL), hQ2.2.2.2.1.trans hHC1Eq,
    hLLt0, (hQ2.2.2.2.2.2.1 0 (by decide)).trans hLC1_0,
    fun j hj hne => (hQ2.2.2.2.2.1 j hj).trans ((hLL1 j hj).trans (hLLo j hj hne)),
    fun j hj hne => (hQ2.2.2.2.2.2.1 j hj).trans ((hOthC1 j hj hne).trans (hLCo j hj hne))⟩
  refine bind_step hCrC (bind_step hImRunC ?_)
  rw [ite_eq_right (by simp [bne])]
  exact hFree

#print axioms close_mode2_credit_im_free

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseCredit."

end Percolator.Verify.TypedTradeCloseCredit

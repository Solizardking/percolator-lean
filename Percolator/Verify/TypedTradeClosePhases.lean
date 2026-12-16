import Percolator.Verify.TypedTradeCloseStep
import LeanSVM.Verify.Hygiene

/-!
Phase 1 of constructive `Core.Kernels.tradeCore` (`mode = 2`, Long→Long hand-off close
with deferred winner PnL): allocates buyer slot 0, settles winning Long seller (deferring
`posPnl` into `posPnl`/`totalPosPnl`), settles flat buyer, runs `debitLegRaw` on seller
(releasing locked MM to free capital), and runs no-op `applyExecSpread` at mark.
-/

namespace Percolator.Verify.TypedTradeClosePhases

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

/-- Phase 1 of `tradeCore` (`mode = 2`): allocates buyer slot 0, settles winning Long seller
(with deferred `posPnl`), settles flat buyer, debits seller full Long (releasing `lockedMm`),
and runs no-op `applyExecSpread` at mark. -/
theorem close_mode2_alloc_settle_debit {d m pL pC mktKeyPtr : Ptr} (qf : QuadFrame d m pL pC)
    {qty curSlot : UInt64} {s : SvmState} {D : Dex} {M : Market} {HL HC : PortfolioHeader}
    {LL : Leg} {mktKey : Pubkey}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hHL : PortfolioHeader.read s pL = HL) (hHC : PortfolioHeader.read s pC = HC)
    (hLL0 : Leg.read s (legPtrAt pL 0) = LL)
    (hLLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt pL j) = zeroLeg)
    (hLC : ∀ j : UInt64, j.toNat < 8 → Leg.read s (legPtrAt pC j) = zeroLeg)
    (hMkSpan : SpanValid mktKeyPtr 32)
    (hMkDisjC : spansDisjoint mktKeyPtr 32 pC PflOff.size)
    (hMkVal : readPubkey s mktKeyPtr = mktKey)
    (room : StackRoom s 200) (data : CloseMode2Data D M HL HC LL mktKey qty curSlot) :
    let M1 := { M with totalPosPnl := M.totalPosPnl + winGain LL M }
    let M2 := { M1 with activeLegs := M.activeLegs - 1 }
    let flatC := { allocFlatLeg M.marketId mktKey with
      lastRefreshSlot := curSlot
      postOracle := if (M1.lastOracleSlot == curSlot) = true then 1 else 0 }
    ∃ s1 s2 s3 t,
      findOrAllocLegSlot pC mktKeyPtr M.marketId s = .ok 0 s1 ∧
      (Leg.read s1 (legPtrAt pC 0)).side = SIDE_FLAT ∧
      settleAndRefreshLeg d m pL 0 curSlot false s1 = .ok 0 s2 ∧
      settleAndRefreshLeg d m pC 0 curSlot false s2 = .ok 0 s3 ∧
      (Leg.read s3 (legPtrAt pL 0)).rawBasis = qty ∧
      debitLegRaw m pL 0 qty curSlot s3 = .ok () t ∧
      applyExecSpread m pC pL qty M.markPrice true t = .ok () t ∧
      Below s t (QuadWall d m pL pC) ∧ StackStep s t 48 ∧
      Dex.read t d = D ∧ Market.read t m = M2 ∧
      PortfolioHeader.read t pL = closedSellerHdr HL LL ∧ PortfolioHeader.read t pC = HC ∧
      Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot ∧
      Leg.read t (legPtrAt pC 0) = flatC ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pC j) = zeroLeg) := by
  dsimp only
  let M1 := { M with totalPosPnl := M.totalPosPnl + winGain LL M }
  let L1 := { LL with entryK := kSideOf LL M, posPnl := LL.posPnl + winGain LL M }
  have cC0 : Ctx s s d m pC (legPtrAt pC 0) D M HC zeroLeg :=
    ⟨hD, hM, hHC, hLC 0 (by decide), MemStackOr.refl s _⟩
  obtain ⟨s1, hAlC, sp1, cC1⟩ := findOrAllocLegSlot_empty0_exists qf.pfS cC0
    (fun j hj => (congrArg Leg.active (hLC j hj)).trans rfl) mktKeyPtr hMkSpan hMkDisjC M.marketId
  obtain ⟨-, -, -, hOthC1, -, hMem1, -, -⟩ := findOrAllocLegSlot_pres qf.pfS mktKeyPtr M.marketId hAlC
  have hTri1 : MemBelowSpOr s s1 (TriWall d m pC) := hMem1.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)
  obtain ⟨hHL1, hLL1, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) room.2 hTri1
  have hLC1_0 : Leg.read s1 (legPtrAt pC 0) = allocFlatLeg M.marketId mktKey := hMkVal ▸ cC1.rl
  have hLL1_0 : Leg.read s1 (legPtrAt pL 0) = LL := (hLL1 0 (by decide)).trans hLL0
  have hRm1 : StackRoom s1 200 := room.of_sp_eq sp1
  have hSideL : LL.side ≠ SIDE_FLAT := by
    rw [data.sellerLeg.2.1]
    decide
  have hRawL : 0 < LL.rawBasis.toNat := by
    rw [data.sellerLeg.2.2.2.2.1]
    exact data.qtyPos
  have hKSide : kSideOf LL M = M.kLong := by
    unfold TypedGeneralLiveness.kSideOf
    rw [data.sellerLeg.2.1]
    rfl
  have hSyncL : SyncFits L1 M1 HL := by
    have hBal : (if L1.side = SIDE_LONG then M1.oiLong else M1.oiShort) = L1.rawBasis ∧
        (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort) = L1.rawBasis := by
      change (if LL.side = SIDE_LONG then M.oiLong else M.oiShort) = LL.rawBasis ∧
        (if LL.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = LL.rawBasis
      rw [data.sellerLeg.2.1, ite_eq_left rfl, data.sellerLeg.2.2.2.2.1]
      exact data.balLong
    exact syncFits_bal_existing hSideL hRawL hBal
      (by change (LL.rawBasis.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64
          rw [data.sellerLeg.2.2.2.2.1]
          exact data.notFit)
      (by change balMarginNat LL.rawBasis M.markPrice M.mmBps M.minMm < 2 ^ 64
          rw [data.sellerLeg.2.2.2.2.1]
          exact data.mmFit)
      (by change balMarginNat LL.rawBasis M.markPrice M.imBps M.minMm < 2 ^ 64
          rw [data.sellerLeg.2.2.2.2.1]
          exact data.imFit)
      ⟨data.sellerLeg.2.2.2.2.2.2.1, data.sellerLeg.2.2.2.2.2.2.2.1, data.sellerLeg.2.2.2.2.2.2.2.2⟩
      (data.sellerLeg.2.2.2.2.2.2.2.2 ▸ data.sellerCapFit)
  have cL1 : Ctx s1 s1 d m pL (legPtrAt pL 0) D M HL LL :=
    ⟨cC1.rd, cC1.rm, hHL1.trans hHL, hLL1_0, MemStackOr.refl s1 _⟩
  obtain ⟨s2, hSetL, st2, cL2, hLF⟩ := settleAndRefreshLeg_winDeferred0_exists qf.pfL curSlot cL1
    (hRm1.mono (by omega)) data.active data.zeroPool.1 data.zeroPool.2 hSideL hRawL
    (hKSide.symm ▸ data.winUp) data.winPos hSyncL
  have hFr2 := settleAndRefreshLeg_frame qf.pfL (by decide : (0 : UInt64).toNat < 8)
    (hRm1.mono (by omega)) hSetL
  obtain ⟨hHC2, hLC2, -, -⟩ := pfl_unchanged_of_memBelowSpOr qf hRm1.2 hFr2.mem
  have hOthL2 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s2 (legPtrAt pL j) = zeroLeg := by
    intro j hj hne
    have hP := (settleAndRefreshLeg_pres qf.pfL (by decide) curSlot
      (hLL1_0.symm ▸ data.sellerLeg.1) (hRm1.mono (by omega)) hSetL).2.2.2.2.1 j hj hne
    exact hP.trans ((hLL1 j hj).trans (hLLo j hj hne))
  have hRm2 : StackRoom s2 152 := st2.room_after hRm1
  have cC2 : Ctx s2 s2 d m pC (legPtrAt pC 0) D M1 HC (allocFlatLeg M.marketId mktKey) :=
    ⟨cL2.rd, cL2.rm, hHC2.trans cC1.rh, (hLC2 0 (by decide)).trans hLC1_0, MemStackOr.refl s2 _⟩
  obtain ⟨s3, hSetC, sp3, cC3⟩ := settleAndRefreshLeg_flat0_exists qf.pfS curSlot cC2 rfl rfl rfl rfl rfl rfl
  have hFr3 := settleAndRefreshLeg_frame qf.pfS (by decide : (0 : UInt64).toNat < 8)
    (hRm2.mono (by omega)) hSetC
  obtain ⟨hHL3, hLL3, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) hRm2.2 hFr3.mem
  have hOthC3 : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s3 (legPtrAt pC j) = zeroLeg := by
    intro j hj hne
    have hActC : (Leg.read s2 (legPtrAt pC 0)).active ≠ 0 :=
      ((hLC2 0 (by decide)).trans hLC1_0).symm ▸ (by decide : (1 : UInt8) ≠ 0)
    have hP := (settleAndRefreshLeg_pres qf.pfS (by decide) curSlot hActC
      (hRm2.mono (by omega)) hSetC).2.2.2.2.1 j hj hne
    exact hP.trans ((hLC2 j hj).trans ((hOthC1 j hj hne).trans (hLC j hj)))
  have hRm3 : StackRoom s3 152 := hRm2.of_sp_eq sp3
  let nM := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
  let rb := lockRebal L1.lockedMm nM HL.capital HL.totalLockedMm
  have hRbEq : rb.2.2 = rb.1 := UInt64.toNat_inj.mp (by
    have h2 := hLF.2
    change rb.2.2.toNat + LL.lockedMm.toNat = HL.totalLockedMm.toNat + rb.1.toNat at h2
    rw [data.sellerLeg.2.2.2.2.2.2.2.2] at h2
    omega)
  have hRbSum : rb.2.1.toNat + rb.1.toNat = HL.capital.toNat + LL.lockedMm.toNat := by
    have h1 := hLF.1
    change rb.2.1.toNat + rb.2.2.toNat = HL.capital.toNat + HL.totalLockedMm.toNat at h1
    rw [hRbEq, ← data.sellerLeg.2.2.2.2.2.2.2.2] at h1
    exact h1
  have hCapAddEq : rb.2.1 + rb.1 = HL.capital + LL.lockedMm := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (hRbSum.symm ▸ data.sellerCapFit),
      u64_add_toNat_noWrap data.sellerCapFit, hRbSum])
  have cL3 : Ctx s3 s3 d m pL (legPtrAt pL 0) D M1 _ _ :=
    ⟨cC3.rd, cC3.rm, hHL3.trans cL2.rh, (hLL3 0 (by decide)).trans cL2.rl, MemStackOr.refl s3 _⟩
  obtain ⟨t, hDeb, sp4, cL4⟩ := debitLegRaw_full0_exists qf.pfL curSlot cL3 data.actGe1
    (by change rb.1.toNat ≤ rb.2.2.toNat
        rw [hRbEq]
        exact Nat.le_refl _)
    (by change rb.2.1.toNat + rb.1.toNat < 2 ^ 64
        rw [hRbSum]
        exact data.sellerCapFit)
  have hDebQty : debitLegRaw m pL 0 qty curSlot s3 = .ok () t :=
    data.sellerLeg.2.2.2.2.1 ▸ hDeb
  obtain ⟨-, -, -, -, hOthL4, hMp4, -, -⟩ := debitLegRaw_pres qf.pfL (by decide) qty curSlot
    (by rw [hLL3 0 (by decide), cL2.rl]
        exact data.sellerLeg.1) (hRm3.mono (by omega)) hDebQty
  obtain ⟨hHC4, hLC4, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr qf hRm3.2 (hMp4.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  have hHL4Eq : PortfolioHeader.read t pL = closedSellerHdr HL LL := by
    rw [cL4.rh]
    change { HL with
      totalMm := if (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0) + nM ≥ nM then _ else 0
      totalIm := _
      capital := rb.2.1 + rb.1
      totalLockedMm := rb.2.2 - rb.1 } = _
    have hMm0 : (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0) = 0 := by
      rw [data.sellerLeg.2.2.2.2.2.2.1, ite_eq_left (UInt64.le_refl _), UInt64.sub_self]
    have hIm0 : (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0) = 0 := by
      rw [data.sellerLeg.2.2.2.2.2.2.2.1, ite_eq_left (UInt64.le_refl _), UInt64.sub_self]
    simp only [hMm0, hIm0, UInt64.zero_add, UInt64.le_refl, ↓reduceIte, UInt64.sub_self, hRbEq, hCapAddEq]
    rfl
  have hLL4Eq : Leg.read t (legPtrAt pL 0) = closedSellerLeg LL M curSlot := by
    rw [cL4.rl]
    simp only [hKSide, M1, closedSellerLeg]
  have hSpr : applyExecSpread m pC pL qty M.markPrice true t = .ok () t :=
    applyExecSpread_at_mark (M := { M1 with activeLegs := M1.activeLegs - 1 }) cL4.rm
  have hB1 : Below s s1 (QuadWall d m pL pC) := below_triS hTri1 (sp1 ▸ Nat.le_refl _)
  have hB2 : Below s1 s2 (QuadWall d m pL pC) := below_triL hFr2.mem hFr2.stack.2
  have hB3 : Below s2 s3 (QuadWall d m pL pC) := below_triS hFr3.mem hFr3.stack.2
  have hB4 : Below s3 t (QuadWall d m pL pC) := below_mpL hMp4 (sp4 ▸ Nat.le_refl _)
  have hStAll : StackStep s t 48 := by
    refine ⟨?_, ?_⟩
    · rw [sp4, sp3]
      have h1 := st2.1
      rw [sp1] at h1
      exact h1
    · rw [sp4, sp3]
      have h2 := st2.2
      rw [sp1] at h2
      exact h2
  have hRawS3 : (Leg.read s3 (legPtrAt pL 0)).rawBasis = qty := by
    rw [hLL3 0 (by decide), cL2.rl]
    exact data.sellerLeg.2.2.2.2.1
  exact ⟨s1, s2, s3, t, hAlC, congrArg Leg.side hLC1_0, hSetL, hSetC, hRawS3,
    hDebQty, hSpr, ((hB1.trans hB2).trans hB3).trans hB4, hStAll,
    cL4.rd, cL4.rm, hHL4Eq, hHC4.trans cC3.rh, hLL4Eq, (hLC4 0 (by decide)).trans cC3.rl,
    fun j hj hne => (hOthL4 j hj hne).trans ((hLL3 j hj).trans (hOthL2 j hj hne)),
    fun j hj hne => (hLC4 j hj).trans (hOthC3 j hj hne)⟩

#print axioms close_mode2_alloc_settle_debit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeClosePhases."

end Percolator.Verify.TypedTradeClosePhases

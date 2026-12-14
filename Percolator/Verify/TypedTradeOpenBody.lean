import Percolator.Verify.TypedTradeOpenCredit
import LeanSVM.Verify.Hygiene

/-!
Complete constructive execution of `Core.Kernels.tradeCore` (`mode = 0`) opening a balanced
Long/Short pair (`qty > 0`, `execPrice = M.markPrice`, `fundingCfg = 0`) on an empty active
market from two flat portfolios, supporting arbitrary `tradeFeeBps` (`fee ≥ 0`).
-/

namespace Percolator.Verify.TypedTradeOpenBody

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
open Percolator.Verify.TypedTradeOpenPhases Percolator.Verify.TypedTradeOpenCredit

/-- Complete constructive execution of `Core.Kernels.tradeCore` (`mode = 0`) from `sArgs`
produced by `handleTrade_prefix_run`. -/
theorem tradeCore_open_mode0_exists {d m pL pS mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pS)
    {qty curSlot : UInt64} {sArgs : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {mktKey : Pubkey}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88) (hSlotArgs : sArgs.slot = curSlot)
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hA0 : sArgs.readU64 (STACK_MEM_HI - 88 + 0) = AccountView.keyPtr mktSlot)
    (hA8 : sArgs.readU8 (STACK_MEM_HI - 88 + 8) = 0)
    (hA9 : sArgs.readU8 (STACK_MEM_HI - 88 + 9) = 1)
    (hA16 : sArgs.readU64 (STACK_MEM_HI - 88 + 16) = qty)
    (hA24 : sArgs.readU64 (STACK_MEM_HI - 88 + 24) = M.markPrice)
    (hA32 : sArgs.readU64 (STACK_MEM_HI - 88 + 32) = STACK_MEM_HI - 48)
    (hMkSpan : SpanValid (AccountView.keyPtr mktSlot) 32)
    (hMkDisjL : spansDisjoint (AccountView.keyPtr mktSlot) 32 pL PflOff.size)
    (hMkDisjS : spansDisjoint (AccountView.keyPtr mktSlot) 32 pS PflOff.size)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pS) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hD : Dex.read sArgs d = D) (hM : Market.read sArgs m = M)
    (hHL : PortfolioHeader.read sArgs pL = HL) (hHS : PortfolioHeader.read sArgs pS = HS)
    (hLL : ∀ j : UInt64, j.toNat < 8 → Leg.read sArgs (legPtrAt pL j) = zeroLeg)
    (hLS : ∀ j : UInt64, j.toNat < 8 → Leg.read sArgs (legPtrAt pS j) = zeroLeg)
    (hMagic : M.magic = MAGIC_MARKET) (data : OpenMode0Data D M HL HS qty curSlot) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.Kernels.tradeCore d m pL pS (STACK_MEM_HI - 88) sArgs = .ok () t ∧
      Below sArgs t (QuadWall d m pL pS) ∧
      Dex.read t d = openedDex D fee ∧ Market.read t m = openedMkt M qty fee ∧
      PortfolioHeader.read t pL = openedHdr HL fee mm im ∧
      PortfolioHeader.read t pS = openedHdr HS fee mm im ∧
      Leg.read t (legPtrAt pL 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot ∧
      Leg.read t (legPtrAt pS 0) = openedLeg M mktKey SIDE_SHORT qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pS j) = zeroLeg) := by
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
  have hBClk : Below sArgs sClk (QuadWall d m pL pS) :=
    ⟨memClk.weaken (Nat.le_refl _) fun _ h => h.elim, stClk.2⟩
  have hQClk := MemBelowBoundOr.quad_unchanged qf hRmArgs.2 memClk
  have hRmClk : StackRoom sClk 3960 := stClk.room_after hRmArgs
  obtain ⟨sA1, sA2, sA3, s1, hAlL, hAlS, hSideL, hSideS, hSetL, hSetS, hSpr,
      hB1, sp1, hD1, hM1, hHL1, hHS1, hLL1, hLS1, hLLo1, hLSo1⟩ :=
    open_mode0_alloc_settle qf (hQClk.1.trans hD) (hQClk.2.1.trans hM) (hQClk.2.2.1.trans hHL)
      (hQClk.2.2.2.1.trans hHS) (fun j hj => (hQClk.2.2.2.2.1 j hj).trans (hLL j hj))
      (fun j hj => (hQClk.2.2.2.2.2.1 j hj).trans (hLS j hj)) hMkSpan hMkDisjL hMkDisjS
      (hMeta sClk hBClk).1 (hRmClk.mono (by omega))
  have hRm1 : StackRoom s1 3960 := hRmClk.of_sp_eq sp1
  have hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt data.notionalOk (by decide)
  obtain ⟨nNot, s2, hNotRun, hNotV, -, st2, -, -⟩ :=
    mulDiv64Ceil_succeeds_full qty M.markPrice POS_SCALE s1 (by decide) hNotFit (hRm1.mono (by omega))
  have hB2 := mulDiv64Ceil_below (hRm1.mono (by decide : 8 ≤ 3960)).1 hNotRun
  have hQ2 := MemBelowBoundOr.quad_unchanged qf hRm1.2 hB2.1
  have hRm2 : StackRoom s2 3952 := st2.room_after hRm1
  obtain ⟨s3, hFeeRun, hB3, st3⟩ := computeMarginReq_below (qty := qty) (markPrice := M.markPrice)
    (bps := M.tradeFeeBps) data.qtyPos (hRm2.mono (by omega)) hNotFit data.feeFit
  have hQ3 := MemBelowBoundOr.quad_unchanged qf hRm2.2 hB3.1
  have hRm3 : StackRoom s3 3936 := st3.room_after hRm2
  obtain ⟨s4, hFeeBlk, hB4, sp4, hD4, hM4, hHL4, hHS4, hLL4, hLS4⟩ :=
    open_mode0_fee_block qf (hQ3.1.trans (hQ2.1.trans hD1)) (hQ3.2.1.trans (hQ2.2.1.trans hM1))
      (hQ3.2.2.1.trans (hQ2.2.2.1.trans hHL1)) (hQ3.2.2.2.1.trans (hQ2.2.2.2.1.trans hHS1)) curSlot data
  obtain ⟨s5, hSix, hB5, sp5, hD5, hM5, hHL5, hHS5, hLL5, hLS5⟩ := set_mkt_six qf hD4 hM4 hHL4 hHS4
  have hBPre5 : Below sArgs s5 (QuadWall d m pL pS) :=
    (((((hBClk.trans hB1).trans (hB2.weaken fun _ h => h.elim)).trans
      (hB3.weaken fun _ h => h.elim)).trans hB4).trans hB5)
  obtain ⟨t, hTail, hB6, hDt, hMt, hHLt, hHSt, hLLt, hLSt, hLLot, hLSot⟩ :=
    open_mode0_credit_im qf hSpArgs hBPre5 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta hMagic
      ((hRm3.mono (by omega)).of_sp_eq (sp5.trans sp4)) data hD5 hM5 hHL5 hHS5
      ((hLL5 0 (by decide)).trans ((hLL4 0 (by decide)).trans
        ((hQ3.2.2.2.2.1 0 (by decide)).trans ((hQ2.2.2.2.2.1 0 (by decide)).trans hLL1))))
      ((hLS5 0 (by decide)).trans ((hLS4 0 (by decide)).trans
        ((hQ3.2.2.2.2.2.1 0 (by decide)).trans ((hQ2.2.2.2.2.2.1 0 (by decide)).trans hLS1))))
      (fun j hj hne => (hLL5 j hj).trans ((hLL4 j hj).trans
        ((hQ3.2.2.2.2.1 j hj).trans ((hQ2.2.2.2.2.1 j hj).trans (hLLo1 j hj hne)))))
      (fun j hj hne => (hLS5 j hj).trans ((hLS4 j hj).trans
        ((hQ3.2.2.2.2.2.1 j hj).trans ((hQ2.2.2.2.2.2.1 j hj).trans (hLSo1 j hj hne)))))
  have hFresh : checkOracleFresh m curSlot sClk = .ok () sClk := by
    unfold checkOracleFresh
    exact bind_step (fieldRun Market.lastOracleSlot (hQClk.2.1.trans hM))
      (bind_step (fieldRun Market.maxStaleness (hQClk.2.1.trans hM)) (guard (decide_eq_true data.fresh)))
  have hZAdd : (0 : UInt64).toNat + qty.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero, Nat.zero_add]
    exact qty.toNat_lt
  have hAdd0 : checkedAdd64 0 qty s1 = .ok qty s1 := by
    simpa [UInt64.zero_add] using checkedAdd64_succeeds 0 qty s1 hZAdd
  have hRawAdd0 : checkedAdd64 0 qty s2 = .ok qty s2 := by
    simpa [UInt64.zero_add] using checkedAdd64_succeeds 0 qty s2 hZAdd
  have hNotLe : decide (nNot ≤ MAX_MKT_NOTIONAL) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
    change nNot.toNat ≤ MAX_MKT_NOTIONAL.toNat
    rw [hNotV]
    unfold ceilMulDiv
    exact data.notionalOk))
  have hPosB : decide (qty > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_zero.symm ▸ data.qtyPos))
  refine ⟨t, ?_, hBPre5.trans hB6, hDt, hMt, hHLt, hHSt, hLLt, hLSt, hLLot, hLSot⟩
  unfold Core.Kernels.tradeCore
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨hA0.symm, rfl⟩)
    (bind_step ((loadU8_ok_iff ..).mpr ⟨hA8.symm, rfl⟩)
      (bind_step ((loadU8_ok_iff ..).mpr ⟨hA9.symm, rfl⟩)
        (bind_step ((loadU64_ok_iff ..).mpr ⟨hA16.symm, rfl⟩)
          (bind_step ((loadU64_ok_iff ..).mpr ⟨hA24.symm, rfl⟩)
            (bind_step ((loadU64_ok_iff ..).mpr ⟨hA32.symm, rfl⟩)
              (bind_step (guard hPosB) (bind_step (fieldRun Market.status hM)
                (bind_step hClk (bind_step (fieldRun Market.marketId (hQClk.2.1.trans hM)) ?_)))))))))
  rw [ite_eq_left (by decide : ((0 : UInt8) == 0) = true)]
  refine bind_step (guard (by simp [data.active])) (bind_step hFresh
    (bind_step hAlL (bind_step hAlS (bind_step ((loadU8_ok_iff ..).mpr ⟨hSideL.symm, rfl⟩)
      (bind_step ((loadU8_ok_iff ..).mpr ⟨hSideS.symm, rfl⟩)
        (bind_step (guard (show (SIDE_FLAT == SIDE_FLAT || SIDE_FLAT == SIDE_LONG) = true from by decide))
          (bind_step (guard (show (SIDE_FLAT == SIDE_FLAT || SIDE_FLAT == SIDE_SHORT) = true from by decide))
            (bind_step hSetL (bind_step hSetS (bind_step hSpr
              (bind_step (fieldRun Market.oiLong hM1) (bind_step (fieldRun Market.oiShort hM1)
                (bind_step (fieldRun Market.rawBasisLong hM1) (bind_step (fieldRun Market.rawBasisShort hM1)
                  (bind_step (fieldRun Market.maxOi hM1) ?_)))))))))))))))
  rw [data.empty.1, data.empty.2.1, data.empty.2.2.1, data.empty.2.2.2]
  refine bind_step hAdd0 (bind_step hAdd0 (bind_step (guard (by simp [data.qtyLeMaxOi]))
    (bind_step (fieldRun Market.markPrice hM1) ?_)))
  rw [ite_eq_right (UInt64.lt_irrefl qty)]
  refine bind_step hNotRun (bind_step (guard hNotLe) (bind_step (postAdlRawAddU64_empty qty s2)
    (bind_step (postAdlRawAddU64_empty qty s2) (bind_step hRawAdd0 (bind_step hRawAdd0
      (bind_step (guard (by simp [data.qtyLeMaxRaw]))
        (bind_step (deriveAdlU64_bal qty s2) (bind_step (deriveAdlU64_bal qty s2)
          (bind_step (fieldRun Leg.rawBasis ((hQ2.2.2.2.2.1 0 (by decide)).trans hLL1))
            (bind_step hRawAdd0 (bind_step (fieldRun Leg.rawBasis ((hQ2.2.2.2.2.2.1 0 (by decide)).trans hLS1))
              (bind_step hRawAdd0 (bind_step (legCloseCap_bal data.qtyPos s2)
                (bind_step (legCloseCap_bal data.qtyPos s2)
                  (bind_step (guard (by simp [hPosB]))
                    (bind_step (fieldRun Market.tradeFeeBps (hQ2.2.1.trans hM1))
                      (bind_step hFeeRun (hFeeBlk (hSix hTail)))))))))))))))))))

#print axioms tradeCore_open_mode0_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenBody."

end Percolator.Verify.TypedTradeOpenBody

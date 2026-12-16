import Percolator.Verify.AbstractTradeOpenCredit
import LeanSVM.Verify.Hygiene

/-!
Complete constructive execution of `Core.Kernels.tradeCore` (`mode = 0`) opening a balanced
Long/Short pair (`qty > 0`, `execPrice = M.markPrice`, `fundingCfg = 0`) on an empty active
market from two flat portfolios, supporting arbitrary `tradeFeeBps` (`fee ≥ 0`).
-/

namespace Percolator.Verify.AbstractTradeOpenBody

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractLiqForwardHelpers
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.AbstractTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels Percolator.Verify.AbstractTradeOpenStep
open Percolator.Verify.AbstractTradeOpenPhases Percolator.Verify.AbstractTradeOpenCredit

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
  obtain ⟨sClk, hClk, hFresh, hBClk, hRmClk, hDClk, hMClk, hHLClk, hHSClk, hLLClk, hLSClk⟩ :=
    tradeCore_clock_fresh qf hSpArgs hSlotArgs hD hM hHL hHS data.fresh
  have hLLc (j : UInt64) (hj : j.toNat < 8) : Leg.read sClk (legPtrAt pL j) = zeroLeg :=
    (hLLClk j hj).trans (hLL j hj)
  have hLSc (j : UInt64) (hj : j.toNat < 8) : Leg.read sClk (legPtrAt pS j) = zeroLeg :=
    (hLSClk j hj).trans (hLS j hj)
  have hMkVal := (hMeta sClk hBClk).1
  have room : StackRoom sClk 200 := hRmClk.mono (by omega)
  have cLa0 : Ctx sClk sClk d m pL (legPtrAt pL 0) D M HL zeroLeg :=
    ⟨hDClk, hMClk, hHLClk, hLLc 0 (by decide), MemStackOr.refl sClk _⟩
  obtain ⟨sa1, hAlL, spa1, cLa1⟩ := findOrAllocLegSlot_empty0_exists qf.pfL cLa0
    (fun j hj => (congrArg Leg.active (hLLc j hj)).trans rfl) (AccountView.keyPtr mktSlot) hMkSpan hMkDisjL M.marketId
  obtain ⟨-, -, -, hOthLa1, -, hMema1, -, -⟩ := findOrAllocLegSlot_pres qf.pfL _ _ hAlL
  have hTria1 : MemBelowSpOr sClk sa1 (TriWall d m pL) := hMema1.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)
  obtain ⟨hHSa1, hLSa1, -, -⟩ := pfl_unchanged_of_memBelowSpOr qf room.2 hTria1
  have hMka1 : readPubkey sa1 (AccountView.keyPtr mktSlot) = mktKey :=
    (readPubkey_eq_of_mem_agree (Nat.le_of_lt hMkSpan.2) fun i hi =>
      (hMema1.read_eq_of_disj hMkSpan hMkSpan.1 room.2
        (fun _ hx hp => not_inSpan_of_spansDisjoint hMkDisjL hp hx) i hi).symm).trans hMkVal
  have cSa1 : Ctx sa1 sa1 d m pS (legPtrAt pS 0) D M HS zeroLeg :=
    ⟨cLa1.rd, cLa1.rm, hHSa1.trans hHSClk, (hLSa1 0 (by decide)).trans (hLSc 0 (by decide)), MemStackOr.refl sa1 _⟩
  obtain ⟨sa2, hAlS, spa2, cSa2⟩ := findOrAllocLegSlot_empty0_exists qf.pfS cSa1
    (fun j hj => (congrArg Leg.active ((hLSa1 j hj).trans (hLSc j hj))).trans rfl)
    (AccountView.keyPtr mktSlot) hMkSpan hMkDisjS M.marketId
  obtain ⟨-, -, -, hOthSa2, -, hMema2, -, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ hAlS
  have hTria2 : MemBelowSpOr sa1 sa2 (TriWall d m pS) := hMema2.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)
  obtain ⟨hHLa2, hLLa2, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) (spa1 ▸ room.2) hTria2
  have hLLa2_0 : Leg.read sa2 (legPtrAt pL 0) = allocFlatLeg M.marketId mktKey :=
    (hLLa2 0 (by decide)).trans (hMkVal ▸ cLa1.rl)
  have hLSa2_0 : Leg.read sa2 (legPtrAt pS 0) = allocFlatLeg M.marketId mktKey := hMka1 ▸ cSa2.rl
  have hRma2 : StackRoom sa2 112 := (room.mono (by omega)).of_sp_eq (spa2.trans spa1)
  have cLa2 : Ctx sa2 sa2 d m pL (legPtrAt pL 0) D M HL (allocFlatLeg M.marketId mktKey) :=
    ⟨cSa2.rd, cSa2.rm, hHLa2.trans cLa1.rh, hLLa2_0, MemStackOr.refl sa2 _⟩
  obtain ⟨sa3, hSetL, spa3, cLa3⟩ := settleAndRefreshLeg_flat0_exists qf.pfL curSlot cLa2 rfl rfl rfl rfl rfl rfl
  have hFra3 := settleAndRefreshLeg_frame qf.pfL (by decide : (0 : UInt64).toNat < 8)
    (hRma2.mono (by omega)) hSetL
  obtain ⟨hHSa3, hLSa3, -, -⟩ := pfl_unchanged_of_memBelowSpOr qf hRma2.2 hFra3.mem
  have hOthLa3 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read sa3 (legPtrAt pL j) = zeroLeg :=
    ((settleAndRefreshLeg_pres qf.pfL (by decide) curSlot (hLLa2_0.symm ▸ (by decide : (1 : UInt8) ≠ 0))
      (hRma2.mono (by omega)) hSetL).2.2.2.2.1 j hj hne).trans
      ((hLLa2 j hj).trans ((hOthLa1 j hj hne).trans (hLLc j hj)))
  have hRma3 : StackRoom sa3 56 := (hRma2.mono (by omega)).of_sp_eq spa3
  have cSa3 : Ctx sa3 sa3 d m pS (legPtrAt pS 0) D M HS (allocFlatLeg M.marketId mktKey) :=
    ⟨cLa3.rd, cLa3.rm, hHSa3.trans cSa2.rh, (hLSa3 0 (by decide)).trans hLSa2_0, MemStackOr.refl sa3 _⟩
  obtain ⟨s1, hSetS, spa4, cSa4⟩ := settleAndRefreshLeg_flat0_exists qf.pfS curSlot cSa3 rfl rfl rfl rfl rfl rfl
  have hFra4 := settleAndRefreshLeg_frame qf.pfS (by decide : (0 : UInt64).toNat < 8) hRma3 hSetS
  obtain ⟨hHLa4, hLLa4, -, -⟩ := pfl_unchanged_of_memBelowSpOr (quadSymm qf) hRma3.2 hFra4.mem
  have hLSo1 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read s1 (legPtrAt pS j) = zeroLeg :=
    ((settleAndRefreshLeg_pres qf.pfS (by decide) curSlot
      (((hLSa3 0 (by decide)).trans hLSa2_0).symm ▸ (by decide : (1 : UInt8) ≠ 0))
      hRma3 hSetS).2.2.2.2.1 j hj hne).trans
      ((hLSa3 j hj).trans ((hOthSa2 j hj hne).trans ((hLSa1 j hj).trans (hLSc j hj))))
  have hM1 := cSa4.rm
  have hLL1 := (hLLa4 0 (by decide)).trans cLa3.rl
  have hB1 : Below sClk s1 (QuadWall d m pL pS) :=
    (((below_triL hTria1 (spa1 ▸ Nat.le_refl _)).trans (below_triS hTria2 (spa2 ▸ Nat.le_refl _))).trans
      (below_triL hFra3.mem hFra3.stack.2)).trans (below_triS hFra4.mem hFra4.stack.2)
  have hRm1 : StackRoom s1 3960 := hRmClk.of_sp_eq (spa4.trans (spa3.trans (spa2.trans spa1)))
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
    open_mode0_fee_block qf (hQ3.1.trans (hQ2.1.trans cSa4.rd)) (hQ3.2.1.trans (hQ2.2.1.trans hM1))
      (hQ3.2.2.1.trans (hQ2.2.2.1.trans (hHLa4.trans cLa3.rh)))
      (hQ3.2.2.2.1.trans (hQ2.2.2.2.1.trans cSa4.rh)) curSlot data
  obtain ⟨s5, hSix, hB5, sp5, hD5, hM5, hHL5, hHS5, hLL5, hLS5⟩ := set_mkt_six qf (qty := qty) (s := s4)
  have hBPre5 : Below sArgs s5 (QuadWall d m pL pS) :=
    (((((hBClk.trans hB1).trans (hB2.weaken fun _ h => h.elim)).trans
      (hB3.weaken fun _ h => h.elim)).trans hB4).trans hB5)
  obtain ⟨t, hTail, hB6, hDt, hMt, hHLt, hHSt, hLLt, hLSt, hLLot, hLSot⟩ :=
    open_mode0_credit_im qf (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit])
      hSpArgs hBPre5 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta hMagic
      ((hRm3.mono (by omega)).of_sp_eq (sp5.trans sp4)) data (hD5.trans hD4) (hM5.trans (hM4 ▸ rfl))
      (hHL5.trans hHL4) (hHS5.trans hHS4)
      ((hLL5 0 (by decide)).trans ((hLL4 0 (by decide)).trans
        ((hQ3.2.2.2.2.1 0 (by decide)).trans ((hQ2.2.2.2.2.1 0 (by decide)).trans hLL1))))
      ((hLS5 0 (by decide)).trans ((hLS4 0 (by decide)).trans
        ((hQ3.2.2.2.2.2.1 0 (by decide)).trans ((hQ2.2.2.2.2.2.1 0 (by decide)).trans cSa4.rl))))
      (fun j hj hne => (hLL5 j hj).trans ((hLL4 j hj).trans
        ((hQ3.2.2.2.2.1 j hj).trans ((hQ2.2.2.2.2.1 j hj).trans ((hLLa4 j hj).trans (hOthLa3 j hj hne))))))
      (fun j hj hne => (hLS5 j hj).trans ((hLS4 j hj).trans
        ((hQ3.2.2.2.2.2.1 j hj).trans ((hQ2.2.2.2.2.2.1 j hj).trans (hLSo1 j hj hne)))))
  have hAdd0 (u : SvmState) : checkedAdd64 0 qty u = .ok qty u := by
    simpa [UInt64.zero_add] using checkedAdd64_succeeds 0 qty u (by simpa using qty.toNat_lt)
  have hNotLe : decide (nNot ≤ MAX_MKT_NOTIONAL) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (hNotV ▸ data.notionalOk))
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
                (bind_step hClk (bind_step (fieldRun Market.marketId hMClk) ?_)))))))))
  rw [ite_eq_left (by decide : ((0 : UInt8) == 0) = true)]
  refine bind_step (guard (by simp [data.active])) (bind_step hFresh
    (bind_step hAlL (bind_step hAlS (bind_step ((loadU8_ok_iff ..).mpr ⟨(congrArg Leg.side hLLa2_0).symm, rfl⟩)
      (bind_step ((loadU8_ok_iff ..).mpr ⟨(congrArg Leg.side hLSa2_0).symm, rfl⟩)
        (bind_step (guard (show (SIDE_FLAT == SIDE_FLAT || SIDE_FLAT == SIDE_LONG) = true from by decide))
          (bind_step (guard (show (SIDE_FLAT == SIDE_FLAT || SIDE_FLAT == SIDE_SHORT) = true from by decide))
            (bind_step hSetL (bind_step hSetS (bind_step (applyExecSpread_at_mark hM1)
              (bind_step (fieldRun Market.oiLong hM1) (bind_step (fieldRun Market.oiShort hM1)
                (bind_step (fieldRun Market.rawBasisLong hM1) (bind_step (fieldRun Market.rawBasisShort hM1)
                  (bind_step (fieldRun Market.maxOi hM1) ?_)))))))))))))))
  rw [data.empty.1, data.empty.2.1, data.empty.2.2.1, data.empty.2.2.2]
  refine bind_step (hAdd0 _) (bind_step (hAdd0 _) (bind_step (guard (by simp [data.qtyLeMaxOi]))
    (bind_step (fieldRun Market.markPrice hM1) ?_)))
  rw [ite_eq_right (UInt64.lt_irrefl qty)]
  refine bind_step hNotRun (bind_step (guard hNotLe) (bind_step (postAdlRawAddU64_empty qty s2)
    (bind_step (postAdlRawAddU64_empty qty s2) (bind_step (hAdd0 _) (bind_step (hAdd0 _)
      (bind_step (guard (by simp [data.qtyLeMaxRaw]))
        (bind_step (deriveAdlU64_bal qty s2) (bind_step (deriveAdlU64_bal qty s2)
          (bind_step (fieldRun Leg.rawBasis ((hQ2.2.2.2.2.1 0 (by decide)).trans hLL1))
            (bind_step (hAdd0 _) (bind_step (fieldRun Leg.rawBasis ((hQ2.2.2.2.2.2.1 0 (by decide)).trans cSa4.rl))
              (bind_step (hAdd0 _) (bind_step (legCloseCap_bal data.qtyPos s2)
                (bind_step (legCloseCap_bal data.qtyPos s2)
                  (bind_step (guard (by simp [hPosB]))
                    (bind_step (fieldRun Market.tradeFeeBps (hQ2.2.1.trans hM1))
                      (bind_step hFeeRun (hFeeBlk (hSix hTail)))))))))))))))))))

#print axioms tradeCore_open_mode0_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeOpenBody."

end Percolator.Verify.AbstractTradeOpenBody

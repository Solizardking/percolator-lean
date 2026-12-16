import Percolator.Verify.AbstractTradeOpenPhasesA
import LeanSVM.Verify.Hygiene

/-!
Reusable phase helpers for constructive `Core.Kernels.tradeCore`: `credit_bal_slot0_quad`,
`run_im_opened_slot0` and `tradeCore_clock_fresh`.
-/

namespace Percolator.Verify.AbstractTradeOpenPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractLiqForwardHelpers
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeChainKernels
open Percolator.Verify.TypedTradeChainPrefix Percolator.Verify.AbstractTradeOpenCore

/-- Credits slot 0 on `pA` (preserving `pB` and slots `1..7` of `pA`) on a balanced market. -/
theorem credit_bal_slot0_quad {d m pA pB : Ptr} (qf : QuadFrame d m pA pB)
    {side : UInt8} {qty curSlot fee : UInt64} {s : SvmState} {D : Dex} {M M0 : Market}
    {H : PortfolioHeader} {mktKey : Pubkey}
    (hSide : side ≠ SIDE_FLAT) (hQtyPos : 0 < qty.toNat)
    (hFeeEq : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hCapGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ H.capital.toNat)
    (hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hMmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hMmLeCap : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hH0 : H.totalMm = 0 ∧ H.totalIm = 0 ∧ H.totalLockedMm = 0)
    (hActFit : M0.activeLegs.toNat + 1 < 2 ^ 64)
    (hM0Eq : M0.markPrice = M.markPrice ∧ M0.mmBps = M.mmBps ∧ M0.imBps = M.imBps ∧
      M0.minMm = M.minMm ∧ M0.lastOracleSlot = M.lastOracleSlot ∧
      M0.kLong = M.kLong ∧ M0.kShort = M.kShort)
    (hBal : (if side = SIDE_LONG then M0.oiLong else M0.oiShort) = qty ∧
      (if side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort) = qty)
    (room : StackRoom s 40)
    (hD : Dex.read s d = D) (hM : Market.read s m = M0)
    (hHA : PortfolioHeader.read s pA = { H with capital := H.capital - fee })
    (hLA0 : Leg.read s (legPtrAt pA 0) =
      { allocFlatLeg M.marketId mktKey with
        lastRefreshSlot := curSlot
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }) :
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ s1, creditLegRaw m pA 0 side qty curSlot s = .ok () s1 ∧
      Below s s1 (QuadWall d m pA pB) ∧ StackStep s s1 40 ∧
      Dex.read s1 d = D ∧ Market.read s1 m = { M0 with activeLegs := M0.activeLegs + 1 } ∧
      PortfolioHeader.read s1 pA = openedHdr H fee mm im ∧
      PortfolioHeader.read s1 pB = PortfolioHeader.read s pB ∧
      Leg.read s1 (legPtrAt pA 0) = openedLeg M mktKey side qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s1 (legPtrAt pA j) = Leg.read s (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt pB j) = Leg.read s (legPtrAt pB j)) := by
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  let M1 : Market := { M0 with activeLegs := M0.activeLegs + 1 }
  let H0 : PortfolioHeader := { H with capital := H.capital - fee }
  let flat := { allocFlatLeg M.marketId mktKey with
    lastRefreshSlot := curSlot
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }
  let L1 : Leg := { flat with
    side := side, entryK := if side = SIDE_LONG then M0.kLong else M0.kShort, rawBasis := qty }
  obtain ⟨hMp, hMmB, hImB, hMin, hOr, hKl, hKs⟩ := hM0Eq
  have hCapSub : (H.capital - fee).toNat = H.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeEq.symm ▸ hCapGeFee))
  have hNew := (newMarginNat_bal_eq L1 M1 hSide hQtyPos hBal).2
  have hMmEq : newMarginNat L1 M1 M1.mmBps = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    simpa [M1, hMp, hMmB, hMin] using hNew M1.mmBps
  have hImEq : newMarginNat L1 M1 M1.imBps = balMarginNat qty M.markPrice M.imBps M.minMm := by
    simpa [M1, hMp, hImB, hMin] using hNew M1.imBps
  have hSync : SyncFits L1 M1 H0 := by
    refine syncFits_bal_general (L := L1) (M := M1) (H := H0) hSide hQtyPos hBal ?_ ?_ ?_
      ⟨hH0.1.symm, hH0.2.1.symm, hH0.2.2.symm⟩ ?_
    · simpa [M1, hMp] using hNotFit
    · simpa [M1, hMp, hMmB, hMin] using hMmFit
    · simpa [M1, hMp, hImB, hMin] using hImFit
    · simpa [H0, hH0.2.2] using (H.capital - fee).toNat_lt
  have c0 : Ctx s s d m pA (legPtrAt pA 0) D M0 H0 flat := ⟨hD, hM, hHA, hLA0, .refl s _⟩
  obtain ⟨s1, hCr, st1, c1⟩ := creditLegRaw_flat0_exists qf.pfL side qty curSlot c0 room rfl rfl rfl rfl rfl
    hH0 hSide hQtyPos hActFit
    ⟨hSync, hMmEq.symm ▸ (by change _ ≤ (H.capital - fee).toNat
                             rw [hCapSub, hFeeEq]
                             exact hMmLeCap)⟩
  obtain ⟨-, -, -, -, hOth, hMp1, -, -⟩ := creditLegRaw_pres qf.pfL (by decide) side qty curSlot
    (hLA0.symm ▸ (by decide : (1 : UInt8) ≠ 0)) room hCr
  obtain ⟨hHB1, hLB1, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr qf room.2 (hMp1.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  refine ⟨s1, hCr, below_mpL hMp1 st1.2, st1, c1.rd, c1.rm, ?_, hHB1, ?_, hOth, hLB1⟩
  · rw [c1.rh, ← hMmEq, ← hImEq]
    rfl
  · rw [c1.rl]
    change { L1 with
      cachedMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
      cachedIm := UInt64.ofNat (newMarginNat L1 M1 M1.imBps)
      lastRefreshSlot := curSlot, bankruptMark := 0
      postOracle := if (M0.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps) } = _
    rw [hMmEq, hImEq, hOr]
    simp [L1, flat, allocFlatLeg, openedLeg, hKl, hKs]

/-- Runs `requirePortfolioIm` on an `openedHdr`/`openedLeg` slot-0 portfolio. -/
theorem run_im_opened_slot0 {d m pL pS p mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pS)
    (hp : p = pL ∨ p = pS) {side : UInt8} (hSide : side ≠ SIDE_FLAT) {qty curSlot fee : UInt64}
    {sArgs s : SvmState} {M M1 : Market} {H : PortfolioHeader} {mktKey : Pubkey}
    (hQtyPos : 0 < qty.toNat) (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelow : Below sArgs s (QuadWall d m pL pS)) (hMktNz : mktSlot ≠ 0)
    (hDataPtr : AccountView.dataPtr mktSlot = m) (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pS) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hM : Market.read s m = M1)
    (hH : PortfolioHeader.read s p = openedHdr H fee
      (UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm))
      (UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)))
    (hL0 : Leg.read s (legPtrAt p 0) = openedLeg M mktKey side qty
      (UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm))
      (UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)) curSlot)
    (hLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt p j) = zeroLeg)
    (hMagic : M.magic = MAGIC_MARKET)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (hM1Eq : M1.magic = M.magic ∧ M1.marketId = M.marketId ∧ M1.markPrice = M.markPrice ∧
      M1.mmBps = M.mmBps ∧ M1.imBps = M.imBps ∧ M1.minMm = M.minMm ∧
      M1.lastOracleSlot = M.lastOracleSlot ∧ M1.maxStaleness = M.maxStaleness ∧
      M1.kLong = M.kLong ∧ M1.kShort = M.kShort)
    (hBal : (if side = SIDE_LONG then M1.oiLong else M1.oiShort) = qty ∧
      (if side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort) = qty)
    (hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64)
    (hFeeEq : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hMmFit : balMarginNat qty M.markPrice M.mmBps M.minMm < 2 ^ 64)
    (hImFit : balMarginNat qty M.markPrice M.imBps M.minMm < 2 ^ 64)
    (hCapGeFee : tradeFeeNat qty M.markPrice M.tradeFeeBps ≤ H.capital.toNat)
    (hMmLeCap : balMarginNat qty M.markPrice M.mmBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (hImLeCap : balMarginNat qty M.markPrice M.imBps M.minMm ≤
      H.capital.toNat - tradeFeeNat qty M.markPrice M.tradeFeeBps)
    (room : StackRoom s 320) :
    ∃ t, requirePortfolioIm p (STACK_MEM_HI - 48) curSlot s = .ok () t ∧
      Below s t (fun _ => False) ∧ StackStep s t 320 := by
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  obtain ⟨hMg, hId, hMp, hMmB, hImB, hMin, hOr, hSt, hKl, hKs⟩ := hM1Eq
  have hMmNat : mm.toNat = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMmFit]
  have hImNat : im.toNat = balMarginNat qty M.markPrice M.imBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hImFit]
  have hCapSub : (H.capital - fee).toNat = H.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeEq.symm ▸ hCapGeFee))
  have hCapAdd : (H.capital - fee - mm).toNat + mm.toNat = H.capital.toNat - fee.toNat := by
    have hLe : mm.toNat ≤ H.capital.toNat - fee.toNat := hMmNat ▸ hFeeEq ▸ hMmLeCap
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hCapSub ▸ hLe)), hCapSub]
    omega
  have hL0' : Leg.read s (legPtrAt p 0) = openedLeg M1 mktKey side qty mm im curSlot :=
    hL0.trans (by simp [openedLeg, hId, hOr, hKl, hKs, mm, im])
  have hFresh' : (if M1.lastOracleSlot ≤ curSlot then curSlot - M1.lastOracleSlot else 0) ≤
      M1.maxStaleness := by
    simpa only [hOr, hSt, ge_iff_le] using hFresh
  obtain ⟨hK, hO, hSz⟩ := hMeta s hBelow
  exact run_im_bal_slot0 qf hp hSide hQtyPos hSpArgs hBelow hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16
    hK hO hSz hM hH hL0' hLo (hMg.trans hMagic) hFresh'
    hBal (by simpa [hMp] using hNotFit) (by simpa [hMp, hMmB, hMin] using hMmNat)
    (by simpa [hMp, hImB, hMin] using hImNat) ⟨rfl, rfl, rfl⟩
    (by change (H.capital - fee - mm).toNat + mm.toNat < 2 ^ 64
        rw [hCapAdd]
        have := H.capital.toNat_lt
        omega)
    (by change im.toNat ≤ (H.capital - fee - mm).toNat + mm.toNat
        rw [hCapAdd, hImNat, hFeeEq]
        exact hImLeCap) room

/-- Runs `getClockSlot` and `checkOracleFresh` from `sArgs` (`stackSp = STACK_MEM_HI - 88`). -/
theorem tradeCore_clock_fresh {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {curSlot : UInt64} {sArgs : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88) (hSlotArgs : sArgs.slot = curSlot)
    (hD : Dex.read sArgs d = D) (hM : Market.read sArgs m = M)
    (hHL : PortfolioHeader.read sArgs pL = HL) (hHS : PortfolioHeader.read sArgs pS = HS)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤ M.maxStaleness) :
    ∃ sClk, Core.Kernels.getClockSlot sArgs = .ok curSlot sClk ∧
      checkOracleFresh m curSlot sClk = .ok () sClk ∧
      Below sArgs sClk (QuadWall d m pL pS) ∧ StackRoom sClk 3960 ∧
      Dex.read sClk d = D ∧ Market.read sClk m = M ∧
      PortfolioHeader.read sClk pL = HL ∧ PortfolioHeader.read sClk pS = HS ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sClk (legPtrAt pL j) = Leg.read sArgs (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sClk (legPtrAt pS j) = Leg.read sArgs (legPtrAt pS j)) := by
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
  have hQClk := MemBelowBoundOr.quad_unchanged qf hRmArgs.2 memClk
  have hMClk : Market.read sClk m = M := hQClk.2.1.trans hM
  refine ⟨sClk, hClk, ?_, ⟨memClk.weaken (Nat.le_refl _) fun _ h => h.elim, stClk.2⟩,
    stClk.room_after hRmArgs, hQClk.1.trans hD, hMClk, hQClk.2.2.1.trans hHL, hQClk.2.2.2.1.trans hHS,
    hQClk.2.2.2.2.1, hQClk.2.2.2.2.2.1⟩
  unfold checkOracleFresh
  exact bind_step (fieldRun Market.lastOracleSlot hMClk)
    (bind_step (fieldRun Market.maxStaleness hMClk) (guard (decide_eq_true hFresh)))

#print axioms run_im_bal_slot0

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeOpenPhases."

end Percolator.Verify.AbstractTradeOpenPhases

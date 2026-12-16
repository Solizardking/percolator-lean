import Percolator.Verify.AbstractReduceOnlyBilatPrims

/-! Compiled `bilateralReduceCore` no-ADL forward existence. -/

namespace Percolator.Verify.AbstractReduceOnlyBilat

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
open Percolator.Verify.AbstractReduceOnlyBilatPrims

theorem bilateralReduceCore_noAdl_exists {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg}
    (cL : Ctx s0 s d m pL (legPtrAt pL slotL) D M HL LL)
    (cS : Ctx s0 s d m pS (legPtrAt pS slotS) D M HS LS)
    (room : MathSpecs.StackRoom s 80)
    (hsL : LL.side ≠ SIDE_FLAT) (hsS : LS.side ≠ SIDE_FLAT)
    (hNoAdlL : M.oiLong = M.rawBasisLong) (hNoAdlS : M.oiShort = M.rawBasisShort)
    (hq : 0 < qty.toNat) (hleL : qty ≤ LL.rawBasis) (hleS : qty ≤ LS.rawBasis)
    (hMktL : LL.rawBasis ≤ M.oiLong) (hMktS : LS.rawBasis ≤ M.oiShort)
    (hCntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat)
    (hCntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat)
    (hFullMmL : LL.rawBasis = qty →
      (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImL : LL.rawBasis = qty →
      (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullMmS : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImS : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFitsL : SyncFits (debitedLeg LL qty) (debitedMkt (baseRedMkt M qty) LL qty) HL)
    (hFitsS : SyncFits (debitedLeg LS qty) (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) HS) :
    let M1 := baseRedMkt M qty
    let M2 := debitedMkt M1 LL qty
    let M3 := debitedMkt M2 LS qty
    let nML := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.mmBps)
    let nIL := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.imBps)
    let nMS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.mmBps)
    let nIS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.imBps)
    ∃ t, bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () t ∧
      StackStep s t 80 ∧
      MemStackOr s t (QuadWall d m pL pS) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
      Ctx t t d m pL (legPtrAt pL slotL) D M3
        { HL with totalMm := (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0) + nML
                  totalIm := (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0) + nIL
                  capital := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.2 }
        { debitedLeg LL qty with
          cachedMm := nML, cachedIm := nIL, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).1 } ∧
      Ctx t t d m pS (legPtrAt pS slotS) D M3
        { HS with totalMm := (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0) + nMS
                  totalIm := (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0) + nIS
                  capital := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.2 }
        { debitedLeg LS qty with
          cachedMm := nMS, cachedIm := nIS, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).1 } := by
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  have cL0 : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL := ⟨cL.rd, cL.rm, cL.rh, cL.rl, MemStackOr.refl _ _⟩
  have cS0 : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS := ⟨cS.rd, cS.rm, cS.rh, cS.rl, MemStackOr.refl _ _⟩
  have hqMktL : qty ≤ M.oiLong := UInt64.le_trans hleL hMktL
  have hqMktS : qty ≤ M.oiShort := UInt64.le_trans hleS hMktS
  have hqRawL : qty ≤ M.rawBasisLong := hNoAdlL ▸ hqMktL
  have hqRawS : qty ≤ M.rawBasisShort := hNoAdlS ▸ hqMktS
  have hqU : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have hReq1 : (decide (qty ≤ M.oiLong) && decide (qty ≤ M.oiShort) && decide (qty > 0) && decide (qty > 0) &&
      decide (M.rawBasisLong ≥ qty) && decide (M.rawBasisShort ≥ qty)) = true := by
    simp [hqMktL, hqMktS, hqRawL, hqRawS, hqU]
  have hReq2 : (decide (LL.rawBasis ≥ qty) && decide (LS.rawBasis ≥ qty)) = true := by
    simp [hleL, hleS]
  have hOiEqL : M.oiLong - qty = M.rawBasisLong - qty := by rw [hNoAdlL]
  have hOiEqS : M.oiShort - qty = M.rawBasisShort - qty := by rw [hNoAdlS]
  have hReq3 : (decide (M.oiLong - qty ≤ M.rawBasisLong - qty) &&
      decide (M.oiShort - qty ≤ M.rawBasisShort - qty)) = true := by
    simp [hOiEqL, hOiEqS]
  have hAdlL : deriveAdlU64 (M.oiLong - qty) (M.rawBasisLong - qty) s = .ok ADL_ONE s := by
    rw [hOiEqL]
    exact deriveAdlU64_eq_ok _ s
  have hAdlS : deriveAdlU64 (M.oiShort - qty) (M.rawBasisShort - qty) s = .ok ADL_ONE s := by
    rw [hOiEqS]
    exact deriveAdlU64_eq_ok _ s
  obtain ⟨s1, hs1, sp1, c1L⟩ := ctx_set_Market_oiLong fL cL0 (M.oiLong - qty)
  obtain ⟨s2, hs2, sp2, c2L⟩ := ctx_set_Market_oiShort fL c1L (M.oiShort - qty)
  obtain ⟨s3, hs3, sp3, c3L⟩ := ctx_set_Market_rawBasisLong fL c2L (M.rawBasisLong - qty)
  obtain ⟨s4, hs4, sp4, c4L⟩ := ctx_set_Market_rawBasisShort fL c3L (M.rawBasisShort - qty)
  obtain ⟨s5, hs5, sp5, c5L⟩ := ctx_set_Market_adlLong fL c4L ADL_ONE
  obtain ⟨s6, hs6, sp6, c6L⟩ := ctx_set_Market_adlShort fL c5L ADL_ONE
  have sp6Eq : s6.stackSp = s.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  have room6 : MathSpecs.StackRoom s6 40 := (room.mono (by omega)).of_sp_eq sp6Eq
  have c6L' : Ctx s s6 d m pL (legPtrAt pL slotL) D (baseRedMkt M qty) HL LL := c6L
  have hCntL' : LL.rawBasis = qty → 1 ≤ (baseRedMkt M qty).activeLegs.toNat := hCntL
  obtain ⟨s7, nML, nIL, hDebL, sp7, hnML, hnIL, c7L, _⟩ :=
    debitLegRaw_reduce_exists qf.pfL hiL qty curSlot c6L' room6 hsL hq hleL hCntL' hFullMmL hFullImL hFitsL
  have c7S : Ctx s7 s7 d m pS (legPtrAt pS slotS) D _ HS LS :=
    quad_transport_other_pfl qf hiS hiL c7L cS0
  have room7 : MathSpecs.StackRoom s7 40 := by
    have h1 := sp7.1
    have h2 := sp7.2
    rw [sp6Eq] at h1 h2
    exact ⟨by
      have := room.1
      omega, by
      have := room.2
      omega⟩
  have hM2p := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have hM3p := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  have hBaseOr : (baseRedMkt M qty).lastOracleSlot = M.lastOracleSlot := rfl
  have hM2mm : (debitedMkt (baseRedMkt M qty) LL qty).mmBps = M.mmBps := hM2p.1
  have hM2im : (debitedMkt (baseRedMkt M qty) LL qty).imBps = M.imBps := hM2p.2.1
  have hM2min : (debitedMkt (baseRedMkt M qty) LL qty).minMm = M.minMm := hM2p.2.2.1
  have hM2or : (debitedMkt (baseRedMkt M qty) LL qty).lastOracleSlot = M.lastOracleSlot := hM2p.2.2.2.2.1
  have hM3mm : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).mmBps = M.mmBps := hM3p.1.trans hM2mm
  have hM3im : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).imBps = M.imBps := hM3p.2.1.trans hM2im
  have hCntS' : LS.rawBasis = qty → 1 ≤ (debitedMkt (baseRedMkt M qty) LL qty).activeLegs.toNat := by
    intro hEq
    have h0 := hCntS hEq
    unfold debitedMkt at h0 ⊢
    split
    all_goals simp_all [baseRedMkt]
  have hFullMmS' : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 :=
    fun hEq => hM2min.symm ▸ hFullMmS hEq
  have hFullImS' : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 :=
    fun hEq => hM2min.symm ▸ hFullImS hEq
  obtain ⟨s8, nMS, nIS, hDebS, sp8, hnMS, hnIS, c8S, _⟩ :=
    debitLegRaw_reduce_exists qf.pfS hiS qty curSlot c7S room7 hsS hq hleS hCntS' hFullMmS' hFullImS' hFitsS
  have c7L0 : Ctx s7 s7 d m pL (legPtrAt pL slotL) D _ _ _ :=
    ⟨c7L.rd, c7L.rm, c7L.rh, c7L.rl, MemStackOr.refl _ _⟩
  have c8L_mid : Ctx s8 s8 d m pL (legPtrAt pL slotL) D _ _ _ :=
    quad_transport_other_pfl qf.swap hiL hiS c8S c7L0
  have hW07 : MemStackOr s s7 (Op17Wall d m pL (legPtrAt pL slotL)) := op17_wall_of_ctx fL c7L
  have hW78 : MemStackOr s7 s8 (Op17Wall d m pS (legPtrAt pS slotS)) := op17_wall_of_ctx fS c8S
  have hWall78 : MemStackOr s s8 (QuadWall d m pL pS) :=
    (op17Wall_quadL qf.pfL hiL hW07).trans_same (op17Wall_quadR qf.pfS hiS hW78)
  have hSp8 : StackStep s s8 80 := by
    have h1 := sp7.1
    have h2 := sp7.2
    have h3 := sp8.1
    have h4 := sp8.2
    rw [sp6Eq] at h1 h2
    exact ⟨by omega, Nat.le_trans h4 h2⟩
  have hOtherL : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      Leg.read s8 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    fun j hj hne => (foreign_leg qf.swap hiS hj hW78).trans (Ctx.other_leg qf.pfL hiL hj hne.symm c7L)
  have hOtherS : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      Leg.read s8 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    fun j hj hne => (Ctx.other_leg qf.pfS hiS hj hne.symm c8S).trans (foreign_leg qf hiL hj hW07)
  have hTail : (do
      Market.set_oiLong m (M.oiLong - qty)
      Market.set_oiShort m (M.oiShort - qty)
      Market.set_rawBasisLong m (M.rawBasisLong - qty)
      Market.set_rawBasisShort m (M.rawBasisShort - qty)
      Market.set_adlLong m ADL_ONE
      Market.set_adlShort m ADL_ONE
      debitLegRaw m pL slotL qty curSlot
      debitLegRaw m pS slotS qty curSlot : SolanaM Unit) s = .ok () s8 :=
    bind_step hs1 (bind_step hs2 (bind_step hs3 (bind_step hs4
      (bind_step hs5 (bind_step hs6 (bind_step hDebL hDebS))))))
  have hStepCapS := bilateral_remCap_step hleS hOiEqS hqRawS hNoAdlS hMktS hTail
  have run : bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () s8 := by
    unfold bilateralReduceCore
    refine bind_step (fieldRun Market.oiLong cL.rm) (bind_step (fieldRun Market.oiShort cL.rm) ?_)
    refine bind_step (fieldRun Market.rawBasisLong cL.rm) (bind_step (fieldRun Market.rawBasisShort cL.rm) ?_)
    refine bind_step (guard hReq1)
      (bind_step (fieldRun Leg.rawBasis cL.rl) (bind_step (fieldRun Leg.rawBasis cS.rl) ?_))
    refine bind_step (guard hReq2) (bind_step (guard hReq3) (bind_step hAdlL (bind_step hAdlS ?_)))
    simp only [↓reduceIte]
    exact bilateral_remCap_step hleL hOiEqL hqRawL hNoAdlL hMktL hStepCapS
  have hNML_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.mmBps) = nML :=
    UInt64.toNat_inj.mp (by rw [← show (baseRedMkt M qty).mmBps = M.mmBps from rfl, ← hnML, UInt64.ofNat_toNat])
  have hNIL_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.imBps) = nIL :=
    UInt64.toNat_inj.mp (by rw [← show (baseRedMkt M qty).imBps = M.imBps from rfl, ← hnIL, UInt64.ofNat_toNat])
  have hNMS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.mmBps) = nMS :=
    UInt64.toNat_inj.mp (by rw [← hM2mm, ← hnMS, UInt64.ofNat_toNat])
  have hNIS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.imBps) = nIS :=
    UInt64.toNat_inj.mp (by rw [← hM2im, ← hnIS, UInt64.ofNat_toNat])
  refine ⟨s8, run, hSp8, hWall78, hOtherL, hOtherS, ?_, ?_⟩
  · refine ⟨c8L_mid.rd, c8L_mid.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNML_w, hNIL_w] using c8L_mid.rh
    · simpa only [hNML_w, hNIL_w, hBaseOr] using c8L_mid.rl
  · refine ⟨c8S.rd, c8S.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im] using c8S.rh
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im, hM2or] using c8S.rl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyBilat."

end Percolator.Verify.AbstractReduceOnlyBilat

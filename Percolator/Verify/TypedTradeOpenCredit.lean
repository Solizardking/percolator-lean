import Percolator.Verify.TypedTradeOpenPhases
import LeanSVM.Verify.Hygiene

/-!
Tail phase of `Core.Kernels.tradeCore` (`mode = 0`): credits slot 0 on both Long and Short
portfolios (`creditLegRaw`) and verifies full same-slot IM (`requirePortfolioIm`) on both.
-/

namespace Percolator.Verify.TypedTradeOpenCredit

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
open Percolator.Verify.TypedTradeOpenPhases

/-- Executes `creditLegRaw` (Long then Short) and `requirePortfolioIm` (Long then Short)
at the end of `tradeCore` (`mode = 0`). -/
theorem open_mode0_credit_im {d m pL pS mktSlot progIdPtr : Ptr} (qf : QuadFrame d m pL pS)
    {qty curSlot : UInt64} {sArgs s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {mktKey : Pubkey}
    (hSpArgs : sArgs.stackSp = STACK_MEM_HI - 88)
    (hBelowPre : Below sArgs s (QuadWall d m pL pS))
    (hMktNz : mktSlot ≠ 0) (hDataPtr : AccountView.dataPtr mktSlot = m)
    (hMktArr : sArgs.readU64 (STACK_MEM_HI - 8) = mktSlot)
    (hFc0 : sArgs.readU64 (STACK_MEM_HI - 48 + 0) = progIdPtr)
    (hFc8 : sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8)
    (hFc16 : sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1)
    (hMeta : ∀ u, Below sArgs u (QuadWall d m pL pS) →
      readPubkey u (AccountView.keyPtr mktSlot) = mktKey ∧
      readPubkey u (AccountView.ownerPtr mktSlot) = readPubkey u progIdPtr ∧
      u.readU64 (mktSlot + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (room : StackRoom s 760)
    (data : OpenMode0Data D M HL HS qty curSlot)
    (hD : Dex.read s d = openedDex D (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)))
    (hM : Market.read s m =
      { M with
        oiLong := qty, oiShort := qty, rawBasisLong := qty, rawBasisShort := qty
        adlLong := ADL_ONE, adlShort := ADL_ONE
        rewardAccrued := M.rewardAccrued +
          (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) +
            UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)) })
    (hHL : PortfolioHeader.read s pL =
      { HL with capital := HL.capital - UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) })
    (hHS : PortfolioHeader.read s pS =
      { HS with capital := HS.capital - UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) })
    (hLL0 : Leg.read s (legPtrAt pL 0) =
      { allocFlatLeg M.marketId mktKey with
        lastRefreshSlot := curSlot
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 })
    (hLS0 : Leg.read s (legPtrAt pS 0) =
      { allocFlatLeg M.marketId mktKey with
        lastRefreshSlot := curSlot
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 })
    (hLLo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt pL j) = zeroLeg)
    (hLSo : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read s (legPtrAt pS j) = zeroLeg) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t,
      (do
        creditLegRaw m pL 0 SIDE_LONG qty curSlot
        creditLegRaw m pS 0 SIDE_SHORT qty curSlot
        requirePortfolioIm pL (STACK_MEM_HI - 48) curSlot
        requirePortfolioIm pS (STACK_MEM_HI - 48) curSlot) s = .ok () t ∧
      Below s t (QuadWall d m pL pS) ∧
      Dex.read t d = openedDex D fee ∧ Market.read t m = openedMkt M qty fee ∧
      PortfolioHeader.read t pL = openedHdr HL fee mm im ∧
      PortfolioHeader.read t pS = openedHdr HS fee mm im ∧
      Leg.read t (legPtrAt pL 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot ∧
      Leg.read t (legPtrAt pS 0) = openedLeg M mktKey SIDE_SHORT qty mm im curSlot ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pL j) = zeroLeg) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt pS j) = zeroLeg) := by
  let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
  let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
  let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
  let M0 : Market :=
    { M with
      oiLong := qty, oiShort := qty, rawBasisLong := qty, rawBasisShort := qty
      adlLong := ADL_ONE, adlShort := ADL_ONE, rewardAccrued := M.rewardAccrued + (fee + fee) }
  let M1 : Market := { M0 with activeLegs := M0.activeLegs + 1 }
  let M2 : Market := { M1 with activeLegs := M1.activeLegs + 1 }
  let HL0 : PortfolioHeader := { HL with capital := HL.capital - fee }
  let HS0 : PortfolioHeader := { HS with capital := HS.capital - fee }
  let flat := { allocFlatLeg M.marketId mktKey with
    lastRefreshSlot := curSlot
    postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }
  let L1L : Leg := { flat with
    side := SIDE_LONG, entryK := if SIDE_LONG = SIDE_LONG then M0.kLong else M0.kShort, rawBasis := qty }
  let L1S : Leg := { flat with
    side := SIDE_SHORT, entryK := if SIDE_SHORT = SIDE_LONG then M1.kLong else M1.kShort, rawBasis := qty }
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit]
  have hMmNat : mm.toNat = balMarginNat qty M.markPrice M.mmBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.mmFit]
  have hImNat : im.toNat = balMarginNat qty M.markPrice M.imBps M.minMm := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.imFit]
  have hCapLSub : (HL.capital - fee).toNat = HL.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeNat.symm ▸ data.capLGeFee))
  have hCapSSub : (HS.capital - fee).toNat = HS.capital.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hFeeNat.symm ▸ data.capSGeFee))
  have hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt data.notionalOk (by decide)
  have hSideL : L1L.side ≠ SIDE_FLAT := show SIDE_LONG ≠ SIDE_FLAT from by decide
  have hSideS : L1S.side ≠ SIDE_FLAT := show SIDE_SHORT ≠ SIDE_FLAT from by decide
  have hMmL : newMarginNat L1L M1 M1.mmBps = balMarginNat qty M.markPrice M.mmBps M.minMm :=
    newMarginNat_bal_eq L1L M1 M1.mmBps hSideL data.qtyPos ⟨rfl, rfl⟩
  have hImL : newMarginNat L1L M1 M1.imBps = balMarginNat qty M.markPrice M.imBps M.minMm :=
    newMarginNat_bal_eq L1L M1 M1.imBps hSideL data.qtyPos ⟨rfl, rfl⟩
  have hMmS : newMarginNat L1S M2 M2.mmBps = balMarginNat qty M.markPrice M.mmBps M.minMm :=
    newMarginNat_bal_eq L1S M2 M2.mmBps hSideS data.qtyPos ⟨rfl, rfl⟩
  have hImS : newMarginNat L1S M2 M2.imBps = balMarginNat qty M.markPrice M.imBps M.minMm :=
    newMarginNat_bal_eq L1S M2 M2.imBps hSideS data.qtyPos ⟨rfl, rfl⟩
  have hSyncL : SyncFits L1L M1 HL0 :=
    syncFits_bal_open hSideL data.qtyPos ⟨rfl, rfl⟩ hNotFit data.mmFit data.imFit ⟨rfl, rfl, rfl⟩ data.hL0
  have hSyncS : SyncFits L1S M2 HS0 :=
    syncFits_bal_open hSideS data.qtyPos ⟨rfl, rfl⟩ hNotFit data.mmFit data.imFit ⟨rfl, rfl, rfl⟩ data.hS0
  have cL0 : Ctx s s d m pL (legPtrAt pL 0) (openedDex D fee) M0 HL0 flat := ⟨hD, hM, hHL, hLL0, .refl s _⟩
  obtain ⟨s1, hCrL, st1, cL1⟩ := creditLegRaw_flat0_exists qf.pfL SIDE_LONG qty curSlot cL0
    (room.mono (by omega)) rfl rfl rfl rfl rfl data.hL0 (by decide) data.qtyPos
    (by have := data.actFit
        change M.activeLegs.toNat + 1 < 2 ^ 64
        omega)
    ⟨hSyncL, hMmL.symm ▸ (by change _ ≤ (HL.capital - fee).toNat
                             rw [hCapLSub, hFeeNat]
                             exact data.mmLeCapL)⟩
  obtain ⟨-, -, -, -, hOthL1, hMp1, -, -⟩ := creditLegRaw_pres qf.pfL (by decide) SIDE_LONG qty curSlot
    (hLL0.symm ▸ (by decide : (1 : UInt8) ≠ 0)) (room.mono (by omega)) hCrL
  have hB1 : Below s s1 (QuadWall d m pL pS) := below_mpL hMp1 st1.2
  obtain ⟨hHS1, hLS1, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr qf room.2 (hMp1.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  have hRm1 : StackRoom s1 720 := st1.room_after room
  have cS1 : Ctx s1 s1 d m pS (legPtrAt pS 0) (openedDex D fee) M1 HS0 flat :=
    ⟨cL1.rd, cL1.rm, hHS1.trans hHS, (hLS1 0 (by decide)).trans hLS0, .refl s1 _⟩
  have hAct1Fit : (M.activeLegs + 1).toNat + 1 < 2 ^ 64 := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 := data.actFit
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨s2, hCrS, st2, cS2⟩ := creditLegRaw_flat0_exists qf.pfS SIDE_SHORT qty curSlot cS1
    (hRm1.mono (by omega)) rfl rfl rfl rfl rfl data.hS0 (by decide) data.qtyPos hAct1Fit
    ⟨hSyncS, hMmS.symm ▸ (by change _ ≤ (HS.capital - fee).toNat
                             rw [hCapSSub, hFeeNat]
                             exact data.mmLeCapS)⟩
  obtain ⟨-, -, -, -, hOthS2, hMp2, -, -⟩ := creditLegRaw_pres qf.pfS (by decide) SIDE_SHORT qty curSlot
    (((hLS1 0 (by decide)).trans hLS0).symm ▸ (by decide : (1 : UInt8) ≠ 0)) (hRm1.mono (by omega)) hCrS
  have hB2 : Below s1 s2 (QuadWall d m pL pS) := below_mpS hMp2 st2.2
  obtain ⟨hHL2, hLL2, -, -⟩ :=
    pfl_unchanged_of_memBelowSpOr (quadSymm qf) hRm1.2 (hMp2.weaken (Nat.le_refl _) fun _ h => Or.inr h)
  have hM2Rd : Market.read s2 m = openedMkt M qty fee := by
    have hAct : M.activeLegs + 1 + 1 = M.activeLegs + 2 := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h2 : (2 : UInt64).toNat = 2 := rfl
      have hF := data.actFit
      have hNW1 : (M.activeLegs + 1).toNat = M.activeLegs.toNat + 1 :=
        u64_add_toNat_noWrap (by omega)
      have hNW2 : (M.activeLegs + 1).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        rw [hNW1]
        omega
      rw [u64_add_toNat_noWrap hNW2, hNW1, u64_add_toNat_noWrap (by omega)]
      omega
    exact cS2.rm.trans (by simp [M1, M0, openedMkt, hAct])
  have hHL2Eq : PortfolioHeader.read s2 pL = openedHdr HL fee mm im := by
    rw [hHL2, cL1.rh]
    change { HL0 with
      capital := HL0.capital - UInt64.ofNat (newMarginNat L1L M1 M1.mmBps)
      totalLockedMm := UInt64.ofNat (newMarginNat L1L M1 M1.mmBps)
      totalMm := UInt64.ofNat (newMarginNat L1L M1 M1.mmBps)
      totalIm := UInt64.ofNat (newMarginNat L1L M1 M1.imBps) } = _
    rw [hMmL, hImL]
    rfl
  have hHS2Eq : PortfolioHeader.read s2 pS = openedHdr HS fee mm im := by
    rw [cS2.rh]
    change { HS0 with
      capital := HS0.capital - UInt64.ofNat (newMarginNat L1S M2 M2.mmBps)
      totalLockedMm := UInt64.ofNat (newMarginNat L1S M2 M2.mmBps)
      totalMm := UInt64.ofNat (newMarginNat L1S M2 M2.mmBps)
      totalIm := UInt64.ofNat (newMarginNat L1S M2 M2.imBps) } = _
    rw [hMmS, hImS]
    rfl
  have hLL2_0 : Leg.read s2 (legPtrAt pL 0) = openedLeg M mktKey SIDE_LONG qty mm im curSlot := by
    rw [hLL2 0 (by decide), cL1.rl]
    change { L1L with
      cachedMm := UInt64.ofNat (newMarginNat L1L M1 M1.mmBps)
      cachedIm := UInt64.ofNat (newMarginNat L1L M1 M1.imBps)
      lastRefreshSlot := curSlot, bankruptMark := 0
      postOracle := if (M0.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := UInt64.ofNat (newMarginNat L1L M1 M1.mmBps) } = _
    rw [hMmL, hImL]
    rfl
  have hLS2_0 : Leg.read s2 (legPtrAt pS 0) = openedLeg M mktKey SIDE_SHORT qty mm im curSlot := by
    rw [cS2.rl]
    change { L1S with
      cachedMm := UInt64.ofNat (newMarginNat L1S M2 M2.mmBps)
      cachedIm := UInt64.ofNat (newMarginNat L1S M2 M2.imBps)
      lastRefreshSlot := curSlot, bankruptMark := 0
      postOracle := if (M1.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := UInt64.ofNat (newMarginNat L1S M2 M2.mmBps) } = _
    rw [hMmS, hImS]
    rfl
  have hLLo2 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read s2 (legPtrAt pL j) = zeroLeg :=
    (hLL2 j hj).trans ((hOthL1 j hj hne).trans (hLLo j hj hne))
  have hLSo2 (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read s2 (legPtrAt pS j) = zeroLeg :=
    (hOthS2 j hj hne).trans ((hLS1 j hj).trans (hLSo j hj hne))
  have hCapAddL : (HL.capital - fee - mm).toNat + mm.toNat = HL.capital.toNat - fee.toNat := by
    have hLe : mm ≤ HL.capital - fee := UInt64.le_iff_toNat_le.mpr (by
      rw [hCapLSub, hMmNat, hFeeNat]
      exact data.mmLeCapL)
    rw [UInt64.toNat_sub_of_le _ _ hLe, hCapLSub]
    have hGe := UInt64.le_iff_toNat_le.mp hLe
    rw [hCapLSub] at hGe
    omega
  have hCapAddS : (HS.capital - fee - mm).toNat + mm.toNat = HS.capital.toNat - fee.toNat := by
    have hLe : mm ≤ HS.capital - fee := UInt64.le_iff_toNat_le.mpr (by
      rw [hCapSSub, hMmNat, hFeeNat]
      exact data.mmLeCapS)
    rw [UInt64.toNat_sub_of_le _ _ hLe, hCapSSub]
    have hGe := UInt64.le_iff_toNat_le.mp hLe
    rw [hCapSSub] at hGe
    omega
  have hRm2 : StackRoom s2 680 := st2.room_after hRm1
  have hBArgs2 : Below sArgs s2 (QuadWall d m pL pS) := (hBelowPre.trans hB1).trans hB2
  have hMeta2 := hMeta s2 hBArgs2
  obtain ⟨s3, hImRunL, hB3, st3⟩ := run_im_bal_slot0 qf (Or.inl rfl) (by decide) data.qtyPos
    hSpArgs hBArgs2 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta2.1 hMeta2.2.1 hMeta2.2.2
    hM2Rd hHL2Eq hLL2_0 hLLo2 hMagic data.fresh ⟨rfl, rfl⟩ hNotFit hMmNat hImNat ⟨rfl, rfl, rfl⟩
    (by change (HL.capital - fee - mm).toNat + mm.toNat < 2 ^ 64
        rw [hCapAddL]
        have := HL.capital.toNat_lt
        omega)
    (by change im.toNat ≤ (HL.capital - fee - mm).toNat + mm.toNat
        rw [hCapAddL, hImNat, hFeeNat]
        exact data.imLeCapL) (hRm2.mono (by omega))
  have hQ3 := MemBelowBoundOr.quad_unchanged qf hRm2.2 hB3.1
  have hRm3 : StackRoom s3 360 := st3.room_after hRm2
  have hBArgs3 : Below sArgs s3 (QuadWall d m pL pS) := hBArgs2.trans (hB3.weaken fun _ h => h.elim)
  have hMeta3 := hMeta s3 hBArgs3
  obtain ⟨t, hImRunS, hB4, -⟩ := run_im_bal_slot0 qf (Or.inr rfl) (by decide) data.qtyPos
    hSpArgs hBArgs3 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta3.1 hMeta3.2.1 hMeta3.2.2
    (hQ3.2.1.trans hM2Rd) (hQ3.2.2.2.1.trans hHS2Eq)
    ((hQ3.2.2.2.2.2.1 0 (by decide)).trans hLS2_0)
    (fun j hj hne => (hQ3.2.2.2.2.2.1 j hj).trans (hLSo2 j hj hne))
    hMagic data.fresh ⟨rfl, rfl⟩ hNotFit hMmNat hImNat ⟨rfl, rfl, rfl⟩
    (by change (HS.capital - fee - mm).toNat + mm.toNat < 2 ^ 64
        rw [hCapAddS]
        have := HS.capital.toNat_lt
        omega)
    (by change im.toNat ≤ (HS.capital - fee - mm).toNat + mm.toNat
        rw [hCapAddS, hImNat, hFeeNat]
        exact data.imLeCapS) (hRm3.mono (by omega))
  have hQ4 := MemBelowBoundOr.quad_unchanged qf hRm3.2 hB4.1
  refine ⟨t, bind_step hCrL (bind_step hCrS (bind_step hImRunL hImRunS)),
    ((hB1.trans hB2).trans (hB3.weaken fun _ h => h.elim)).trans (hB4.weaken fun _ h => h.elim),
    hQ4.1.trans (hQ3.1.trans cS2.rd), hQ4.2.1.trans (hQ3.2.1.trans hM2Rd),
    hQ4.2.2.1.trans (hQ3.2.2.1.trans hHL2Eq), hQ4.2.2.2.1.trans (hQ3.2.2.2.1.trans hHS2Eq),
    (hQ4.2.2.2.2.1 0 (by decide)).trans ((hQ3.2.2.2.2.1 0 (by decide)).trans hLL2_0),
    (hQ4.2.2.2.2.2.1 0 (by decide)).trans ((hQ3.2.2.2.2.2.1 0 (by decide)).trans hLS2_0),
    fun j hj hne => (hQ4.2.2.2.2.1 j hj).trans ((hQ3.2.2.2.2.1 j hj).trans (hLLo2 j hj hne)),
    fun j hj hne => (hQ4.2.2.2.2.2.1 j hj).trans ((hQ3.2.2.2.2.2.1 j hj).trans (hLSo2 j hj hne))⟩

#print axioms open_mode0_credit_im

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenCredit."

end Percolator.Verify.TypedTradeOpenCredit

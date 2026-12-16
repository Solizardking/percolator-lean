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
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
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
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit]
  have hNotFit : (qty.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt data.notionalOk (by decide)
  obtain ⟨s1, hCrL, hB1, st1, hD1, hM1, hHL1, hHS1, hLL1, hLLo1, hLS1⟩ :=
    credit_bal_slot0_quad qf (M := M) (M0 := M0) (side := SIDE_LONG) (by decide) data.qtyPos hFeeNat
      data.capLGeFee hNotFit data.mmFit data.imFit data.mmLeCapL data.hL0
      (by have := data.actFit
          change M.activeLegs.toNat + 1 < 2 ^ 64
          omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (room.mono (by omega)) hD hM hHL hLL0
  have hRm1 : StackRoom s1 720 := st1.room_after room
  have hAct1Fit : (M.activeLegs + 1).toNat + 1 < 2 ^ 64 := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 := data.actFit
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨s2, hCrS, hB2s, st2, hD2, hM2, hHS2, hHL2, hLS2, hLSo2, hLL2⟩ :=
    credit_bal_slot0_quad (quadSymm qf) (M := M) (M0 := { M0 with activeLegs := M0.activeLegs + 1 })
      (side := SIDE_SHORT) (by decide) data.qtyPos hFeeNat data.capSGeFee
      hNotFit data.mmFit data.imFit data.mmLeCapS data.hS0 hAct1Fit ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl⟩ (hRm1.mono (by omega)) hD1 hM1 (hHS1.trans hHS) ((hLS1 0 (by decide)).trans hLS0)
  have hB2 : Below s1 s2 (QuadWall d m pL pS) := hB2s.weaken fun _ h => by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hM2Rd : Market.read s2 m = openedMkt M qty fee := by
    have hAct : M.activeLegs + 1 + 1 = M.activeLegs + 2 := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h2 : (2 : UInt64).toNat = 2 := rfl
      have hF := data.actFit
      have hNW1 : (M.activeLegs + 1).toNat = M.activeLegs.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hNW2 : (M.activeLegs + 1).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        rw [hNW1]
        omega
      rw [u64_add_toNat_noWrap hNW2, hNW1, u64_add_toNat_noWrap (by omega)]
      omega)
    exact hM2.trans (by simp [M0, openedMkt, hAct])
  have hHL2Eq := hHL2.trans hHL1
  have hLL2_0 := (hLL2 0 (by decide)).trans hLL1
  have hLLo2' (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read s2 (legPtrAt pL j) = zeroLeg :=
    (hLL2 j hj).trans ((hLLo1 j hj hne).trans (hLLo j hj hne))
  have hLSo2' (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) : Leg.read s2 (legPtrAt pS j) = zeroLeg :=
    (hLSo2 j hj hne).trans ((hLS1 j hj).trans (hLSo j hj hne))
  have hRm2 : StackRoom s2 680 := st2.room_after hRm1
  have hBArgs2 : Below sArgs s2 (QuadWall d m pL pS) := (hBelowPre.trans hB1).trans hB2
  obtain ⟨s3, hImRunL, hB3, st3⟩ := run_im_opened_slot0 qf (Or.inl rfl) (by decide) data.qtyPos
    hSpArgs hBArgs2 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta hM2Rd hHL2Eq hLL2_0 hLLo2'
    hMagic data.fresh ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ hNotFit hFeeNat
    data.mmFit data.imFit data.capLGeFee data.mmLeCapL data.imLeCapL (hRm2.mono (by omega))
  have hQ3 := MemBelowBoundOr.quad_unchanged qf hRm2.2 hB3.1
  have hRm3 : StackRoom s3 360 := st3.room_after hRm2
  have hBArgs3 : Below sArgs s3 (QuadWall d m pL pS) := hBArgs2.trans (hB3.weaken fun _ h => h.elim)
  obtain ⟨t, hImRunS, hB4, -⟩ := run_im_opened_slot0 qf (Or.inr rfl) (by decide) data.qtyPos
    hSpArgs hBArgs3 hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16 hMeta (hQ3.2.1.trans hM2Rd)
    (hQ3.2.2.2.1.trans hHS2) ((hQ3.2.2.2.2.2.1 0 (by decide)).trans hLS2)
    (fun j hj hne => (hQ3.2.2.2.2.2.1 j hj).trans (hLSo2' j hj hne))
    hMagic data.fresh ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ hNotFit hFeeNat
    data.mmFit data.imFit data.capSGeFee data.mmLeCapS data.imLeCapS (hRm3.mono (by omega))
  have hQ4 := MemBelowBoundOr.quad_unchanged qf hRm3.2 hB4.1
  refine ⟨t, bind_step hCrL (bind_step hCrS (bind_step hImRunL hImRunS)),
    ((hB1.trans hB2).trans (hB3.weaken fun _ h => h.elim)).trans (hB4.weaken fun _ h => h.elim),
    hQ4.1.trans (hQ3.1.trans hD2), hQ4.2.1.trans (hQ3.2.1.trans hM2Rd),
    hQ4.2.2.1.trans (hQ3.2.2.1.trans hHL2Eq), hQ4.2.2.2.1.trans (hQ3.2.2.2.1.trans hHS2),
    (hQ4.2.2.2.2.1 0 (by decide)).trans ((hQ3.2.2.2.2.1 0 (by decide)).trans hLL2_0),
    (hQ4.2.2.2.2.2.1 0 (by decide)).trans ((hQ3.2.2.2.2.2.1 0 (by decide)).trans hLS2),
    fun j hj hne => (hQ4.2.2.2.2.1 j hj).trans ((hQ3.2.2.2.2.1 j hj).trans (hLLo2' j hj hne)),
    fun j hj hne => (hQ4.2.2.2.2.2.1 j hj).trans ((hQ3.2.2.2.2.2.1 j hj).trans (hLSo2' j hj hne))⟩

#print axioms open_mode0_credit_im

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenCredit."

end Percolator.Verify.TypedTradeOpenCredit

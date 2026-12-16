import Percolator.Verify.TypedOp23SettledHyps
import Percolator.Verify.TypedAdlTradeStep

/-!
Opaque-state bilateral reduce + execution spread step (`sideCapAndRedU64`..`applyExecSpread`)
for post-ADL reducing trades with arbitrary unsettled PnL. Parameterizing over opaque post-settle
records `(D2, M2, HL1, HS2, LL1, LS2)` keeps elaboration fast and avoids unfolding `settleFull*`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBilat

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlReducePrims
open Percolator.Verify.TypedAdlBilateralReduce Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps

private theorem reducedMktAdl_congr_raw (M2 : Market) (L1 L2 L1' L2' : Leg)
    (qty rL rS : UInt64) (h1 : L1.rawBasis = L1'.rawBasis) (h2 : L2.rawBasis = L2'.rawBasis) :
    reducedMktAdl M2 L1 L2 qty rL rS = reducedMktAdl M2 L1' L2' qty rL rS := by
  unfold reducedMktAdl debitedMkt
  rw [h1, h2]

/-- Bundled result of `sideCapAndRedU64` x2 + `bilateralReduceCore` + `applyExecSpread`. -/
structure BilatSpreadRes {d m pL pS args : Ptr} {s : SvmState} (s3 : SvmState)
    (H : SettledMultiMode1Hyps d m pL pS args s)
    (D2 : Dex) (M2 : Market) (HL1 HS2 : PortfolioHeader) (LL1 LS2 : Leg) where
  s3a : SvmState
  s3b : SvmState
  s4 : SvmState
  s5 : SvmState
  hCapL : sideCapAndRedU64 M2.oiLong M2.rawBasisLong H.LL.rawBasis H.qty s3 =
    .ok (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty) s3a
  hCapS : sideCapAndRedU64 M2.oiShort M2.rawBasisShort H.LS.rawBasis H.qty s3a =
    .ok (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty) s3b
  hBilat : bilateralReduceCore m pL pS H.slotL H.slotS H.qty
    (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
    (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty) s.slot true s3b = .ok () s4
  hSpr : applyExecSpread m pS pL H.qty H.execPrice (H.allowWide == 0) s4 = .ok () s5
  hW35 : MemStackOr s3 s5 (QuadWall d m pL pS)
  hB35 : Below s3 s5 (QuadWall d m pL pS)
  hSp35 : StackStep s3 s5 160
  room5 : StackRoom s5 376
  hOthL : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
    Leg.read s5 (legPtrAt pL j) = Leg.read s3 (legPtrAt pL j)
  hOthS : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
    Leg.read s5 (legPtrAt pS j) = Leg.read s3 (legPtrAt pS j)
  c5S : Ctx s5 s5 d m pS (legPtrAt pS H.slotS) D2
    (reducedMktAdl M2 H.LL H.LS H.qty
      (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
      (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
    (applySpreadToShortHdr
      (reducedHdrAdl HS2 LS2
        (reducedMktAdl M2 H.LL H.LS H.qty
          (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
          (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
      H.qty H.execPrice H.M.markPrice)
    (reducedLegAdl HS2 LS2
      (reducedMktAdl M2 H.LL H.LS H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
      (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty) s.slot)
  c5L : Ctx s5 s5 d m pL (legPtrAt pL H.slotL) D2
    (reducedMktAdl M2 H.LL H.LS H.qty
      (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
      (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
    (applySpreadToLongHdr
      (reducedHdrAdl HL1 LL1
        (reducedMktAdl M2 H.LL H.LS H.qty
          (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
          (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty))
      H.qty H.execPrice H.M.markPrice)
    (reducedLegAdl HL1 LL1
      (reducedMktAdl M2 H.LL H.LS H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
      (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty) s.slot)

/-- Execute `sideCapAndRedU64` x2 + `bilateralReduceCore` + `applyExecSpread` on opaque post-settle state. -/
theorem bilat_spread_aux {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s3 : SvmState} (H : SettledMultiMode1Hyps d m pL pS args s)
    (D2 : Dex) (M2 : Market) (HL1 HS2 : PortfolioHeader) (LL1 LS2 : Leg)
    (hInv2 : SettleMktInv M2 H.M)
    (hRL : LL1.rawBasis = H.LL.rawBasis) (hRS : LS2.rawBasis = H.LS.rawBasis)
    (hSideNeL : LL1.side ≠ SIDE_FLAT) (hSideNeS : LS2.side ≠ SIDE_FLAT)
    (room3 : StackRoom s3 536)
    (c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL) D2 M2 HL1 LL1)
    (c3S : Ctx s3 s3 d m pS (legPtrAt pS H.slotS) D2 M2 HS2 LS2)
    (hFullMmL : H.LL.rawBasis = sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty →
      (if HL1.totalMm ≥ LL1.cachedMm then HL1.totalMm - LL1.cachedMm else 0).toNat +
        H.M.minMm.toNat < 2 ^ 64)
    (hFullImL : H.LL.rawBasis = sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty →
      (if HL1.totalIm ≥ LL1.cachedIm then HL1.totalIm - LL1.cachedIm else 0).toNat +
        H.M.minMm.toNat < 2 ^ 64)
    (hFullMmS : H.LS.rawBasis = sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty →
      (if HS2.totalMm ≥ LS2.cachedMm then HS2.totalMm - LS2.cachedMm else 0).toNat +
        H.M.minMm.toNat < 2 ^ 64)
    (hFullImS : H.LS.rawBasis = sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty →
      (if HS2.totalIm ≥ LS2.cachedIm then HS2.totalIm - LS2.cachedIm else 0).toNat +
        H.M.minMm.toNat < 2 ^ 64)
    (hFitsL : SyncFits (debitedLeg LL1 (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty))
      (debitedMkt (baseRedMktAdl M2 H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
        LL1 (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)) HL1)
    (hFitsS : SyncFits (debitedLeg LS2 (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
      (reducedMktAdl M2 H.LL H.LS H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty)) HS2)
    (hPayS : H.execPrice ≠ 0 → H.execPrice > H.M.markPrice →
      execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat ≤
        (reducedHdrAdl HS2 LS2 (reducedMktAdl M2 H.LL H.LS H.qty
          (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
          (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
          (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty)).capital.toNat)
    (hRecvL : H.execPrice ≠ 0 → H.execPrice > H.M.markPrice →
      (reducedHdrAdl HL1 LL1 (reducedMktAdl M2 H.LL H.LS H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)).capital.toNat +
        execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat < 2 ^ 64)
    (hPayL : H.execPrice ≠ 0 → H.execPrice < H.M.markPrice →
      execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat ≤
        (reducedHdrAdl HL1 LL1 (reducedMktAdl M2 H.LL H.LS H.qty
          (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
          (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
          (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)).capital.toNat)
    (hRecvS : H.execPrice ≠ 0 → H.execPrice < H.M.markPrice →
      (reducedHdrAdl HS2 LS2 (reducedMktAdl M2 H.LL H.LS H.qty
        (sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty)
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty))
        (sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty)).capital.toNat +
        execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat < 2 ^ 64) :
    Nonempty (BilatSpreadRes s3 H D2 M2 HL1 HS2 LL1 LS2) := by
  let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  let M3 := reducedMktAdl M2 H.LL H.LS H.qty redL redS
  obtain ⟨s3a, hCapL, spCapL, mCapL, bCapL, _⟩ :=
    sideCapAndRedU64_adl_ok M2.oiLong M2.rawBasisLong H.LL.rawBasis H.qty s3
      (hInv2.oiL ▸ H.oiLPos) (hInv2.oiL ▸ hInv2.rawL ▸ H.adlL) (hInv2.rawL ▸ H.mktL)
      H.qtyPos (hInv2.oiL ▸ hInv2.rawL ▸ H.leL) (room3.mono (by omega))
  have hRedLEq : sideRedVal M2.oiLong M2.rawBasisLong H.LL.rawBasis H.qty = redL := by
    rw [hInv2.oiL, hInv2.rawL]
  rw [hRedLEq] at hCapL
  have room3a : StackRoom s3a 520 := spCapL.room_after room3
  obtain ⟨s3b, hCapS, spCapS, mCapS, bCapS, _⟩ :=
    sideCapAndRedU64_adl_ok M2.oiShort M2.rawBasisShort H.LS.rawBasis H.qty s3a
      (hInv2.oiS ▸ H.oiSPos) (hInv2.oiS ▸ hInv2.rawS ▸ H.adlS) (hInv2.rawS ▸ H.mktS)
      H.qtyPos (hInv2.oiS ▸ hInv2.rawS ▸ H.leS) (room3a.mono (by omega))
  have hRedSEq : sideRedVal M2.oiShort M2.rawBasisShort H.LS.rawBasis H.qty = redS := by
    rw [hInv2.oiS, hInv2.rawS]
  rw [hRedSEq] at hCapS
  have room3b : StackRoom s3b 504 := spCapS.room_after room3a
  have m3b : MemStackOr s3 s3b (fun _ => False) := mCapL.trans_same mCapS
  have c3Lb := c3L.stackOnly (qf.pfL.leg H.hiL) m3b
  have c3Sb := c3S.stackOnly (qf.pfS.leg H.hiS) m3b
  have hRLL : sideRedVal M2.oiLong M2.rawBasisLong LL1.rawBasis H.qty = redL := by
    rw [hRL, hRedLEq]
  have hRLS : sideRedVal M2.oiShort M2.rawBasisShort LS2.rawBasis H.qty = redS := by
    rw [hRS, hRedSEq]
  have hM3Eq : reducedMktAdl M2 LL1 LS2 H.qty (sideRedVal M2.oiLong M2.rawBasisLong LL1.rawBasis H.qty)
      (sideRedVal M2.oiShort M2.rawBasisShort LS2.rawBasis H.qty) = M3 := by
    rw [hRLL, hRLS]
    exact reducedMktAdl_congr_raw M2 LL1 LS2 H.LL H.LS H.qty redL redS hRL hRS
  have hCntS' : LS2.rawBasis = sideRedVal M2.oiShort M2.rawBasisShort LS2.rawBasis H.qty →
      1 ≤ (debitedMkt M2 LL1 (sideRedVal M2.oiLong M2.rawBasisLong LL1.rawBasis H.qty)).activeLegs.toNat := by
    intro hEq
    rw [hRS, hRedSEq] at hEq
    have h0 := H.cntS hEq
    dsimp only [debitedMkt] at h0 ⊢
    rw [hRL, hRedLEq]
    by_cases hC : H.LL.rawBasis = sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hC)] at h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hC), hInv2.act]
      exact h0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hC)] at h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hC), hInv2.act]
      exact h0
  obtain ⟨s4, hBilat0, spBilat, hW3b4, hBilL, hBilS, c4L0, c4S0⟩ :=
    bilateralReduceCore_adl_exists qf H.hiL H.hiS H.qty s.slot c3Lb c3Sb (room3b.mono (by omega))
      hSideNeL hSideNeS (hInv2.oiL ▸ H.oiLPos) (hInv2.oiS ▸ H.oiSPos)
      (hInv2.oiL ▸ hInv2.rawL ▸ H.adlL) (hInv2.oiS ▸ hInv2.rawS ▸ H.adlS)
      (hRL.symm ▸ hInv2.rawL ▸ H.mktL) (hRS.symm ▸ hInv2.rawS ▸ H.mktS) H.qtyPos
      (hRL.symm ▸ hInv2.oiL ▸ hInv2.rawL ▸ H.leL) (hRS.symm ▸ hInv2.oiS ▸ hInv2.rawS ▸ H.leS)
      (by simpa only [hRL, hInv2.oiL, hInv2.rawL] using H.remPosL)
      (by simpa only [hRS, hInv2.oiS, hInv2.rawS] using H.remPosS)
      (fun h => hInv2.act.symm ▸ H.cntL (by
        rw [hRL, hRedLEq] at h
        exact h)) hCntS'
      (fun h => hInv2.minMm.symm ▸ hFullMmL (by
        rw [hRL, hRedLEq] at h
        exact h))
      (fun h => hInv2.minMm.symm ▸ hFullImL (by
        rw [hRL, hRedLEq] at h
        exact h))
      (fun h => hInv2.minMm.symm ▸ hFullMmS (by
        rw [hRS, hRedSEq] at h
        exact h))
      (fun h => hInv2.minMm.symm ▸ hFullImS (by
        rw [hRS, hRedSEq] at h
        exact h))
      (by
        rw [hRLL, hRLS]
        exact hFitsL)
      (by
        rw [hM3Eq, hRLS]
        exact hFitsS)
  have hBilat : bilateralReduceCore m pL pS H.slotL H.slotS H.qty redL redS s.slot true s3b = .ok () s4 := by
    rw [← hRLL, ← hRLS]
    exact hBilat0
  have c4L : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) D2 M3 (reducedHdrAdl HL1 LL1 M3 redL)
      (reducedLegAdl HL1 LL1 M3 redL s.slot) := by
    rw [← hRLL, ← hM3Eq]
    exact c4L0
  have c4S : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) D2 M3 (reducedHdrAdl HS2 LS2 M3 redS)
      (reducedLegAdl HS2 LS2 M3 redS s.slot) := by
    rw [← hRLS, ← hM3Eq]
    exact c4S0
  have room4 : StackRoom s4 392 := spBilat.room_after room3b
  have hM3F := reducedMktAdl_fields M2 H.LL H.LS H.qty redL redS
  have hMarkEq : M3.markPrice = H.M.markPrice := hM3F.2.2.2.2.2.2.1.trans hInv2.mark
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 → H.execPrice ≠ M3.markPrice →
      M3.mmBps ≤ M3.imBps ∧
      floorMulDiv M3.markPrice.toNat (M3.imBps - M3.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat M3.markPrice.toNat ≤
        coreMaxSlipNat M3.markPrice.toNat M3.imBps.toNat M3.mmBps.toNat := by
    intro hA h0 hNe
    rw [hMarkEq] at hNe
    rw [hMarkEq, hM3F.2.2.2.2.2.2.2.1.trans hInv2.im, hM3F.2.2.2.2.2.2.2.2.1.trans hInv2.mm]
    exact H.clampOk (beq_iff_eq.mp hA) h0 hNe
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S0, c5L0⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S c4L
      (room4.mono (by omega)) hClamp' (hMarkEq ▸ H.sprBound)
      (fun h0 hgt => hMarkEq ▸ hPayS h0 (hMarkEq ▸ hgt))
      (fun h0 hgt => hMarkEq ▸ hRecvL h0 (hMarkEq ▸ hgt))
      (fun h0 hlt => hMarkEq ▸ hPayL h0 (hMarkEq ▸ hlt))
      (fun h0 hlt => hMarkEq ▸ hRecvS h0 (hMarkEq ▸ hlt))
  have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3b.mono (by omega)) hBilat
  have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
  have hB35 : Below s3 s5 (QuadWall d m pL pS) :=
    ((Below.weaken (fun _ h => h.elim) (bCapL.trans bCapS)).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hW35 : MemStackOr s3 s5 (QuadWall d m pL pS) :=
    ((MemStackOr.weaken (fun _ h => h.elim) m3b).trans_same hW3b4).trans_same
      (MemStackOr.weaken (fun _ => wall_swap) hW45)
  have hSp35 : StackStep s3 s5 160 := by
    rcases spCapL with ⟨a1, b1⟩
    rcases spCapS with ⟨a2, b2⟩
    rcases spBilat with ⟨a3, b3⟩
    rcases spSpr with ⟨a4, b4⟩
    exact ⟨by omega, by omega⟩
  exact ⟨⟨s3a, s3b, s4, s5, hCapL, hCapS, hBilat, hSpr, hW35, hB35, hSp35, spSpr.room_after room4,
    fun j hj hneJ => (hSprL j hj).trans ((hBilL j hj hneJ).trans
      (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl m3b fun _ _ h => h)),
    fun j hj hneJ => (hSprS j hj).trans ((hBilS j hj hneJ).trans
      (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl m3b fun _ _ h => h)),
    c5S0.cc rfl rfl (by
      unfold applySpreadToShortHdr
      rw [hMarkEq]) rfl,
    c5L0.cc rfl rfl (by
      unfold applySpreadToLongHdr
      rw [hMarkEq]) rfl⟩⟩

end Percolator.Verify.TypedOp23SettledBilat

#print axioms Percolator.Verify.TypedOp23SettledBilat.bilat_spread_aux
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBilat."

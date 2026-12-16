import Percolator.Verify.AbstractOp23SettledHyps
import Percolator.Verify.TypedAdlTradeStep
import Percolator.Verify.AbstractReduceOnlyTradeBase

/-!
Pre-IM execution prefix (`getClockSlot` through `applyExecSpread`) for post-ADL (`oi ≤ rawBasis`),
multi-leg `tradeCore` (`mode = 1`) WITHOUT `entryK = kSide` or `posPnl = 0` assumptions.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg)
open Percolator.Verify.AbstractLiqMode1StackFrame (settleAndRefreshLeg_belowSp)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledRefresh
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.TypedAdlBilateralReduce

/-- Bundled post-spread state produced by `getClockSlot`..`applyExecSpread` of unsettled `tradeCore`. -/
structure SettledSpreadState {d m pL pS args : Ptr} {s : SvmState}
    (H : SettledMultiMode1Hyps d m pL pS args s) where
  sCk : SvmState
  s2 : SvmState
  s3 : SvmState
  s3a : SvmState
  s3b : SvmState
  s4 : SvmState
  s5 : SvmState
  redL : UInt64
  redS : UInt64
  M3 : Market
  hRedL : redL = sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  hRedS : redS = sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  hM3 : M3 = postTradeMkt H.M H.HL H.HS H.LL H.LS H.qty
  hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk
  hCkMem : MemStackOr s sCk (fun _ => False)
  hFindL : findLegLoop pL H.M.marketId 0 sCk = .ok H.slotL sCk
  hFindS : findLegLoop pS H.M.marketId 0 sCk = .ok H.slotS sCk
  cLCk : Ctx s sCk d m pL (legPtrAt pL H.slotL) H.D H.M H.HL H.LL
  cSCk : Ctx s sCk d m pS (legPtrAt pS H.slotS) H.D H.M H.HS H.LS
  hSetL : settleAndRefreshLeg d m pL H.slotL s.slot false sCk = .ok 0 s2
  hSetS : settleAndRefreshLeg d m pS H.slotS s.slot false s2 = .ok 0 s3
  c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL)
    (postTradeDex H.D H.M H.HL H.HS H.LL H.LS) (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS)
    (settleFullH H.M H.HL H.LL) (settleFullL H.M H.HL H.LL s.slot)
  c3S : Ctx s2 s3 d m pS (legPtrAt pS H.slotS)
    (postTradeDex H.D H.M H.HL H.HS H.LL H.LS) (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS)
    (settleFullH (settleFullM H.M H.HL H.LL) H.HS H.LS)
    (settleFullL (settleFullM H.M H.HL H.LL) H.HS H.LS s.slot)
  hCapL : sideCapAndRedU64 (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS).oiLong
    (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS).rawBasisLong H.LL.rawBasis H.qty s3 = .ok redL s3a
  hCapS : sideCapAndRedU64 (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS).oiShort
    (settleFullM (settleFullM H.M H.HL H.LL) H.HS H.LS).rawBasisShort H.LS.rawBasis H.qty s3a = .ok redS s3b
  hBilat : bilateralReduceCore m pL pS H.slotL H.slotS H.qty redL redS s.slot true s3b = .ok () s4
  hSpr : applyExecSpread m pS pL H.qty H.execPrice (H.allowWide == 0) s4 = .ok () s5
  hW05 : MemStackOr s s5 (QuadWall d m pL pS)
  hB05 : Below s s5 (QuadWall d m pL pS)
  hSp05 : StackStep s s5 312
  room5 : StackRoom s5 376
  hOtherL5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
    Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)
  hOtherS5 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
    Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)
  c5S : Ctx s5 s5 d m pS (legPtrAt pS H.slotS)
    (postTradeDex H.D H.M H.HL H.HS H.LL H.LS) M3
    (postTradeHdrS H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot)
    (reducedLegAdl (settleFullH (settleFullM H.M H.HL H.LL) H.HS H.LS)
      (settleFullL (settleFullM H.M H.HL H.LL) H.HS H.LS s.slot) M3 redS s.slot)
  c5L : Ctx s5 s5 d m pL (legPtrAt pL H.slotL)
    (postTradeDex H.D H.M H.HL H.HS H.LL H.LS) M3
    (postTradeHdrL H.M H.HL H.HS H.LL H.LS H.qty H.execPrice s.slot)
    (reducedLegAdl (settleFullH H.M H.HL H.LL) (settleFullL H.M H.HL H.LL s.slot) M3 redL s.slot)

/-- Construct the pre-IM execution prefix (`getClockSlot`..`applyExecSpread`) of unsettled `tradeCore`. -/
theorem settled_spread_prefix_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : SettledMultiMode1Hyps d m pL pS args s) :
    Nonempty (SettledSpreadState H) := by
  let redL := sideRedVal H.M.oiLong H.M.rawBasisLong H.LL.rawBasis H.qty
  let redS := sideRedVal H.M.oiShort H.M.rawBasisShort H.LS.rawBasis H.qty
  let M1 := settleFullM H.M H.HL H.LL
  let HL1 := settleFullH H.M H.HL H.LL
  let LL1 := settleFullL H.M H.HL H.LL s.slot
  let D2 := postTradeDex H.D H.M H.HL H.HS H.LL H.LS
  let M2 := settleFullM M1 H.HS H.LS
  let HS2 := settleFullH M1 H.HS H.LS
  let LS2 := settleFullL M1 H.HS H.LS s.slot
  let M3 := postTradeMkt H.M H.HL H.HS H.LL H.LS H.qty
  have hInv1 := settleFullM_inv H.M H.HL H.LL
  have hInv2 : SettleMktInv M2 H.M := (settleFullM_inv M1 H.HS H.LS).trans hInv1
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  obtain ⟨sCk, hClk, hCkStep, hCkMem, bClk⟩ :=
    AbstractReduceOnlyTradeBase.tradeCore_clock_ok s (H.room.mono (by omega)) H.align
  have roomCk : StackRoom sCk 648 := hCkStep.room_after H.room
  have hFindL_ck := AbstractReduceOnlyPayingIm.findLegLoop_stackOnly qf.pfL H.M.marketId 0 hCkMem H.findL
  have hFindS_ck := AbstractReduceOnlyPayingIm.findLegLoop_stackOnly qf.pfS H.M.marketId 0 hCkMem H.findS
  have cLCk := H.cL.stackOnly fL hCkMem
  have cSCk := H.cS.stackOnly fS hCkMem
  obtain ⟨hRedLPos, hRedLLeg, _, _⟩ := sideRedVal_props H.oiLPos H.adlL H.mktL H.qtyPos H.leL
  obtain ⟨hRedSPos, hRedSLeg, _, _⟩ := sideRedVal_props H.oiSPos H.adlS H.mktS H.qtyPos H.leS
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le hRedLPos (UInt64.le_iff_toNat_le.mp hRedLLeg)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le hRedSPos (UInt64.le_iff_toNat_le.mp hRedSLeg)
  have hSideNeL0 : H.LL.side ≠ SIDE_FLAT := by simp [H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS0 : H.LS.side ≠ SIDE_FLAT := by simp [H.sideS, SIDE_SHORT, SIDE_FLAT]
  obtain ⟨s2, hSetL, spSetL, c2L⟩ :=
    settleAndRefreshLeg_general_exists qf.pfL H.hiL s.slot
      ⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩ (roomCk.mono (by omega)) hSideNeL0 hRawL H.settleL
  have c2S := quad_transport_other_pfl qf H.hiS H.hiL c2L
    ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  have room2 : StackRoom s2 592 := spSetL.room_after roomCk
  obtain ⟨s3, hSetS, spSetS, c3S⟩ :=
    settleAndRefreshLeg_general_exists qf.pfS H.hiS s.slot c2S (room2.mono (by omega))
      hSideNeS0 hRawS H.settleS
  have c3L : Ctx s3 s3 d m pL (legPtrAt pL H.slotL) D2 M2 HL1 LL1 := quad_transport_other_pfl qf.swap H.hiL H.hiS c3S
    ⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩
  have c3S' : Ctx s3 s3 d m pS (legPtrAt pS H.slotS) D2 M2 HS2 LS2 :=
    ⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have room3 : StackRoom s3 536 := spSetS.room_after room2
  have hRL : LL1.rawBasis = H.LL.rawBasis := rfl
  have hRS : LS2.rawBasis = H.LS.rawBasis := rfl
  obtain ⟨s3a, hCapL, spCapL, mCapL, bCapL, _⟩ :=
    sideCapAndRedU64_adl_ok M2.oiLong M2.rawBasisLong H.LL.rawBasis H.qty s3
      (hInv2.oiL ▸ H.oiLPos) (hInv2.oiL ▸ hInv2.rawL ▸ H.adlL) (hInv2.rawL ▸ H.mktL)
      H.qtyPos (hInv2.oiL ▸ hInv2.rawL ▸ H.leL) (room3.mono (by omega))
  rw [show sideRedVal M2.oiLong M2.rawBasisLong H.LL.rawBasis H.qty = redL by rw [hInv2.oiL, hInv2.rawL]] at hCapL
  have room3a : StackRoom s3a 520 := spCapL.room_after room3
  obtain ⟨s3b, hCapS, spCapS, mCapS, bCapS, _⟩ :=
    sideCapAndRedU64_adl_ok M2.oiShort M2.rawBasisShort H.LS.rawBasis H.qty s3a
      (hInv2.oiS ▸ H.oiSPos) (hInv2.oiS ▸ hInv2.rawS ▸ H.adlS) (hInv2.rawS ▸ H.mktS)
      H.qtyPos (hInv2.oiS ▸ hInv2.rawS ▸ H.leS) (room3a.mono (by omega))
  rw [show sideRedVal M2.oiShort M2.rawBasisShort H.LS.rawBasis H.qty = redS by
    rw [hInv2.oiS, hInv2.rawS]] at hCapS
  have room3b : StackRoom s3b 504 := spCapS.room_after room3a
  have m3b : MemStackOr s3 s3b (fun _ => False) := mCapL.trans_same mCapS
  have hDeb (r : UInt64) : (debitedMkt M2 LL1 r).activeLegs = (debitedMkt H.M H.LL r).activeLegs := by
    unfold debitedMkt
    rw [hRL]
    split
    all_goals simp only [hInv2.act]
  have hCong (a b : UInt64) :
      reducedMktAdl M2 LL1 LS2 H.qty a b = reducedMktAdl M2 H.LL H.LS H.qty a b := by
    unfold reducedMktAdl debitedMkt
    rw [hRL, hRS]
  have key := bilateralReduceCore_adl_exists qf H.hiL H.hiS H.qty s.slot
    (c3L.stackOnly (qf.pfL.leg H.hiL) m3b) (c3S'.stackOnly (qf.pfS.leg H.hiS) m3b) (room3b.mono (by omega))
    hSideNeL0 hSideNeS0
  simp only [hRL, hRS, hInv2.oiL, hInv2.rawL, hInv2.oiS, hInv2.rawS, hInv2.act, hInv2.minMm, hDeb, hCong] at key
  obtain ⟨s4, hBilat, spBilat, hW3b4, hBilL, hBilS, c4L, c4S⟩ := key H.oiLPos H.oiSPos H.adlL H.adlS
    H.mktL H.mktS H.qtyPos H.leL H.leS H.remPosL H.remPosS H.cntL H.cntS H.fullMmL H.fullImL H.fullMmS
    H.fullImS H.fitsRedL H.fitsRedS
  have room4 : StackRoom s4 392 := spBilat.room_after room3b
  have hF (a b : UInt64) := reducedMktAdl_fields M2 H.LL H.LS H.qty a b
  have keyX := applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S c4L
    (room4.mono (by omega))
  simp only [fun a b => (hF a b).2.2.2.2.2.2.1.trans hInv2.mark, beq_iff_eq,
    fun a b => (hF a b).2.2.2.2.2.2.2.1.trans hInv2.im, fun a b => (hF a b).2.2.2.2.2.2.2.2.1.trans hInv2.mm] at keyX
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    keyX H.clampOk H.sprBound H.payS H.recvL H.payL H.recvS
  have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3b.mono (by omega)) hBilat
  have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
  have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
  have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
  have hB05 : Below s s5 (QuadWall d m pL pS) :=
    (((((Below.weaken (fun _ h => h.elim) bClk).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h.elim) (bCapL.trans bCapS))).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hW05 : MemStackOr s s5 (QuadWall d m pL pS) :=
    (((((MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadL qf H.hiL) hWck2_op)).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiS) hW23_op)).trans_same
      (MemStackOr.weaken (fun _ h => h.elim) m3b)).trans_same hW3b4).trans_same
      (MemStackOr.weaken (fun _ => wall_swap) hW45)
  have hSp05 := (((((hCkStep.trans spSetL).trans spSetS).trans spCapL).trans spCapS).trans spBilat).trans spSpr
  exact ⟨⟨sCk, s2, s3, s3a, s3b, s4, s5, redL, redS, M3, rfl, rfl, rfl,
    hClk, hCkMem, hFindL_ck, hFindS_ck, cLCk, cSCk, hSetL, hSetS, c3L, c3S,
    hCapL, hCapS, hBilat, hSpr, hW05, hB05, hSp05, spSpr.room_after room4,
    fun j hj hneJ => ((hSprL j hj).trans ((hBilL j hj hneJ).trans
      (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl m3b fun _ _ h => h))).trans
      ((foreign_leg qf.swap H.hiS hj hW23_op).trans
        ((Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L).trans
          (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h))),
    fun j hj hneJ => ((hSprS j hj).trans ((hBilS j hj hneJ).trans
      (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl m3b fun _ _ h => h))).trans
      ((Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S).trans
        ((foreign_leg qf H.hiL hj hWck2_op).trans
          (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h))),
    c5S, c5L⟩⟩

theorem below_release {p : Ptr} {s t : SvmState} {i : UInt64} {W : Ptr → Prop}
    (hSub : ∀ x, inSpan (legPtrAt p i) Leg.size x → W x) (rel : ReleaseEffect p i s t) :
    Below s t W ∧ MemStackOr s t W :=
  ⟨⟨MemBelowSpOr.of_acc fun x hx => rel.memory x fun hi => hx (hSub x hi),
    Nat.le_of_eq (congrArg UInt64.toNat rel.stack)⟩,
   fun x hx => rel.memory x fun hi => hx (Or.inr (hSub x hi))⟩

theorem freeLeg_settled_eq {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {s t : SvmState} {H1 : PortfolioHeader} {L1 : Leg} {M3 : Market}
    {red curSlot : UInt64} (hLe : red ≤ L1.rawBasis)
    (hRead : Leg.read s (legPtrAt p slot) = reducedLegAdl H1 L1 M3 red curSlot)
    (hFree : freeLegIfEmpty p slot s = .ok () t) :
    Leg.read t (legPtrAt p slot) = postCloseLeg H1 L1 M3 red curSlot := by
  obtain ⟨_, zF, kF, _, _, _, _⟩ := freeLegIfEmpty_spec pf slot hi s t hFree
  unfold postCloseLeg
  by_cases hZero : L1.active ≠ 0 ∧ red = L1.rawBasis ∧ L1.posPnl = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hZero)]
    have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg L1 red) M3 M3.mmBps) = 0 := by
      simp [debitedLeg, hZero.2.1.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
    refine zF ⟨by simp [hRead, reducedLegAdl, debitedLeg, hZero.2.1.symm, hZero.1],
      by simp [hRead, reducedLegAdl, debitedLeg, hZero.2.1.symm],
      by simp [hRead, reducedLegAdl, debitedLeg, hZero.2.1.symm],
      by simp [hRead, reducedLegAdl, debitedLeg, hZero.2.1.symm, hZero.2.2],
      by simp [hRead, reducedLegAdl, hNm0, lock0]⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hZero)]
    have hKeep : t = s := kF fun h => hZero (by
      rw [hRead] at h
      unfold reducedLegAdl debitedLeg at h
      split at h
      next hEq => exact ⟨h.1, hEq.symm, h.2.2.2.1⟩
      next hNe =>
        have hLe' := UInt64.le_iff_toNat_le.mp hLe
        have hSub := u64_sub_toNat hLe'
        have h0 : (L1.rawBasis - red).toNat = 0 := congrArg UInt64.toNat h.2.2.1
        exact absurd (UInt64.toNat_inj.mp (by omega)) hNe)
    rw [hKeep, hRead]

theorem postCloseLeg_basis (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market)
    (red curSlot : UInt64) :
    (red = L1.rawBasis → (postCloseLeg H1 L1 M3 red curSlot).rawBasis = 0 ∧
      (postCloseLeg H1 L1 M3 red curSlot).side = SIDE_FLAT) ∧
    (red < L1.rawBasis → (postCloseLeg H1 L1 M3 red curSlot).rawBasis = L1.rawBasis - red) := by
  refine ⟨fun hEq => ?_, fun hLt => ?_⟩
  · unfold postCloseLeg
    split
    · exact ⟨rfl, rfl⟩
    · simp [reducedLegAdl, debitedLeg, hEq.symm]
  · have hNe : L1.rawBasis ≠ red := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLt) (congrArg UInt64.toNat e.symm)
    have hNe' : ¬ (L1.active ≠ 0 ∧ red = L1.rawBasis ∧ L1.posPnl = 0) := fun h => hNe h.2.1.symm
    simp [postCloseLeg, hNe', reducedLegAdl, debitedLeg, ite_eq_right_of_eq_false _ _ (eq_false hNe)]

theorem stackOnly_quad {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sL sS : UInt64}
    (hiL : sL.toNat < 8) (hiS : sS.toNat < 8) {s t : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg}
    (cL : Ctx s s d m pL (legPtrAt pL sL) D M HL LL)
    (cS : Ctx s s d m pS (legPtrAt pS sS) D M HS LS)
    (hM : MemStackOr s t (fun _ => False)) :
    Dex.read t d = D ∧ Market.read t m = M ∧ PortfolioHeader.read t pL = HL ∧
    PortfolioHeader.read t pS = HS ∧ Leg.read t (legPtrAt pL sL) = LL ∧
    Leg.read t (legPtrAt pS sS) = LS :=
  have a := cL.stackOnly (qf.pfL.leg hiL) hM
  have b := cS.stackOnly (qf.pfS.leg hiS) hM
  ⟨a.rd, a.rm, a.rh, b.rh, a.rl, b.rl⟩

theorem syncFits_debitedMkt {L L2 : Leg} {M : Market} {H : PortfolioHeader} {red2 : UInt64}
    (h : TypedGeneralLiveness.SyncFits L M H) :
    TypedGeneralLiveness.SyncFits L (debitedMkt M L2 red2) H := by
  unfold debitedMkt
  split
  all_goals exact h

end Percolator.Verify.AbstractOp23SettledStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledStep."

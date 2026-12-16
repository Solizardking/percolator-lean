import Percolator.Verify.TypedOp23LpGrowInv
import Percolator.Verify.AbstractLiqMode1StackFrame
import Percolator.Verify.TypedOp23SettledStep

/-!
Constructive forward prefix (`getClockSlot`..`debitLegRaw`) for `tradeCore` hand-off modes
(`mode = 2` Long->Long, `mode = 3` Short->Short) covering Case A (`unalloc | flat`) and
Case B (`sameSide`) on post-ADL markets with arbitrary unsettled PnL.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedAdlTradeStep Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg)
open Percolator.Verify.AbstractLiqMode1StackFrame (findOrAllocLegSlot_belowSp settleAndRefreshLeg_belowSp)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledRefresh
open Percolator.Verify.TypedOp23SettledStep Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowPrims Percolator.Verify.TypedOp23LpGrowHyps
open Percolator.Verify.TypedOp23LpGrowInv

/-- Intermediate state after `debitLegRaw` on seller in `tradeCore` `mode = 2/3`. -/
structure HoPrefixState {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    {s : SvmState} (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s) where
  sCk : SvmState
  sAl : SvmState
  s2 : SvmState
  s3 : SvmState
  s3a : SvmState
  s3b : SvmState
  s4 : SvmState
  hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk
  hCkMem : MemStackOr s sCk (fun _ => False)
  rmCk : Market.read sCk m = H.M
  rlCkS : Leg.read sCk (legPtrAt pSell H.slotSell) = H.LSell
  hFindS : findLegLoop pSell H.M.marketId 0 sCk = .ok H.slotSell sCk
  hAlloc : findOrAllocLegSlot pBuy H.mktKey H.M.marketId sCk = .ok H.slotBuy sAl
  rlAlB : Leg.read sAl (legPtrAt pBuy H.slotBuy) =
    lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)
  hSetS : settleAndRefreshLeg d m pSell H.slotSell s.slot false sAl = .ok 0 s2
  hSetB : settleAndRefreshLeg d m pBuy H.slotBuy s.slot false s2 = .ok 0 s3
  rl3S : Leg.read s3 (legPtrAt pSell H.slotSell) = settleFullL H.M H.HSell H.LSell s.slot
  hCap : sideCapAndRedU64 (hoOiSide H.M reqMode) (hoRawSide H.M reqMode) H.LSell.rawBasis H.qty
    s3 = .ok (hoRawXfer H.M H.LSell reqMode H.qty) s3a
  hRemChk : (if H.LSell.rawBasis - hoRawXfer H.M H.LSell reqMode H.qty > 0 then
      do SolanaM.require ((← legCloseCap (H.LSell.rawBasis - hoRawXfer H.M H.LSell reqMode H.qty)
           (hoOiSide H.M reqMode) (hoRawSide H.M reqMode)) > 0) PErr.invalidParams
    else pure ()) s3a = .ok () s3b
  hDeb : debitLegRaw m pSell H.slotSell (hoRawXfer H.M H.LSell reqMode H.qty) s.slot s3b = .ok () s4
  hW04 : MemStackOr s s4 (QuadWall d m pSell pBuy)
  hB04 : Below s s4 (QuadWall d m pSell pBuy)
  hSp04 : StackStep s s4 224
  room4 : StackRoom s4 736
  hOthS4 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
    Leg.read s4 (legPtrAt pSell j) = Leg.read s (legPtrAt pSell j)
  hOthB4 : ∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
    Leg.read s4 (legPtrAt pBuy j) = Leg.read s (legPtrAt pBuy j)
  c4S : Ctx s4 s4 d m pSell (legPtrAt pSell H.slotSell)
    (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
      H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
    (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
    (reducedHdrAdl (settleFullH H.M H.HSell H.LSell) (settleFullL H.M H.HSell H.LSell s.slot)
      (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
      (hoRawXfer H.M H.LSell reqMode H.qty))
    (reducedLegAdl (settleFullH H.M H.HSell H.LSell) (settleFullL H.M H.HSell H.LSell s.slot)
      (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
      (hoRawXfer H.M H.LSell reqMode H.qty) s.slot)
  c4B : Ctx s4 s4 d m pBuy (legPtrAt pBuy H.slotBuy)
    (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
      H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
    (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
    (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
      (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
    (lpSettleL kind (settleFullM H.M H.HSell H.LSell) H.HBuy
      (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)) s.slot)

theorem ho_prefix_exists {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    (qf : QuadFrame d m pSell pBuy) {s : SvmState}
    (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s) :
    Nonempty (HoPrefixState H) := by
  let mk := readPubkey s H.mktKey
  let LBuy0 := lpAfterAlloc kind H.LBuy H.M.marketId mk
  let rawXfer := hoRawXfer H.M H.LSell reqMode H.qty
  let D1 := settleFullD H.D H.M H.HSell H.LSell
  let M1 := settleFullM H.M H.HSell H.LSell
  let HS1 := settleFullH H.M H.HSell H.LSell
  let LS1 := settleFullL H.M H.HSell H.LSell s.slot
  let D2 := lpSettleD kind D1 M1 H.HBuy LBuy0
  let M2 := lpSettleM kind M1 H.HBuy LBuy0
  let M3 := hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty
  have hInv1 := settleFullM_inv H.M H.HSell H.LSell
  have hInv2 := (lpSettleM_inv kind M1 H.HBuy LBuy0).trans hInv1
  have fS := qf.pfL.leg H.hiSell
  have fB := qf.pfS.leg H.hiBuy
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s (H.room.mono (by omega)) H.align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hCkMem : MemStackOr s sCk (fun _ => False) := hClkExec.mem
  have hCkStep : StackStep s sCk 40 := by
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have := H.room.1
        change 40 ≤ s.stackSp.toNat
        omega))
    unfold StackStep
    rw [spCk, hSub]
    omega
  have roomCk : StackRoom sCk 920 := hCkStep.room_after H.room
  have hMkCk : readPubkey sCk H.mktKey = mk := by
    simpa only [u64_add_0] using
      hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hFindS_ck := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (fun x hx =>
    hCkMem x (fun hF => hF.elim (fun hlt =>
      absurd (Nat.le_trans qf.pfL.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) H.findSell
  have cSCk := H.cSell.stackOnly fS hCkMem
  have cBCk := H.cBuy.stackOnly fB hCkMem
  obtain ⟨sAl, hAlloc, cBAl, spAl, _⟩ := findOrAllocLegSlot_any_exists qf.pfS kind H.hiBuy
    ⟨cBCk.rd, cBCk.rm, cBCk.rh, cBCk.rl, MemStackOr.refl _ _⟩ H.mktKey H.M.marketId
    H.mktKeyValid H.mktKeyDisjBuy
    (fun hk => by
      obtain ⟨hM, hO, hFr⟩ := H.lpAlloc hk
      refine ⟨fun j hj => ?_, fun j hj => ?_, hFr⟩
      · rw [Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h]
        exact hM j hj
      · rw [Leg.read_eq_of_memStackOr (qf.pfS.leg (by
            have := H.hiBuy
            omega)).vl hCkMem fun _ _ h => h]
        exact hO j hj)
    (fun hk => by
      obtain ⟨hF, hM, _⟩ := H.lpHit hk
      exact ⟨findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (fun x hx =>
        hCkMem x (fun hF => hF.elim (fun hlt =>
          absurd (Nat.le_trans qf.pfS.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) hF,
        hM.trans hMkCk.symm⟩)
  rw [hMkCk] at cBAl
  have hWckAl := op17_wall_of_ctx fB cBAl
  have roomAl : StackRoom sAl 920 := roomCk.of_sp_eq spAl
  have cSAl := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy cBAl
    ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  obtain ⟨hRedPos, hRedLe, _, _⟩ := sideRedVal_props H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
  have hRawS : 0 < H.LSell.rawBasis.toNat := Nat.lt_of_lt_of_le hRedPos (UInt64.le_iff_toNat_le.mp hRedLe)
  have hSideNeS : H.LSell.side ≠ SIDE_FLAT := by
    rw [H.sideSell]
    unfold hoTargetSide
    split
    · decide
    · decide
  obtain ⟨s2, hSetS, spSetS, c2S⟩ := settleAndRefreshLeg_general_exists qf.pfL H.hiSell s.slot cSAl
    (roomAl.mono (by omega)) hSideNeS hRawS H.settleSell
  have c2B := quad_transport_other_pfl qf H.hiBuy H.hiSell c2S
    ⟨cBAl.rd, cBAl.rm, cBAl.rh, cBAl.rl, MemStackOr.refl _ _⟩
  have room2 : StackRoom s2 864 := spSetS.room_after roomAl
  obtain ⟨s3, hSetB, spSetB, c3B⟩ : ∃ s3,
      settleAndRefreshLeg d m pBuy H.slotBuy s.slot false s2 = .ok 0 s3 ∧ StackStep s2 s3 56 ∧
      Ctx s2 s3 d m pBuy (legPtrAt pBuy H.slotBuy) D2 M2
        (lpSettleH kind M1 H.HBuy LBuy0) (lpSettleL kind M1 H.HBuy LBuy0 s.slot) := by
    cases kind with
    | unalloc =>
      exact settleAndRefreshLeg_lp_exists qf.pfS .unalloc H.hiBuy s.slot c2B
        (room2.mono (by omega)) rfl H.settleBuy
    | flat =>
      exact settleAndRefreshLeg_lp_exists qf.pfS .flat H.hiBuy s.slot c2B
        (room2.mono (by omega)) H.lpSide H.settleBuy
    | sameSide =>
      have hSNe : LBuy0.side ≠ SIDE_FLAT := by
        rw [show LBuy0.side = H.LBuy.side from rfl, H.lpSide.1]
        unfold hoTargetSide
        split
        · decide
        · decide
      exact settleAndRefreshLeg_lp_exists qf.pfS .sameSide H.hiBuy s.slot c2B
        (room2.mono (by omega)) ⟨hSNe, H.lpSide.2⟩ H.settleBuy
  have c3S := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy c3B
    ⟨c2S.rd, c2S.rm, c2S.rh, c2S.rl, MemStackOr.refl _ _⟩
  have room3 : StackRoom s3 808 := spSetB.room_after room2
  obtain ⟨s3a, hCap, spCap, mCap, bCap, _⟩ := sideCapAndRedU64_adl_ok (hoOiSide H.M reqMode)
    (hoRawSide H.M reqMode) H.LSell.rawBasis H.qty s3 H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
    (room3.mono (by omega))
  have room3a : StackRoom s3a 792 := spCap.room_after room3
  obtain ⟨s3b, hRemChk, spRem, mRem, bRem⟩ : ∃ s3b,
      (if H.LSell.rawBasis - rawXfer > 0 then
        do SolanaM.require ((← legCloseCap (H.LSell.rawBasis - rawXfer)
             (hoOiSide H.M reqMode) (hoRawSide H.M reqMode)) > 0) PErr.invalidParams
      else pure ()) s3a = .ok () s3b ∧ StackStep s3a s3b 8 ∧
      MemStackOr s3a s3b (fun _ => False) ∧ Below s3a s3b (fun _ => False) := by
    by_cases hR : H.LSell.rawBasis - rawXfer > 0
    · simp only [hR, ↓reduceIte]
      obtain ⟨s3b, hLc, spL, mL, bL, _⟩ := legCloseCap_adl_ok (H.LSell.rawBasis - rawXfer)
        (hoOiSide H.M reqMode) (hoRawSide H.M reqMode) s3a H.adlOk (room3a.mono (by omega))
      exact ⟨s3b, bind_step hLc (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (H.remPos hR)))),
        spL, mL, bL⟩
    · simp only [hR, ↓reduceIte]
      exact ⟨s3a, rfl, StackStep.refl _ _, MemStackOr.refl _ _,
        ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩⟩
  have room3b : StackRoom s3b 784 := spRem.room_after room3a
  have m3b : MemStackOr s3 s3b (fun _ => False) := mCap.trans_same mRem
  have c3Sb := c3S.stackOnly fS m3b
  have c3Bb := c3B.stackOnly fB m3b
  have hM3Eq : debitedMkt M2 LS1 rawXfer = M3 := rfl
  obtain ⟨s4, nM, nI, hDeb, spDeb, hnM, hnI, c4S0, _⟩ := debitLegRaw_reduce_exists qf.pfL H.hiSell
    rawXfer s.slot ⟨c3Sb.rd, c3Sb.rm, c3Sb.rh, c3Sb.rl, MemStackOr.refl _ _⟩
    (room3b.mono (by omega)) hSideNeS hRedPos hRedLe
    (fun h => H.cntSell h) (fun h => hInv2.minMm.symm ▸ H.fullMmSell h)
    (fun h => hInv2.minMm.symm ▸ H.fullImSell h) H.fitsDebSell
  have hNmW : nM = UInt64.ofNat (newMarginNat (debitedLeg LS1 rawXfer) M3 M3.mmBps) := by
    have hMmEq : M3.mmBps = M2.mmBps := (debitedMkt_inv M2 LS1 rawXfer).2.2.2.2.2.2.2.2.1
    rw [hMmEq, ← hM3Eq, ← hnM]
    exact UInt64.ofNat_toNat.symm
  have hNiW : nI = UInt64.ofNat (newMarginNat (debitedLeg LS1 rawXfer) M3 M3.imBps) := by
    have hImEq : M3.imBps = M2.imBps := (debitedMkt_inv M2 LS1 rawXfer).2.2.2.2.2.2.2.1
    rw [hImEq, ← hM3Eq, ← hnI]
    exact UInt64.ofNat_toNat.symm
  have hOracEq : M2.lastOracleSlot = M3.lastOracleSlot :=
    (debitedMkt_inv M2 LS1 rawXfer).2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  have c4S : Ctx s3b s4 d m pSell (legPtrAt pSell H.slotSell) D2 M3
      (reducedHdrAdl HS1 LS1 M3 rawXfer) (reducedLegAdl HS1 LS1 M3 rawXfer s.slot) :=
    c4S0.cc rfl hM3Eq (by
      rw [hNmW, hNiW]
      rfl) (by
      rw [hNmW, hNiW, hOracEq]
      rfl)
  have c4B := quad_transport_other_pfl qf H.hiBuy H.hiSell c4S
    ⟨c3Bb.rd, c3Bb.rm, c3Bb.rh, c3Bb.rl, MemStackOr.refl _ _⟩
  have hW04 : MemStackOr s s4 (QuadWall d m pSell pBuy) :=
    ((((MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiBuy) hWckAl)).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadL qf H.hiSell) (op17_wall_of_ctx fS c2S))).trans_same
      (MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiBuy) (op17_wall_of_ctx fB c3B))).trans_same
      ((MemStackOr.weaken (fun _ h => h.elim) m3b).trans_same
        (MemStackOr.weaken (fun _ => op17_to_quadL qf H.hiSell) (op17_wall_of_ctx fS c4S)))
  have bClk := getClockSlot_belowSp (H.room.mono (by omega)) hClkExec.run
  have bAl := findOrAllocLegSlot_belowSp qf.pfS hAlloc
  have bS := settleAndRefreshLeg_belowSp qf.pfL H.hiSell (roomAl.mono (by omega)) hSetS
  have bB := settleAndRefreshLeg_belowSp qf.pfS H.hiBuy (room2.mono (by omega)) hSetB
  have bD := debitLegRaw_belowSp qf.pfL H.hiSell (room3b.mono (by omega)) hDeb
  have hB04 : Below s s4 (QuadWall d m pSell pBuy) :=
    (((((Below.weaken (fun _ h => h.elim) ⟨bClk.1, bClk.2⟩).trans
      (Below.weaken (fun _ h => Or.inr (Or.inr (Or.inr h))) bAl)).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bB.1, bB.2⟩)).trans
      (Below.weaken (fun _ h => h.elim) (bCap.trans bRem))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hm => Or.inr (Or.inl hm))
        (fun hp => Or.inr (Or.inr (Or.inl hp)))) ⟨bD.1.mem, bD.2.2⟩)
  have hSp04 : StackStep s s4 224 := by
    rcases hCkStep with ⟨a0, b0⟩
    rcases spSetS with ⟨a1, b1⟩
    rcases spSetB with ⟨a2, b2⟩
    rcases spCap with ⟨a3, b3⟩
    rcases spRem with ⟨a4, b4⟩
    rcases spDeb with ⟨a5, b5⟩
    have hspAl : sAl.stackSp.toNat = sCk.stackSp.toNat := congrArg UInt64.toNat spAl
    rw [hspAl] at a1 b1
    exact ⟨by omega, by omega⟩
  exact ⟨⟨sCk, sAl, s2, s3, s3a, s3b, s4, hClk, hCkMem, cSCk.rm, cSCk.rl, hFindS_ck, hAlloc,
    cBAl.rl, hSetS, hSetB, c3S.rl, hCap, hRemChk, hDeb, hW04, hB04, hSp04,
    (spDeb.room_after room3b).mono (by omega),
    fun j hj hneJ =>
      (Ctx.other_leg qf.pfL H.hiSell hj hneJ.symm c4S).trans
        ((Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl m3b fun _ _ h => h).trans
        ((foreign_leg qf.swap H.hiBuy hj (op17_wall_of_ctx fB c3B)).trans
        ((Ctx.other_leg qf.pfL H.hiSell hj hneJ.symm c2S).trans
        ((foreign_leg qf.swap H.hiBuy hj hWckAl).trans
        (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h))))),
    fun j hj hneJ =>
      (foreign_leg qf H.hiSell hj (op17_wall_of_ctx fS c4S)).trans
        ((Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl m3b fun _ _ h => h).trans
        ((Ctx.other_leg qf.pfS H.hiBuy hj hneJ.symm c3B).trans
        ((foreign_leg qf H.hiSell hj (op17_wall_of_ctx fS c2S)).trans
        ((Ctx.other_leg qf.pfS H.hiBuy hj hneJ.symm cBAl).trans
        (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h))))),
    ⟨c4S.rd, c4S.rm, c4S.rh, c4S.rl, MemStackOr.refl _ _⟩,
    ⟨c4B.rd, c4B.rm, c4B.rh, c4B.rl, MemStackOr.refl _ _⟩⟩⟩

end Percolator.Verify.TypedOp23LpGrowStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowStep."

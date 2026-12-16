import Percolator.Verify.AbstractOp23LpGrowInv
import Percolator.Verify.AbstractLiqMode1StackFrame
import Percolator.Verify.AbstractOp23SettledStep

/-!
Constructive forward prefix (`getClockSlot`..`debitLegRaw`) for `tradeCore` hand-off modes
(`mode = 2` Long->Long, `mode = 3` Short->Short) covering Case A (`unalloc | flat`) and
Case B (`sameSide`) on post-ADL markets with arbitrary unsettled PnL.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedAdlReducePrims Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg)
open Percolator.Verify.AbstractLiqMode1StackFrame (findOrAllocLegSlot_belowSp settleAndRefreshLeg_belowSp)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledRefresh
open Percolator.Verify.AbstractOp23LpGrowModel Percolator.Verify.AbstractOp23LpGrowPrims
open Percolator.Verify.AbstractOp23LpGrowHyps Percolator.Verify.AbstractOp23LpGrowInv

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
  have hInv2 := (lpSettleM_inv kind M1 H.HBuy LBuy0).trans (settleFullM_inv H.M H.HSell H.LSell)
  have fS := qf.pfL.leg H.hiSell
  have fB := qf.pfS.leg H.hiBuy
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s (H.room.mono (by omega)) H.align
  subst hrClk
  have hClk := (AbstractVaultSpecs.kernel_getClock_iff ..).mpr hClkExec.run
  have hCkMem : MemStackOr s sCk (fun _ => False) := hClkExec.mem
  have hCkStep : StackStep s sCk 40 := by
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      MathAuto.toNat_sub_eq (Nat.le_trans (by decide) H.room.1)
    unfold StackStep
    rw [spCk, hSub]
    omega
  have roomCk : StackRoom sCk 920 := hCkStep.room_after H.room
  have hMkCk : readPubkey sCk H.mktKey = mk := by
    simpa only [u64_add_0] using
      hCkMem.readPubkey_outside H.mktKeyValid (off := 0) (by decide) fun _ _ h => h
  have hAgr : ∀ {p n : UInt64}, SpanValid p n → ∀ x, inSpan p n x → sCk.mem x = s.mem x := fun vp x hx =>
    hCkMem x (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)
  have hFindS_ck := findLegLoop_of_mem_agree qf.pfL H.M.marketId 0 (hAgr qf.pfL.vp) H.findSell
  have cSCk := H.cSell.stackOnly fS hCkMem
  have cBCk := H.cBuy.stackOnly fB hCkMem
  have hLegB : ∀ j : UInt64, j.toNat < 8 → Leg.read sCk (legPtrAt pBuy j) = Leg.read s (legPtrAt pBuy j) :=
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h
  obtain ⟨sAl, hAlloc, cBAl, spAl, _⟩ := findOrAllocLegSlot_any_exists qf.pfS kind H.hiBuy
    ⟨cBCk.rd, cBCk.rm, cBCk.rh, cBCk.rl, MemStackOr.refl _ _⟩ H.mktKey H.M.marketId
    H.mktKeyValid H.mktKeyDisjBuy
    (fun hk => ⟨fun j hj => hLegB j hj ▸ (H.lpAlloc hk).1 j hj,
      fun j hj => hLegB j (Nat.lt_trans hj H.hiBuy) ▸ (H.lpAlloc hk).2.1 j hj, (H.lpAlloc hk).2.2⟩)
    (fun hk => ⟨findLegLoop_of_mem_agree qf.pfS H.M.marketId 0 (hAgr qf.pfS.vp) (H.lpHit hk).1,
      (H.lpHit hk).2.1.trans hMkCk.symm⟩)
  rw [hMkCk] at cBAl
  have hWckAl := op17_wall_of_ctx fB cBAl
  have roomAl : StackRoom sAl 920 := roomCk.of_sp_eq spAl
  have cSAl := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy cBAl
    ⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩
  obtain ⟨hRedPos, hRedLe, _, _⟩ := sideRedVal_props H.oiPos H.adlOk H.mktSell H.qtyPos H.qtyLeCap
  have hRawS : 0 < H.LSell.rawBasis.toNat := Nat.lt_of_lt_of_le hRedPos (UInt64.le_iff_toNat_le.mp hRedLe)
  have hTgt : hoTargetSide reqMode ≠ SIDE_FLAT := by
    rcases H.modeValid with rfl | rfl
    all_goals decide
  have hSideNeS : H.LSell.side ≠ SIDE_FLAT := H.sideSell ▸ hTgt
  obtain ⟨s2, hSetS, spSetS, c2S⟩ := settleAndRefreshLeg_general_exists qf.pfL H.hiSell s.slot cSAl
    (roomAl.mono (by omega)) hSideNeS hRawS H.settleSell
  have c2B := quad_transport_other_pfl qf H.hiBuy H.hiSell c2S
    ⟨cBAl.rd, cBAl.rm, cBAl.rh, cBAl.rl, MemStackOr.refl _ _⟩
  have room2 : StackRoom s2 864 := spSetS.room_after roomAl
  obtain ⟨s3, hSetB, spSetB, c3B⟩ := settleAndRefreshLeg_lp_exists qf.pfS kind H.hiBuy s.slot c2B
    (room2.mono (by omega)) (by
      cases kind
      · exact rfl
      · exact H.lpSide
      · exact ⟨H.lpSide.1 ▸ hTgt, H.lpSide.2⟩) H.settleBuy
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
  obtain ⟨s4, nM, nI, hDeb, spDeb, hnM, hnI, c4S0, _⟩ := debitLegRaw_reduce_exists qf.pfL H.hiSell
    rawXfer s.slot ⟨c3Sb.rd, c3Sb.rm, c3Sb.rh, c3Sb.rl, MemStackOr.refl _ _⟩
    (room3b.mono (by omega)) hSideNeS hRedPos hRedLe
    (fun h => H.cntSell h) (fun h => hInv2.minMm.symm ▸ H.fullMmSell h)
    (fun h => hInv2.minMm.symm ▸ H.fullImSell h) H.fitsDebSell
  have hD := debitedMkt_inv M2 LS1 rawXfer
  rw [← hD.2.2.2.2.2.2.2.2.1] at hnM
  rw [← hD.2.2.2.2.2.2.2.1] at hnI
  obtain rfl := UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnM)
  obtain rfl := UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hnI)
  have c4S : Ctx s3b s4 d m pSell (legPtrAt pSell H.slotSell) D2 M3
      (reducedHdrAdl HS1 LS1 M3 rawXfer) (reducedLegAdl HS1 LS1 M3 rawXfer s.slot) :=
    c4S0.cc rfl rfl rfl (by
      rw [← hD.2.2.2.2.2.2.2.2.2.2.2.2.2]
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
  have hSp04 : StackStep s s4 224 := (((((hCkStep.trans (AbstractKernelInvPfl.StackStep.of_eq spAl spSetS)).trans
    spSetB).trans spCap).trans spRem).trans spDeb).mono (by decide)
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
        ((Ctx.other_leg qf.pfS H.hiBuy hj hneJ.symm cBAl).trans (hLegB j hj))))),
    ⟨c4S.rd, c4S.rm, c4S.rh, c4S.rl, MemStackOr.refl _ _⟩,
    ⟨c4B.rd, c4B.rm, c4B.rh, c4B.rl, MemStackOr.refl _ _⟩⟩⟩

end Percolator.Verify.AbstractOp23LpGrowStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowStep."

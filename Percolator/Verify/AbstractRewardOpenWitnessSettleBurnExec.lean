import Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep
import Percolator.Verify.AbstractRewardOpenOp3

/-!
Replays `RewardModule.dispatch ACC_MEM_LO wSettleS0` into `wSettle_burnProg_exact` and ties the
exact post-state memory directly to `wSettleState.mem`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenOp3
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessPost3 Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx Percolator.Verify.AbstractRewardOpenWitnessSettlePre
open Percolator.Verify.AbstractRewardOpenWitnessSettleGuards Percolator.Verify.AbstractRewardOpenWitnessPost5
open Percolator.Verify.AbstractRewardOpenWitnessSettleBurnStep

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem handleSettle_eq_tail {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid) (P : SvmState → Prop)
    (h : ∃ u, settleTail n cfg ep esc tm tp au s = .ok () u ∧ P u) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ P u := by
  obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, g0, l0, m0, g1, l1, m1, k1⟩ := guards
  unfold RewardModule.handleSettleEpoch
  iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
    fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
  exact h

private theorem endBoundsOfGeo {cfg ep au esc tm tp sink : AccountView}
    (G : GeoS cfg ep au esc tm tp sink) :
    (ep.dataPtr + EpochOff.endSlot).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ x, Sp (ep.dataPtr + EpochOff.endSlot) 8 x → ¬ x.toNat < STACK_MEM_HI.toNat) := by
  have dEnd := (settleDpFacts _ _ _ _ _ _ _ G).dEnd
  have cEnd : EpochOff.endSlot.toNat = 88 := rfl
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  refine ⟨by omega, fun x hx => ?_⟩
  unfold Sp at hx
  omega

theorem wSettle_dispatch_exact :
    ∃ u, RewardModule.dispatch ACC_MEM_LO wSettleS0 = .ok () u ∧
      u.readU64 ((wSettleSlot 3).dataPtr + 64) = 0 ∧
      u.readU64 ((wSettleSlot 4).dataPtr + 36) = 490 ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.settled) 1 x →
        ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.quotePaid) 8 x →
        ¬ Sp ((wSettleSlot 0).dataPtr + 344) 56 x →
        ¬ Sp ((wSettleSlot 3).dataPtr + 64) 8 x →
        ¬ Sp ((wSettleSlot 4).dataPtr + 36) 8 x →
        u.mem x = wSettleS0.mem x) := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  have hCore := complete_settleCore wDb4_inv rfl wSettle_reads (by
    rw [hVc, wSettleView_ep, hVe]
    exact wSettle_req)
  rw [hVc, wSettleView_ep, hVe] at hCore
  have hGeo := wSettle_burnPre.geo
  rw [hVc, wSettleView_ep, hVe] at hGeo
  have hGeo0 := hGeo
  obtain ⟨hEndFit, hEndOut⟩ := endBoundsOfGeo hGeo0
  have hTot0 : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) = 510 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
      EpochOff.totalBids (hFit (by decide) wSettle_S1)).trans wDb3_ep_totalBids
  unfold RewardModule.dispatch
  refine seq_ld wSettle_dispatchAt.parse ?_
  refine seq_req wSettle_dispatchAt.len ?_
  refine seq_ld rfl ?_
  simp only [UInt64.add_zero, wSettle_dispatchAt.op]
  change ∃ u, RewardModule.handleSettleEpoch ACC_MEM_LO wSettleS0 = .ok () u ∧ _
  obtain ⟨c1, c2, c3, c4, c5⟩ := wSettle_cs
  refine handleSettle_eq_tail wSettle_dispatchAt.parse c1 c2 c3 c4 c5 wSettle_guards _ ?_
  unfold settleTail
  refine seq_ld rfl ?_
  refine seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hCore.activePos)) ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  refine seq_req hCore.epKey ?_
  refine seq_ld rfl ?_
  have hSet : (wSettleS0.readU8 ((wSettleSlot 1).dataPtr + EpochOff.settled) == 0) = true := by
    rw [hCore.settled0]
    decide
  refine seq_req hSet ?_
  refine seq_getSlot (hCore.room.mono (by omega)) hCore.align ?_
  intro z1 hFr1 hMeta1 _hSlot1
  have hFrW1 : FrW wSettleS0 z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  have hRoom1 : StackRoom z1 8 := by
    have a1 := hFr1.1.1
    have a2 := hCore.room.1
    exact ⟨by omega, Nat.le_trans hFr1.1.2 hCore.room.2⟩
  have hRoom465 : StackRoom z1 465 := by
    have a1 := hFr1.1.1
    have a2 := hCore.room.1
    exact ⟨by omega, Nat.le_trans hFr1.1.2 hCore.room.2⟩
  refine seq_ld rfl ?_
  rw [hFrW1.rd64 _ hEndFit hEndOut]
  refine seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr hCore.slotGe)) ?_
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := settleMid_loadsPk _ _ _ _ _ _ _ _ _ hGeo0 hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ := settleMid_loadsRd _ _ _ _ _ _ _ _ _ hGeo0 hFrW1
  dsimp only
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl1, hl2]
  refine seq_req hCore.escKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl3, hl4]
  refine seq_req hCore.tmKey ?_
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [hl5, hl6]
  refine seq_req hCore.tpKey ?_
  refine seq_ld rfl ?_
  rw [hl7]
  refine seq_ld rfl ?_
  rw [hl8]
  refine seq_ld rfl ?_
  rw [hl9]
  refine seq_ld rfl ?_
  rw [hl10]
  refine seq_ld rfl ?_
  rw [hl11]
  refine seq_ld rfl ?_
  rw [hl12]
  have hPos : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) > 0 := by
    rw [hTot0]
    decide
  rw [ite_eq_left hPos]
  have hDenN : (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) +
      wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat =
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)).toNat +
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat :=
    u64_add_toNat_noWrap hCore.denomFit
  have hFlEq : floorMulDiv (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) +
          wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat =
      epochQuotePaidNat (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat := by
    rw [hDenN]
    unfold epochQuotePaidNat batchPayoutNat floorMulDiv
    have hGt := UInt64.lt_iff_toNat_lt.mp hPos
    rw [ite_eq_right (by omega)]
  have hBnd : floorMulDiv (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids)).toNat
        (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) +
          wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 := by
    rw [hFlEq]
    exact Nat.lt_of_le_of_lt (epochQuotePaid_le_pot _ _ _).1
      (wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.quotePot)).toNat_lt
  have hNz : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) +
      wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids) ≠ 0 := by
    intro hZ
    have h1 := congrArg UInt64.toNat hZ
    rw [hDenN] at h1
    have hGt := UInt64.lt_iff_toNat_lt.mp hPos
    simp only [UInt64.toNat_zero] at h1
    omega
  refine seq_add hCore.denomFit ?_
  refine seq_mul_meta hNz hBnd hRoom1 ?_
  intro r z2 hFr2 hMeta2 hrNat
  rw [hFlEq] at hrNat
  have hFrW2 : FrW wSettleS0 z2 (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    hFrW1.trans (FrW.ofFr hFr2)
  have hMetaT2 : TailMeta wSettleS0 z2 := hMeta1.trans hMeta2
  have hRoom2 : StackRoom z2 457 := by
    have a1 := hFr2.1.1
    have a2 := hRoom465.1
    exact ⟨by omega, Nat.le_trans hFr2.1.2 hRoom465.2⟩
  rw [ite_eq_left (beq_iff_eq.mpr wSettle_mode)]
  exact wSettle_burnProg_exact hCore hFrW2 hMetaT2 hRoom2 hrNat

theorem wSettleState_exact :
    wSettleState.readU64 ((wSettleSlot 3).dataPtr + 64) = 0 ∧
    wSettleState.readU64 ((wSettleSlot 4).dataPtr + 36) = 490 ∧
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.settled) 1 x →
      ¬ Sp ((wSettleSlot 1).dataPtr + EpochOff.quotePaid) 8 x →
      ¬ Sp ((wSettleSlot 0).dataPtr + 344) 56 x →
      ¬ Sp ((wSettleSlot 3).dataPtr + 64) 8 x →
      ¬ Sp ((wSettleSlot 4).dataPtr + 36) 8 x →
      wSettleState.mem x = wSettleS0.mem x) := by
  obtain ⟨u, hRun, hE, hM, hMem⟩ := wSettle_dispatch_exact
  have hEq := dispatch_linked_eq_op3 wDb4_inv wIdsDistinct wSettle_bound (by decide)
  have hL : RewardModule.dispatch ACC_MEM_LO (serializeLinked wSettleTx wLayout3 wCoreProg wDb4) =
      .ok () wSettleState := (Classical.choose_spec wSettle_exec).1
  rw [hL, hRun] at hEq
  have hS := ((SvmStep.ok.injEq _ _ _ _).mp hEq).2
  have hMemEq : wSettleState.mem = u.mem := (congrArg SvmState.mem hS).trans rfl
  have hRd (p : Ptr) : wSettleState.readU64 p = u.readU64 p := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hMemEq]
  refine ⟨(hRd _).trans hE, (hRd _).trans hM, fun x a b c d e f => ?_⟩
  rw [hMemEq]
  exact hMem x a b c d e f

end Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec.wSettleState_exact
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec."

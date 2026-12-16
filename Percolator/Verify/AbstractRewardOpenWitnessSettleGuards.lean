import Percolator.Verify.AbstractRewardOpenWitnessSettlePre

/-!
`VerifiedSettleRequest`, `SettleGuards`, cursor chain, and `burnMode = 0` check for `wSettleTx`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleGuards

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountOpStart
open Percolator.Verify.AbstractRewardAccountOpBid Percolator.Verify.AbstractRewardAccountOpSettle
open Percolator.Verify.AbstractRewardAccountOpClaim Percolator.Verify.AbstractRewardAccountVerifiedTrace
open Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessPost3 Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx
open Percolator.Verify.AbstractRewardOpenWitnessSettlePre

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1
private theorem hFitLt {a b c : Nat} (h1 : a < b) (h2 : c = b) : a < c := h2 ▸ h1

theorem wSettle_req :
    VerifiedSettleRequest wSettleS0 (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 3)
      (wSettleSlot 4) (wSettleSlot 5) := by
  have hI1 := txSlot_info (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
  have hI3 := txSlot_info (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
  have hI4 := txSlot_info (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
  have hI5 := txSlot_info (L := wLayout3) wSettle_bounds (j := 5) (by decide) (wSettle_nd (by decide))
  have hAct : wSettleS0.readU64 ((wSettleSlot 0).dataPtr + RewOff.activeQuote) = 510 := by
    rw [txSlot_u64 (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
      RewOff.activeQuote (hFit (by decide) wSettle_S0)]
    change dbWord wDb3 wCfgKey RewOff.activeQuote = 510
    unfold dbWord dbData
    rw [wDb3_cfg]
    exact wDb2_cfg_activeQuote
  have hEnd : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.endSlot) = 21 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
      EpochOff.endSlot (hFit (by decide) wSettle_S1)).trans wDb3_ep_endSlot
  have hTot : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.totalBids) = 510 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
      EpochOff.totalBids (hFit (by decide) wSettle_S1)).trans wDb3_ep_totalBids
  have hVirt : wSettleS0.readU64 ((wSettleSlot 1).dataPtr + EpochOff.virtBids) = 510 :=
    (txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
      EpochOff.virtBids (hFit (by decide) wSettle_S1)).trans wDb3_ep_virtBids
  have hK1 : readPubkey wSettleS0 (wSettleSlot 1).keyPtr = wEpKey := hI1.2.2.2.1
  have hK3 : readPubkey wSettleS0 (wSettleSlot 3).keyPtr = wTargetEscrow := hI3.2.2.2.1
  have hK4 : readPubkey wSettleS0 (wSettleSlot 4).keyPtr = wTargetMint := hI4.2.2.2.1
  have hK5 : readPubkey wSettleS0 (wSettleSlot 5).keyPtr = splTokenProgId := hI5.2.2.2.1
  refine
    { activePos := by
        rw [hAct]
        decide
      epKey := by
        rw [hK1, txSlot_pk (L := wLayout3) wSettle_bounds (j := 0) (by decide)
          (wSettle_nd (by decide)) RewOff.activeEpochAcc (hFit (by decide) wSettle_S0)]
        change decide (wEpKey = byteArrayReadPubkey (dbData wDb3 wCfgKey) RewOff.activeEpochAcc.toNat) = true
        have hEq : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := by
          unfold dbData
          rw [wDb3_cfg]
        rw [hEq]
        change decide (wEpKey = dbPubkey wDb2 wCfgKey RewOff.activeEpochAcc) = true
        rw [wDb2_cfg_activeEpochAcc]
        decide
      slotGe := by
        rw [hEnd]
        decide
      escKey := by
        rw [hK3, wSettle_cfg_pk RewOff.targetEscrow (by decide) wTargetEscrow (by decide)]
        decide
      tmKey := by
        rw [hK4, wSettle_cfg_pk RewOff.targetMint (by decide) wTargetMint (by decide)]
        decide
      tpKey := by
        rw [hK5, wSettle_cfg_pk RewOff.targetTokProg (by decide) splTokenProgId (by decide)]
        decide
      room := ⟨by decide, by decide⟩
      align := by decide
      virt3 := by
        rw [hVirt]
        decide
      denomFit := by
        rw [hTot, hVirt]
        decide }

theorem wSettle_guards :
    SettleGuards wSettleS0 8 (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 2)
      (wSettleSlot 3) (wSettleSlot 4) (wSettleSlot 5) wSettle_dispatchAt.pid := by
  have hI0 := txSlot_info (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
  have hI1 := txSlot_info (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
  have hI2 := txSlot_info (L := wLayout3) wSettle_bounds (j := 2) (by decide) (wSettle_nd (by decide))
  have hI3 := txSlot_info (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
  have hI4 := txSlot_info (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
  have hI5 := txSlot_info (L := wLayout3) wSettle_bounds (j := 5) (by decide) (wSettle_nd (by decide))
  have hK0 : readPubkey wSettleS0 (wSettleSlot 0).keyPtr = wCfgKey := hI0.2.2.2.1
  have hLow (data : ByteArray) : (byteArrayReadU64 data 0).toUInt32 = byteArrayReadU32 data 0 := by
    change ((byteArrayReadU32 data 0).toUInt64 ||| ((byteArrayReadU32 data 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 :=
      UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    rw [hSh, UInt32.or_zero]
  have hCfgD : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := by
    unfold dbData
    rw [wDb3_cfg]
  refine
    { six := by decide
      nd0 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI0.2.2.1
      nd1 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI1.2.2.1
      nd2 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI2.2.2.1
      nd3 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI3.2.2.1
      nd4 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI4.2.2.1
      nd5 := by
        unfold SvmState.readU8
        exact beq_iff_eq.mpr hI5.2.2.1
      wCfg := by
        unfold SvmState.readU8
        exact bne_iff_ne.mpr (hI0.2.2.2.2.2.2.2.2.1.mpr (by decide))
      wEp := by
        unfold SvmState.readU8
        exact bne_iff_ne.mpr (hI1.2.2.2.2.2.2.2.2.1.mpr (by decide))
      cfgOwn := decide_eq_true (hI0.2.2.2.2.1.trans (by
        rw [wSettle_pid]
        change (wDb3.acctOrEmpty wCfgKey).owner = wProgId
        rw [wDb3_cfg]
        exact wDb2_cfg_owner))
      cfgLen := beq_iff_eq.mpr (hI0.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wSettle_S0))
      cfgMagic := beq_iff_eq.mpr (by
        rw [txSlot_u32 (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
          RewOff.magic (hFit (by decide) wSettle_S0)]
        change byteArrayReadU32 (dbData wDb3 wCfgKey) 0 = MAGIC_REWARD
        rw [hCfgD]
        have hEq : byteArrayReadU32 (dbData wDb2 wCfgKey) 0 = byteArrayReadU32 wCfgData 0 := by
          unfold byteArrayReadU32
          rw [wDb2_cfg_byte (Or.inl (by decide)), wDb2_cfg_byte (Or.inl (by decide)),
            wDb2_cfg_byte (Or.inl (by decide)), wDb2_cfg_byte (Or.inl (by decide))]
        rw [hEq, show wCfgData = baOfFn 400 wCfgFn from rfl, baOfFn_readU32 400 wCfgFn 0 (by decide)]
        decide)
      epOwn := decide_eq_true (hI1.2.2.2.2.1.trans (wDb3_ep_owner.trans wSettle_pid.symm))
      epLen := beq_iff_eq.mpr (hI1.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wSettle_S1))
      epMagic := beq_iff_eq.mpr (by
        rw [txSlot_u32 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
          EpochOff.magic (hFit (by decide) wSettle_S1)]
        change byteArrayReadU32 (dbData wDb3 wEpKey) 0 = MAGIC_EPOCH
        rw [← hLow]
        exact wDb3_ep_magic)
      epCfg := decide_eq_true (by
        rw [txSlot_pk (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
          EpochOff.cfg (hFit (by decide) wSettle_S1), hK0]
        exact wDb3_ep_cfg) }

theorem wSettle_cs :
    (wSettleSlot 0).nextCursor wSettleS0 = .ok (wSettleSlot 1) wSettleS0 ∧
    (wSettleSlot 1).nextCursor wSettleS0 = .ok (wSettleSlot 2) wSettleS0 ∧
    (wSettleSlot 2).nextCursor wSettleS0 = .ok (wSettleSlot 3) wSettleS0 ∧
    (wSettleSlot 3).nextCursor wSettleS0 = .ok (wSettleSlot 4) wSettleS0 ∧
    (wSettleSlot 4).nextCursor wSettleS0 = .ok (wSettleSlot 5) wSettleS0 := by
  have hv := txValid (L := wLayout3) wSettle_bounds
  have hLen8 : (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers).length = 8 :=
    txAccSpecs_length wDb4 wSettleTx.metas wSettleTx.signers
  exact ⟨hv.nextCursor_at (hFitLt (by decide) hLen8), hv.nextCursor_at (hFitLt (by decide) hLen8),
    hv.nextCursor_at (hFitLt (by decide) hLen8), hv.nextCursor_at (hFitLt (by decide) hLen8),
    hv.nextCursor_at (hFitLt (by decide) hLen8)⟩

theorem wSettle_mode : wSettleS0.readU8 ((wSettleSlot 0).dataPtr + RewOff.burnMode) = 0 := by
  unfold SvmState.readU8
  rw [txSlot_u8 (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
    RewOff.burnMode (hFit (by decide) wSettle_S0)]
  change byteArrayRead (dbData wDb3 wCfgKey) RewOff.burnMode.toNat = 0
  have hCfg : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := congrArg ChainAcct.data wDb3_cfg
  rw [hCfg, wDb2_cfg_byte (Or.inl (by decide))]
  rw [show wCfgData = baOfFn 400 wCfgFn from rfl,
    baOfFn_read 400 wCfgFn RewOff.burnMode.toNat (by decide)]
  decide

end Percolator.Verify.AbstractRewardOpenWitnessSettleGuards

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleGuards.wSettle_req
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleGuards.wSettle_guards
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleGuards."

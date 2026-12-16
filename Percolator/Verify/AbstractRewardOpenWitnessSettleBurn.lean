import Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec

/-!
Committed `AccountDb` postconditions on `wDb5` after Step 5 (`SettleEpoch`, Op 3, SPL Burn):
escrow balance debit (`510 → 0`), target mint supply burn (`1000 → 490`), and preserved
`wCfgKey` bytes `< 344` and `wEpKey` bytes `< 72` (`≠ 4`) for Step 6 (`ClaimQuote`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleBurn

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart Percolator.Verify.AbstractRewardOpenWitnessPost3
open Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessSettleTx Percolator.Verify.AbstractRewardOpenWitnessSettlePre
open Percolator.Verify.AbstractRewardOpenWitnessSettleGuards Percolator.Verify.AbstractRewardOpenWitnessPost5
open Percolator.Verify.AbstractRewardOpenWitnessSettleBurnExec

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

/-- Committed SPL burn escrow balance debit on `wDb5` (`510 → 0`). -/
theorem wDb5_esc_amount : dbWord wDb5 wTargetEscrow 64 = 0 :=
  (txSlot_commit_word (L := wLayout3) (sPost := wSettleState) wSettle_bounds (j := 3)
    (by decide) (wSettle_nd (by decide)) rfl (by decide) (wSettle_len_eq (j := 3) (by decide))
    64 (hFit (by decide) wSettle_S3)).trans wSettleState_exact.1

/-- Committed SPL burn target-mint supply reduction on `wDb5` (`1000 → 490`). -/
theorem wDb5_tMint_supply : dbWord wDb5 wTargetMint 36 = 490 :=
  (txSlot_commit_word (L := wLayout3) (sPost := wSettleState) wSettle_bounds (j := 4)
    (by decide) (wSettle_nd (by decide)) rfl (by decide) (wSettle_len_eq (j := 4) (by decide))
    36 (hFit (by decide) wSettle_S4)).trans wSettleState_exact.2.1

theorem wDb5_esc_size : (wDb5.acctOrEmpty wTargetEscrow).data.size = 165 := by
  rw [wDb5_slot_acct (j := 3) (k := wTargetEscrow) (by decide) rfl (by decide),
    readChainAcctFromSlot_size, wSettle_len_toNat (j := 3) (by decide)]
  exact wSettle_S3

theorem wDb5_esc_owner : (wDb5.acctOrEmpty wTargetEscrow).owner = splTokenProgId := by
  rw [wDb5_slot_acct (j := 3) (k := wTargetEscrow) (by decide) rfl (by decide), readChainAcctFromSlot_owner,
    (wSettle_hdr_info (j := 3) (by decide)).2.1]
  exact wDb3_esc_owner

private theorem settleSlotDisj {cfg ep au esc tm tp sink : AccountView}
    (G : GeoS cfg ep au esc tm tp sink) :
    (∀ i, i < 344 →
      let x := cfg.dataPtr + UInt64.ofNat i
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ Sp (ep.dataPtr + EpochOff.settled) 1 x ∧
      ¬ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x ∧ ¬ Sp (cfg.dataPtr + 344) 56 x ∧
      ¬ Sp (esc.dataPtr + 64) 8 x ∧ ¬ Sp (tm.dataPtr + 36) 8 x) ∧
    (∀ i, i < 72 → i ≠ 4 →
      let x := ep.dataPtr + UInt64.ofNat i
      STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ Sp (ep.dataPtr + EpochOff.settled) 1 x ∧
      ¬ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x ∧ ¬ Sp (cfg.dataPtr + 344) 56 x ∧
      ¬ Sp (esc.dataPtr + 64) 8 x ∧ ¬ Sp (tm.dataPtr + 36) 8 x) := by
  have hdp := settleDpFacts _ _ _ _ _ _ _ G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dCfg := hdp.dCfg
  have dEp := hdp.dEp
  have dSet := hdp.dSet
  have dQp := hdp.dQp
  have dEscB := hdp.dEscB
  have dTm := hdp.dTm
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have c36 : (36 : UInt64).toNat = 36 := rfl
  have c344 : (344 : UInt64).toNat = 344 := rfl
  have cSet : EpochOff.settled.toNat = 4 := rfl
  have cQp : EpochOff.quotePaid.toNat = 72 := rfl
  have h344 : (cfg.dataPtr + 344).toNat = cfg.toNat + 88 + 344 := by
    rw [u64_add_toNat_noWrap (by omega), dCfg, c344]
  have hTm36 : (tm.dataPtr + 36).toNat = tm.toNat + 88 + 36 := by
    rw [u64_add_toNat_noWrap (by omega), dTm, c36]
  have hU : UInt64.size = 2 ^ 64 := rfl
  refine ⟨fun i hiLt => ?_, fun i hiLt hne => ?_⟩
  · have hI : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt (by omega)
    have hX : (cfg.dataPtr + UInt64.ofNat i).toNat = cfg.toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), dCfg, hI]
    refine ⟨by omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega⟩
  · have hI : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt (by omega)
    have hX : (ep.dataPtr + UInt64.ofNat i).toNat = ep.toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), dEp, hI]
    refine ⟨by omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega,
      fun h => by
        unfold Sp at h
        omega⟩

private theorem wSettle_geo_slots :
    GeoS (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 2) (wSettleSlot 3)
      (wSettleSlot 4) (wSettleSlot 5) (wSettleSlot 6) := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  have hG := wSettle_burnPre.geo
  rw [hVc, wSettleView_ep, hVe] at hG
  exact hG

/-- Every `wCfgKey` byte below offset `296` is preserved from `wCfgData` on `wDb5`. -/
theorem wDb5_cfg_byte_lo {i : Nat} (hi : i < 296) :
    byteArrayRead (dbData wDb5 wCfgKey) i = byteArrayRead wCfgData i := by
  obtain ⟨a, b, c, d, e, f⟩ := (settleSlotDisj wSettle_geo_slots).1 i (by omega)
  have hB := txSlot_commit_byte_eq (L := wLayout3) (c := wDb4) (tx := wSettleTx) (sPost := wSettleState)
    wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide)) (k := wCfgKey) rfl (by decide)
    (wSettle_len_eq (j := 0) (by decide)) (wSettle_S0.symm ▸ (by omega : i < 400))
    (wSettleState_exact.2.2 _ a b c d e f)
  change byteArrayRead (dbData wDb5 wCfgKey) i = byteArrayRead (dbData wDb4 wCfgKey) i at hB
  rw [hB]
  change byteArrayRead (dbData wDb3 wCfgKey) i = byteArrayRead wCfgData i
  have hD : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := congrArg ChainAcct.data wDb3_cfg
  rw [hD]
  exact wDb2_cfg_byte (Or.inl hi)

/-- Every `wEpKey` byte below offset `72` (except `EpochOff.settled = 4`) is preserved from `wDb3`. -/
theorem wDb5_ep_byte_lo {i : Nat} (hi : i < 72) (hne : i ≠ 4) :
    byteArrayRead (dbData wDb5 wEpKey) i = byteArrayRead (dbData wDb3 wEpKey) i := by
  obtain ⟨a, b, c, d, e, f⟩ := (settleSlotDisj wSettle_geo_slots).2 i hi hne
  exact txSlot_commit_byte_eq (L := wLayout3) (c := wDb4) (tx := wSettleTx) (sPost := wSettleState)
    wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide)) rfl (by decide)
    (wSettle_len_eq (j := 1) (by decide)) (wSettle_S1.symm ▸ (by omega : i < 112))
    (wSettleState_exact.2.2 _ a b c d e f)

theorem wDb5_ep_word_lo {off : UInt64} (hLo : 8 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 72) :
    dbWord wDb5 wEpKey off = dbWord wDb3 wEpKey off := by
  unfold dbWord
  exact byteArrayReadU64_eq_of_bytes fun i hi => wDb5_ep_byte_lo (by omega) (by omega)

theorem wDb5_ep_magic : byteArrayReadU32 (dbData wDb5 wEpKey) 0 = MAGIC_EPOCH := by
  have hEq : byteArrayReadU32 (dbData wDb5 wEpKey) 0 = byteArrayReadU32 (dbData wDb3 wEpKey) 0 := by
    unfold byteArrayReadU32
    rw [wDb5_ep_byte_lo (by decide) (by decide), wDb5_ep_byte_lo (by decide) (by decide),
      wDb5_ep_byte_lo (by decide) (by decide), wDb5_ep_byte_lo (by decide) (by decide)]
  rw [hEq]
  have hLow (data : ByteArray) : (byteArrayReadU64 data 0).toUInt32 = byteArrayReadU32 data 0 := by
    change ((byteArrayReadU32 data 0).toUInt64 ||| ((byteArrayReadU32 data 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 := UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    rw [hSh, UInt32.or_zero]
  rw [← hLow]
  exact wDb3_ep_magic

theorem wDb5_ep_cfg : dbPubkey wDb5 wEpKey EpochOff.cfg = wCfgKey := by
  have hEq : dbPubkey wDb5 wEpKey EpochOff.cfg = dbPubkey wDb3 wEpKey EpochOff.cfg := by
    unfold dbPubkey
    apply byteArrayReadPubkey_eq_of_bytes
    intro i hi
    have : EpochOff.cfg.toNat = 8 := rfl
    exact wDb5_ep_byte_lo (by omega) (by omega)
  exact hEq.trans wDb3_ep_cfg

theorem wDb5_ep_epochId : dbWord wDb5 wEpKey EpochOff.epochId = 1 :=
  (wDb5_ep_word_lo (by decide) (by decide)).trans wDb3_ep_epochId

theorem wDb5_ep_quotePot : dbWord wDb5 wEpKey EpochOff.quotePot = 510 :=
  (wDb5_ep_word_lo (by decide) (by decide)).trans wDb3_ep_quotePot

theorem wDb5_ep_virtBids : dbWord wDb5 wEpKey EpochOff.virtBids = 510 :=
  (wDb5_ep_word_lo (by decide) (by decide)).trans wDb3_ep_virtBids

theorem wDb5_ep_totalBids : dbWord wDb5 wEpKey EpochOff.totalBids = 510 :=
  (wDb5_ep_word_lo (by decide) (by decide)).trans wDb3_ep_totalBids

end Percolator.Verify.AbstractRewardOpenWitnessSettleBurn

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurn.wDb5_esc_amount
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurn.wDb5_tMint_supply
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurn.wDb5_cfg_byte_lo
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleBurn.wDb5_ep_totalBids
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleBurn."

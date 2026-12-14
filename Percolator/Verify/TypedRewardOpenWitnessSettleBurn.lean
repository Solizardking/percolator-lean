import Percolator.Verify.TypedRewardOpenWitnessSettleBurnExec

/-!
Committed `AccountDb` postconditions on `wDb5` after Step 5 (`SettleEpoch`, Op 3, SPL Burn):
- committed target escrow debit (`dbWord wDb5 wTargetEscrow 64 = 0`, down from `510`),
- committed target mint supply burn (`dbWord wDb5 wTargetMint 36 = 490`, down from `1000`),
- preserved `wCfgKey` bytes `< 344` and `wEpKey` bytes `< 72` (`≠ 4`) for Step 6 (`ClaimQuote`).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessSettleBurn

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessPost3
open Percolator.Verify.TypedRewardOpenWitnessPost3B
open Percolator.Verify.TypedRewardOpenWitnessSettleTx
open Percolator.Verify.TypedRewardOpenWitnessSettlePre
open Percolator.Verify.TypedRewardOpenWitnessPost5
open Percolator.Verify.TypedRewardOpenWitnessSettleBurnExec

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
  rw [wDb5_slot_acct (j := 3) (k := wTargetEscrow) (by decide) rfl (by decide),
    readChainAcctFromSlot_owner]
  have hI3 := txSlot_info (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
  have hOwn : readPubkey wSettleState (wSettleSlot 3).ownerPtr =
      readPubkey wSettleS0 (wSettleSlot 3).ownerPtr := by
    have h40 : ((V wSettleTx wDb4 3).ownerPtr).toNat = (V wSettleTx wDb4 3).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    apply readPubkey_eq_of_mem_agree (by
      dsimp only [wSettleSlot]
      omega)
    intro x hx
    unfold inSpanNat at hx
    dsimp only [wSettleSlot] at hx
    have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hNotSp (k : Nat) (hk : k < 8) (w : Nat)
        (hSz : w ≤ (wDb4.acctOrEmpty (wSettleTx.metas[k]'hk).key).data.size) :
        ¬ Sp (wSettleSlot k).dataPtr w x := by
      intro hIn
      have hIk := txSlot_info (L := wLayout3) wSettle_bounds hk (wSettle_nd hk)
      have hDk : (V wSettleTx wDb4 k).dataPtr.toNat = (V wSettleTx wDb4 k).toNat + 88 :=
        u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold Sp at hIn
      dsimp only [wSettleSlot] at hIn
      by_cases hEq : 3 = k
      · subst hEq
        omega
      · have hD := txSlot_disj wSettle_bounds (by decide) hk hEq (wSettle_nd (by decide)) (wSettle_nd hk)
        omega
    exact wSettle_post.2.2.2.2.2.2.2.2.2.2 x fun hW => by
      rcases hW with hSt | h0 | h1 | h3 | h4 | h6
      · omega
      · exact hNotSp 0 (by decide) 400 (hFit (by decide) wSettle_S0) h0
      · exact hNotSp 1 (by decide) 112 (hFit (by decide) wSettle_S1) h1
      · exact hNotSp 3 (by decide) 165 (hFit (by decide) wSettle_S3) h3
      · exact hNotSp 4 (by decide) 82 (hFit (by decide) wSettle_S4) h4
      · exact hNotSp 6 (by decide) 165 (hFit (by decide) wSettle_S6) h6
  exact (hOwn.trans hI3.2.2.2.2.1).trans wDb3_esc_owner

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
  unfold dbData
  rw [wDb5_slot_acct (j := 0) (k := wCfgKey) (by decide) rfl (by decide)]
  have hL := (wSettle_len_toNat (j := 0) (by decide)).trans wSettle_S0
  have hLt : i < (wSettleState.readU64 (wSettleSlot 0 + ABI.accDataLenOffset)).toNat := by
    rw [hL]
    omega
  rw [readChainAcctFromSlot_byte _ _ _ _ i hLt]
  obtain ⟨a, b, c, d, e, f⟩ := (settleSlotDisj wSettle_geo_slots).1 i (by omega)
  rw [wSettleState_exact.2.2 _ a b c d e f]
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hI : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt (by omega)
  have hRd := txSlot_u8 (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
    (UInt64.ofNat i) (by
      rw [hI, wSettle_S0]
      omega)
  rw [hRd]
  have hK : dbByte wDb4 (wSettleTx.metas[0]'(by decide)).key (UInt64.ofNat i) =
      dbByte wDb4 wCfgKey (UInt64.ofNat i) :=
    congrArg (fun p => dbByte wDb4 p (UInt64.ofNat i)) rfl
  rw [hK]
  unfold dbByte dbData
  rw [hI]
  change byteArrayRead (dbData wDb3 wCfgKey) i = byteArrayRead wCfgData i
  have hD : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := congrArg ChainAcct.data wDb3_cfg
  rw [hD]
  exact wDb2_cfg_byte (Or.inl hi)

/-- Every `wEpKey` byte below offset `72` (except `EpochOff.settled = 4`) is preserved from `wDb3`. -/
theorem wDb5_ep_byte_lo {i : Nat} (hi : i < 72) (hne : i ≠ 4) :
    byteArrayRead (dbData wDb5 wEpKey) i = byteArrayRead (dbData wDb3 wEpKey) i := by
  unfold dbData
  rw [wDb5_slot_acct (j := 1) (k := wEpKey) (by decide) rfl (by decide)]
  have hL := (wSettle_len_toNat (j := 1) (by decide)).trans wSettle_S1
  have hLt : i < (wSettleState.readU64 (wSettleSlot 1 + ABI.accDataLenOffset)).toNat := by
    rw [hL]
    omega
  rw [readChainAcctFromSlot_byte _ _ _ _ i hLt]
  obtain ⟨a, b, c, d, e, f⟩ := (settleSlotDisj wSettle_geo_slots).2 i hi hne
  rw [wSettleState_exact.2.2 _ a b c d e f]
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hI : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt (by omega)
  have hRd := txSlot_u8 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
    (UInt64.ofNat i) (by
      rw [hI, wSettle_S1]
      omega)
  rw [hRd]
  have hK : dbByte wDb4 (wSettleTx.metas[1]'(by decide)).key (UInt64.ofNat i) =
      dbByte wDb4 wEpKey (UInt64.ofNat i) :=
    congrArg (fun p => dbByte wDb4 p (UInt64.ofNat i)) rfl
  rw [hK]
  unfold dbByte dbData
  rw [hI]
  rfl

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
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 :=
      UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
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

end Percolator.Verify.TypedRewardOpenWitnessSettleBurn

#print axioms Percolator.Verify.TypedRewardOpenWitnessSettleBurn.wDb5_esc_amount
#print axioms Percolator.Verify.TypedRewardOpenWitnessSettleBurn.wDb5_tMint_supply
#print axioms Percolator.Verify.TypedRewardOpenWitnessSettleBurn.wDb5_cfg_byte_lo
#print axioms Percolator.Verify.TypedRewardOpenWitnessSettleBurn.wDb5_ep_totalBids
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessSettleBurn."

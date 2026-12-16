import Percolator.Verify.AbstractRewardOpenWitnessPost3B

/-!
Step 4 (`wDb3 → wDb4`, `slot := 21`) and transaction setup / serialized geometry for Step 5
(`wSettleTx`, compiled `RewardModule.dispatch` Op 3 `SettleEpoch`, `burnMode = 0`, SPL Burn).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessSettleTx

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenTrace
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart Percolator.Verify.AbstractRewardOpenWitnessBidTx
open Percolator.Verify.AbstractRewardOpenWitnessPost3 Percolator.Verify.AbstractRewardOpenWitnessPost3B

/-- Step 4: advance slot from `10` to `21` (`≥ ep.endSlot = 21`) so the epoch can settle. -/
noncomputable def wDb4 : AccountDb := { wDb3 with slot := 21 }

theorem wDb4_trace : OpenRewardDbTrace wRewAuth wCoreProg wLayout0 wDb0 wLayout3 wDb4 :=
  .step wDb3_trace (.slot (L := wLayout3) (c := wDb3) 21 (by
    rw [wDb3_slot]
    decide))

theorem wDb4_inv : CompleteRewardDbInv wRewAuth wLayout3 wDb4 :=
  (openRewardDbTrace_preserves_inv wInitialInv wIdsDistinct wDb4_trace).1

theorem wDb4_acct (k : Pubkey) : wDb4.acctOrEmpty k = wDb3.acctOrEmpty k := rfl
theorem wDb4_slot : wDb4.slot = 21 := rfl

/-- Step 5 (`SettleEpoch`, Op 3, SPL burn): 6 handler accounts + read-only `wQuoteVault` and
`wBidRec` for `RewardDbReadback` and `GeoS` sink geometry. -/
def wSettleTx : RewardDbTxn :=
  { metas :=
      [ { key := wCfgKey, isWritable := true },
        { key := wEpKey, isWritable := true },
        { key := wRewAuth, isWritable := false },
        { key := wTargetEscrow, isWritable := true },
        { key := wTargetMint, isWritable := true },
        { key := splTokenProgId, isWritable := false },
        { key := wQuoteVault, isWritable := false },
        { key := wBidRec, isWritable := false } ]
    signers := []
    ix := ByteArray.mk #[3] }

theorem wSettle_nd {j : Nat} (hj : j < wSettleTx.metas.length) :
    ((txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers)[j]'(txAccSpecs_length wDb4 wSettleTx.metas
      wSettleTx.signers ▸ hj)).isDup = false :=
  txNonDup_of_nodup (by decide) hj

theorem wSettle_S0 : (wDb4.acctOrEmpty (wSettleTx.metas[0]'(by decide)).key).data.size = 400 := by
  change (wDb3.acctOrEmpty wCfgKey).data.size = 400
  rw [wDb3_cfg]
  exact wDb2_cfg_size

theorem wSettle_S1 : (wDb4.acctOrEmpty (wSettleTx.metas[1]'(by decide)).key).data.size = 112 :=
  wDb3_ep_size

theorem wSettle_S2 : (wDb4.acctOrEmpty (wSettleTx.metas[2]'(by decide)).key).data.size = 0 := by
  change (wDb3.acctOrEmpty wRewAuth).data.size = 0
  rw [wDb3_rewAuth, wDb2_rewAuth]
  rfl

theorem wSettle_S3 : (wDb4.acctOrEmpty (wSettleTx.metas[3]'(by decide)).key).data.size = 165 :=
  wDb3_esc_size

theorem wSettle_S4 : (wDb4.acctOrEmpty (wSettleTx.metas[4]'(by decide)).key).data.size = 82 := by
  change (wDb3.acctOrEmpty wTargetMint).data.size = 82
  rw [wDb3_tMint, wDb2_tMint]
  change wTargetMintData.size = 82
  unfold wTargetMintData
  exact baOfFn_size 82 _

theorem wSettle_S5 : (wDb4.acctOrEmpty (wSettleTx.metas[5]'(by decide)).key).data.size = 0 := by
  change (wDb3.acctOrEmpty splTokenProgId).data.size = 0
  rw [wDb3_splTok, wDb2_splTok]
  rfl

theorem wSettle_S6 : (wDb4.acctOrEmpty (wSettleTx.metas[6]'(by decide)).key).data.size = 165 := by
  change (wDb3.acctOrEmpty wQuoteVault).data.size = 165
  rw [wDb3_qv]
  exact wDb2_qv_size

theorem wSettle_S7 : (wDb4.acctOrEmpty (wSettleTx.metas[7]'(by decide)).key).data.size = 120 :=
  wDb3_bidRec_size

theorem wSettle_sz : ∀ m ∈ wSettleTx.metas, (wDb4.acctOrEmpty m.key).data.size ≤ 500 := by
  have hLe {a b : Nat} (h1 : a = b) (h2 : b ≤ 500) : a ≤ 500 := h1 ▸ h2
  intro m hm
  simp only [wSettleTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hLe wSettle_S0 (by decide)
  · exact hLe wSettle_S1 (by decide)
  · exact hLe wSettle_S2 (by decide)
  · exact hLe wSettle_S3 (by decide)
  · exact hLe wSettle_S4 (by decide)
  · exact hLe wSettle_S5 (by decide)
  · exact hLe wSettle_S6 (by decide)
  · exact hLe wSettle_S7 (by decide)

theorem wSettle_bounds : AgaveTxBounds wDb4 wSettleTx.metas wSettleTx.signers wSettleTx.ix :=
  txBounds_of_le500 (by decide) (by decide) wSettle_sz

theorem wSettle_bound : wSettleTx.Bound wLayout3 wDb4 :=
  ⟨wSettle_bounds, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl,
    fun h => absurd h (by decide), defaultCpiHandler_satisfies_cpiPolicyAgaveStrict wProgId⟩

noncomputable abbrev wSettleS0 : SvmState := wSettleTx.serialize wLayout3 wDb4
noncomputable abbrev wSettleSlot (j : Nat) : AccountView := V wSettleTx wDb4 j

/-- View map sending each tracked layout key to its serialized slot in `wSettleTx`. -/
noncomputable def wSettleView (k : Pubkey) : AccountView :=
  if k = wCfgKey then wSettleSlot 0
  else if k = wEpKey then wSettleSlot 1
  else if k = wTargetEscrow then wSettleSlot 3
  else if k = wQuoteVault then wSettleSlot 6
  else if k = wBidRec then wSettleSlot 7
  else wSettleSlot 0

theorem wSettleView_cfg : wSettleView wCfgKey = wSettleSlot 0 := by
  unfold wSettleView
  simp only [↓reduceIte]

theorem wSettleView_ep : wSettleView wEpKey = wSettleSlot 1 := by
  unfold wSettleView
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem wSettleView_esc : wSettleView wTargetEscrow = wSettleSlot 3 := by
  unfold wSettleView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wSettleView_qv : wSettleView wQuoteVault = wSettleSlot 6 := by
  unfold wSettleView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wSettleView_bidRec : wSettleView wBidRec = wSettleSlot 7 := by
  unfold wSettleView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

private theorem wSettle_step_le {j k : Nat} (hk : k = j + 1) (hj : k < 8) :
    (V wSettleTx wDb4 j).toNat + 88 + (wDb4.acctOrEmpty (wSettleTx.metas[j]'(by
      have hML : wSettleTx.metas.length = 8 := rfl
      omega)).key).data.size ≤
      (V wSettleTx wDb4 k).toNat := by
  subst hk
  have hML : wSettleTx.metas.length = 8 := rfl
  have hD := txSlot_disj wSettle_bounds (i := j) (j := j + 1) (by omega) (by omega) (by omega)
    (wSettle_nd (by omega)) (wSettle_nd (by omega))
  have hHv := txValid (L := wLayout3) wSettle_bounds
  have hL : (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers).length = 8 :=
    txAccSpecs_length wDb4 wSettleTx.metas wSettleTx.signers
  have hM := accOffsetNat_mono (accs := txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers)
    (i := j) (j := j + 1) (by omega) (by omega)
  have h1 := hHv.accPtr_toNat (k := j) (by omega)
  have h2 := hHv.accPtr_toNat (k := j + 1) (by omega)
  dsimp only [V] at hD ⊢
  omega

theorem wSettle_geo :
    GeoS (wSettleSlot 0) (wSettleSlot 1) (wSettleSlot 2) (wSettleSlot 3)
      (wSettleSlot 4) (wSettleSlot 5) (wSettleSlot 6) := by
  have h0 := wSettle_step_le (j := 0) (k := 1) rfl (by decide)
  have h1 := wSettle_step_le (j := 1) (k := 2) rfl (by decide)
  have h2 := wSettle_step_le (j := 2) (k := 3) rfl (by decide)
  have h3 := wSettle_step_le (j := 3) (k := 4) rfl (by decide)
  have h4 := wSettle_step_le (j := 4) (k := 5) rfl (by decide)
  have h5 := wSettle_step_le (j := 5) (k := 6) rfl (by decide)
  rw [wSettle_S0] at h0
  rw [wSettle_S1] at h1
  rw [wSettle_S2, Nat.add_zero] at h2
  rw [wSettle_S3] at h3
  rw [wSettle_S4] at h4
  rw [wSettle_S5, Nat.add_zero] at h5
  have hI0 := (txSlot_info (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))).1
  have hI6 := (txSlot_info (L := wLayout3) wSettle_bounds (j := 6) (by decide) (wSettle_nd (by decide))).2.1
  rw [wSettle_S6] at hI6
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hNw : (wSettleSlot 6).toNat + 152 < 2 ^ 64 := by
    clear h0 h1 h2 h3 h4 h5 hI0 hSlo
    dsimp only [wSettleSlot]
    omega
  exact ⟨h0, h1, h2, h3, h4, h5, Nat.le_trans hSlo hI0, hNw⟩

theorem wSettle_parse :
    parseIxOnly ACC_MEM_LO wSettleS0 =
      .ok (8, wSettleSlot 0,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers) + 8
          len := UInt64.ofNat wSettleTx.ix.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers) + 8 +
          UInt64.ofNat wSettleTx.ix.size) wSettleS0 := by
  have hv := txValid (L := wLayout3) wSettle_bounds
  have hLen8 : (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers).length = 8 :=
    txAccSpecs_length wDb4 wSettleTx.metas wSettleTx.signers
  have h := hv.parseIxOnly_valid
  rw [hLen8] at h
  exact h

theorem wSettle_op :
    wSettleS0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers) + 8) = 3 := by
  dsimp only [wSettleS0]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  have hB := serializeTx_ix_byte wDb4 wSettleTx.metas wSettleTx.signers wSettleTx.ix wProgId
    wSettle_bounds.2.2 (i := 0) (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hB
  exact hB

noncomputable def wSettle_dispatchAt : DispatchAt ACC_MEM_LO wSettleS0 (wSettleSlot 0) 3 :=
  { n := 8
    ix := { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers) + 8
            len := UInt64.ofNat wSettleTx.ix.size }
    pid := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb4 wSettleTx.metas wSettleTx.signers) + 8 +
      UInt64.ofNat wSettleTx.ix.size
    parse := wSettle_parse
    len := by decide
    op := wSettle_op }

theorem wSettle_pid : readPubkey wSettleS0 wSettle_dispatchAt.pid = wProgId := by
  dsimp only [wSettleS0, wSettle_dispatchAt]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact serializeTx_progId_eq wDb4 wSettleTx.metas wSettleTx.signers wSettleTx.ix wProgId
    wSettle_bounds

end Percolator.Verify.AbstractRewardOpenWitnessSettleTx

#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleTx.wDb4_trace
#print axioms Percolator.Verify.AbstractRewardOpenWitnessSettleTx.wSettle_geo
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessSettleTx."

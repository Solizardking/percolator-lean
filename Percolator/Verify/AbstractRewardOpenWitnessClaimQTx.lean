import Percolator.Verify.AbstractRewardOpenWitnessSettleBurn

/-!
Transaction definition, serialized slot bounds, `DispatchAt`, and `RewardDbReadback` for Step 6
(`ClaimQuote`, Op 4) on `wDb5` under layout `wLayout5`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessClaimQTx

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessPost3 Percolator.Verify.AbstractRewardOpenWitnessPost3B
open Percolator.Verify.AbstractRewardOpenWitnessPost5 Percolator.Verify.AbstractRewardOpenWitnessSettleBurn

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

/-- Step 6 transaction: compiled `RewardModule.dispatch` Op 4 (`ClaimQuote`) with bidder signer,
closing `wBidRec`, refunding rent to `wBidder`, and paying `255` quote atoms to `wBidderQuoteTok`. -/
def wClaimTx : RewardDbTxn :=
  { metas :=
      [ ⟨wCfgKey, true⟩, ⟨wEpKey, true⟩, ⟨wBidRec, true⟩, ⟨wBidder, true⟩, ⟨wRewAuth, false⟩,
        ⟨wQuoteVault, true⟩, ⟨wBidderQuoteTok, true⟩, ⟨wQuoteMint, false⟩, ⟨splTokenProgId, false⟩,
        ⟨wTargetEscrow, false⟩ ]
    signers := [wBidder]
    ix := ByteArray.mk #[4] }

theorem wClaim_nd {j : Nat} (hj : j < wClaimTx.metas.length) :
    ((txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers)[j]'(txAccSpecs_length wDb5 wClaimTx.metas
      wClaimTx.signers ▸ hj)).isDup = false :=
  txNonDup_of_nodup (by decide) hj

theorem wClaim_S0 : (wDb5.acctOrEmpty (wClaimTx.metas[0]'(by decide)).key).data.size = 400 := wDb5_cfg_size
theorem wClaim_S1 : (wDb5.acctOrEmpty (wClaimTx.metas[1]'(by decide)).key).data.size = 112 := wDb5_ep_size
theorem wClaim_S2 : (wDb5.acctOrEmpty (wClaimTx.metas[2]'(by decide)).key).data.size = 120 := by
  change (wDb5.acctOrEmpty wBidRec).data.size = 120
  rw [wDb5_bidRec]
  exact wDb3_bidRec_size
theorem wClaim_S3 : (wDb5.acctOrEmpty (wClaimTx.metas[3]'(by decide)).key).data.size = 0 := by
  change (wDb5.acctOrEmpty wBidder).data.size = 0
  rw [wDb5_bidder, wDb3_bidder, wDb2_bidder]
  rfl
theorem wClaim_S4 : (wDb5.acctOrEmpty (wClaimTx.metas[4]'(by decide)).key).data.size = 0 := by
  change (wDb5.acctOrEmpty wRewAuth).data.size = 0
  rw [wDb5_rewAuth, wDb3_rewAuth, wDb2_rewAuth]
  rfl
theorem wClaim_S5 : (wDb5.acctOrEmpty (wClaimTx.metas[5]'(by decide)).key).data.size = 165 := by
  change (wDb5.acctOrEmpty wQuoteVault).data.size = 165
  rw [wDb5_qv, wDb3_qv]
  exact wDb2_qv_size
theorem wClaim_S6 : (wDb5.acctOrEmpty (wClaimTx.metas[6]'(by decide)).key).data.size = 165 := by
  change (wDb5.acctOrEmpty wBidderQuoteTok).data.size = 165
  rw [wDb5_bQT, wDb3_bQT, wDb2_bQT]
  rfl
theorem wClaim_S7 : (wDb5.acctOrEmpty (wClaimTx.metas[7]'(by decide)).key).data.size = 82 := by
  change (wDb5.acctOrEmpty wQuoteMint).data.size = 82
  rw [wDb5_qMint, wDb3_qMint, wDb2_qMint]
  rfl
theorem wClaim_S8 : (wDb5.acctOrEmpty (wClaimTx.metas[8]'(by decide)).key).data.size = 0 := by
  change (wDb5.acctOrEmpty splTokenProgId).data.size = 0
  rw [wDb5_splTok, wDb3_splTok, wDb2_splTok]
  rfl
theorem wClaim_S9 : (wDb5.acctOrEmpty (wClaimTx.metas[9]'(by decide)).key).data.size = 165 := wDb5_esc_size

theorem wClaim_sz : ∀ m ∈ wClaimTx.metas, (wDb5.acctOrEmpty m.key).data.size ≤ 500 := by
  have hLe {a b : Nat} (h1 : a = b) (h2 : b ≤ 500) : a ≤ 500 := h1 ▸ h2
  intro m hm
  simp only [wClaimTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hLe wClaim_S0 (by decide)
  · exact hLe wClaim_S1 (by decide)
  · exact hLe wClaim_S2 (by decide)
  · exact hLe wClaim_S3 (by decide)
  · exact hLe wClaim_S4 (by decide)
  · exact hLe wClaim_S5 (by decide)
  · exact hLe wClaim_S6 (by decide)
  · exact hLe wClaim_S7 (by decide)
  · exact hLe wClaim_S8 (by decide)
  · exact hLe wClaim_S9 (by decide)

theorem wClaim_bounds : AgaveTxBounds wDb5 wClaimTx.metas wClaimTx.signers wClaimTx.ix :=
  txBounds_of_le500 (by decide) (by decide) wClaim_sz

theorem wClaim_bound : wClaimTx.Bound wLayout5 wDb5 :=
  ⟨wClaim_bounds, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => rfl, defaultCpiHandler_satisfies_cpiPolicyAgaveStrict wProgId⟩

noncomputable abbrev wClaimS0 : SvmState := wClaimTx.serialize wLayout5 wDb5
noncomputable abbrev wClaimSlot (j : Nat) : AccountView := V wClaimTx wDb5 j

noncomputable def wClaimView (k : Pubkey) : AccountView :=
  if k = wCfgKey then wClaimSlot 0
  else if k = wEpKey then wClaimSlot 1
  else if k = wBidRec then wClaimSlot 2
  else if k = wQuoteVault then wClaimSlot 5
  else wClaimSlot 9

theorem wClaimView_cfg : wClaimView wCfgKey = wClaimSlot 0 := by
  unfold wClaimView
  rw [ite_eq_left rfl]

theorem wClaimView_ep : wClaimView wEpKey = wClaimSlot 1 := by
  unfold wClaimView
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem wClaimView_rc : wClaimView wBidRec = wClaimSlot 2 := by
  unfold wClaimView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wClaimView_qv : wClaimView wQuoteVault = wClaimSlot 5 := by
  unfold wClaimView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wClaimView_esc : wClaimView wTargetEscrow = wClaimSlot 9 := by
  unfold wClaimView
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem wClaim_parse :
    parseIxOnly ACC_MEM_LO wClaimS0 =
      .ok (10, wClaimSlot 0,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers) + 8
          len := UInt64.ofNat wClaimTx.ix.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers) + 8 +
          UInt64.ofNat wClaimTx.ix.size) wClaimS0 := by
  have hv := txValid (L := wLayout5) wClaim_bounds
  have hLen : (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers).length = 10 :=
    txAccSpecs_length wDb5 wClaimTx.metas wClaimTx.signers
  have h := hv.parseIxOnly_valid
  rw [hLen] at h
  exact h

theorem wClaim_op :
    wClaimS0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers) + 8) = 4 := by
  dsimp only [wClaimS0]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  have hB := serializeTx_ix_byte wDb5 wClaimTx.metas wClaimTx.signers wClaimTx.ix wProgId
    wClaim_bounds.2.2 (i := 0) (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hB
  exact hB

noncomputable def wClaim_dispatchAt : DispatchAt ACC_MEM_LO wClaimS0 (wClaimSlot 0) 4 :=
  { n := 10
    ix := { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers) + 8
            len := UInt64.ofNat wClaimTx.ix.size }
    pid := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb5 wClaimTx.metas wClaimTx.signers) + 8 +
      UInt64.ofNat wClaimTx.ix.size
    parse := wClaim_parse
    len := by decide
    op := wClaim_op }

theorem wClaim_pid : readPubkey wClaimS0 wClaim_dispatchAt.pid = wProgId := by
  dsimp only [wClaimS0, wClaim_dispatchAt]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact serializeTx_progId_eq wDb5 wClaimTx.metas wClaimTx.signers wClaimTx.ix wProgId wClaim_bounds

private theorem wClaim_rd_u64 (j : Nat) (hj : j < 10) (k : Pubkey)
    (hk : (wClaimTx.metas[j]'hj).key = k) (off : UInt64)
    (ho : off.toNat + 8 ≤ (wDb5.acctOrEmpty (wClaimTx.metas[j]'hj).key).data.size) :
    wClaimS0.readU64 ((wClaimSlot j).dataPtr + off) = dbWord wDb5 k off :=
  (txSlot_u64 (L := wLayout5) wClaim_bounds (j := j) hj (wClaim_nd hj) off ho).trans
    (congrArg (fun p => dbWord wDb5 p off) hk)

private theorem epoch_ext {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Nat} {g1 g2 : List Nat}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) (hf : f1 = f2) (hg : g1 = g2) :
    Epoch.mk a1 b1 c1 d1 e1 f1 g1 = Epoch.mk a2 b2 c2 d2 e2 f2 g2 := by
  subst ha
  subst hb
  subst hc
  subst hd
  subst he
  subst hf
  subst hg
  rfl

theorem wClaim_reads : RewardDbReadback wLayout5 wDb5 wClaimView wClaimS0 := by
  have hVc : wClaimView wLayout5.cfgKey = wClaimSlot 0 :=
    (congrArg wClaimView (rfl : wLayout5.cfgKey = wCfgKey)).trans wClaimView_cfg
  have hVq : wClaimView wLayout5.quoteVaultKey = wClaimSlot 5 :=
    (congrArg wClaimView (rfl : wLayout5.quoteVaultKey = wQuoteVault)).trans wClaimView_qv
  have hVe : wClaimView wLayout5.targetEscrowKey = wClaimSlot 9 :=
    (congrArg wClaimView (rfl : wLayout5.targetEscrowKey = wTargetEscrow)).trans wClaimView_esc
  have hWep (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      wClaimS0.readU64 ((wClaimSlot 1).dataPtr + off) = dbWord wDb5 wEpKey off :=
    wClaim_rd_u64 1 (by decide) wEpKey rfl off (hFit ho wClaim_S1)
  have hWrc : wClaimS0.readU64 ((wClaimSlot 2).dataPtr + BidOff.amount) = dbWord wDb5 wBidRec BidOff.amount :=
    wClaim_rd_u64 2 (by decide) wBidRec rfl BidOff.amount (hFit (by decide) wClaim_S2)
  refine
    { activeQuote := by
        rw [hVc]
        exact wClaim_rd_u64 0 (by decide) wLayout5.cfgKey rfl RewOff.activeQuote (hFit (by decide) wClaim_S0)
      rollover := by
        rw [hVc]
        exact wClaim_rd_u64 0 (by decide) wLayout5.cfgKey rfl RewOff.rolloverQuote (hFit (by decide) wClaim_S0)
      pending := by
        rw [hVc]
        exact wClaim_rd_u64 0 (by decide) wLayout5.cfgKey rfl RewOff.pendingClaims (hFit (by decide) wClaim_S0)
      quote := by
        unfold splBalance
        rw [hVq]
        exact wClaim_rd_u64 5 (by decide) wLayout5.quoteVaultKey rfl SPL_TOKEN_AMOUNT_OFF
          (hFit (by decide) wClaim_S5)
      target := by
        unfold splBalance
        rw [hVe]
        exact wClaim_rd_u64 9 (by decide) wLayout5.targetEscrowKey rfl SPL_TOKEN_AMOUNT_OFF
          (hFit (by decide) wClaim_S9)
      activeData := fun _ hk => nomatch hk
      activeFlag := fun _ hk => nomatch hk
      settledData := fun p hm => by
        obtain rfl : p = (wEpKey, [wBidRec]) := List.mem_singleton.mp hm
        change readEpoch wClaimS0 (wClaimView wEpKey) [wClaimView wBidRec] = dbEpoch wDb5 wEpKey [wBidRec]
        rw [wClaimView_ep, wClaimView_rc]
        exact epoch_ext
          (congrArg UInt64.toNat (hWep EpochOff.quotePot (by decide)))
          (congrArg UInt64.toNat (hWep EpochOff.totalBids (by decide)))
          (congrArg UInt64.toNat (hWep EpochOff.virtBids (by decide)))
          (congrArg UInt64.toNat (hWep EpochOff.quotePaid (by decide)))
          (congrArg UInt64.toNat (hWep EpochOff.claimedBids (by decide)))
          (congrArg UInt64.toNat (hWep EpochOff.claimedQuote (by decide)))
          (congrArg (fun x : UInt64 => [x.toNat]) hWrc)
      settledFlag := fun p hm => by
        obtain rfl : p = (wEpKey, [wBidRec]) := List.mem_singleton.mp hm
        unfold SvmState.readU8
        rw [wClaimView_ep]
        exact (txSlot_u8 (L := wLayout5) wClaim_bounds (j := 1) (by decide) (wClaim_nd (j := 1) (by decide))
          EpochOff.settled (hFit (by decide) wClaim_S1)).trans
          (congrArg (fun p => dbByte wDb5 p EpochOff.settled)
            (rfl : (wClaimTx.metas[1]'(by decide)).key = wEpKey)) }

end Percolator.Verify.AbstractRewardOpenWitnessClaimQTx

#print axioms Percolator.Verify.AbstractRewardOpenWitnessClaimQTx.wClaim_reads
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessClaimQTx."

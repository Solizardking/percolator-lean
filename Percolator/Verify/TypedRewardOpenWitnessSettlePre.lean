import Percolator.Verify.TypedRewardOpenWitnessSettleTx

/-!
Instantiates `RewardDbReadback`, `BurnPre`, `VerifiedSettleRequest`, and `SettleGuards`
on `wSettleTx` (`wDb4`) for compiled `RewardModule.dispatch` Op 3 (`SettleEpoch`, SPL burn).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessSettlePre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitness
open Percolator.Verify.TypedRewardOpenWitnessPost2
open Percolator.Verify.TypedRewardOpenWitnessTxUtil
open Percolator.Verify.TypedRewardOpenWitnessBidTx
open Percolator.Verify.TypedRewardOpenWitnessPost3
open Percolator.Verify.TypedRewardOpenWitnessPost3B
open Percolator.Verify.TypedRewardOpenWitnessSettleTx

private theorem hFit {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

theorem wSettle_cfg_pk (off : UInt64) (ho : off.toNat + 32 ≤ 296)
    (pk : Pubkey)
    (hv : Pubkey.mk (fnU64 wCfgFn off.toNat) (fnU64 wCfgFn (off.toNat + 8))
      (fnU64 wCfgFn (off.toNat + 16)) (fnU64 wCfgFn (off.toNat + 24)) = pk) :
    readPubkey wSettleS0 ((wSettleSlot 0).dataPtr + off) = pk := by
  rw [txSlot_pk (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide)) off
    (hFit (by omega) wSettle_S0)]
  change byteArrayReadPubkey (dbData wDb3 wCfgKey) off.toNat = pk
  have hCfg : dbData wDb3 wCfgKey = dbData wDb2 wCfgKey := by
    unfold dbData
    rw [wDb3_cfg]
  rw [hCfg]
  have hEq : byteArrayReadPubkey (dbData wDb2 wCfgKey) off.toNat =
      byteArrayReadPubkey wCfgData off.toNat := by
    unfold byteArrayReadPubkey
    have hW (k : Nat) (hk : k + 8 ≤ 296) :
        byteArrayReadU64 (dbData wDb2 wCfgKey) k = byteArrayReadU64 wCfgData k :=
      byteArrayReadU64_eq_of_bytes fun i hi => wDb2_cfg_byte (Or.inl (by omega))
    rw [hW off.toNat (by omega), hW (off.toNat + 8) (by omega),
      hW (off.toNat + 16) (by omega), hW (off.toNat + 24) (by omega)]
  exact hEq.trans ((baOfFn_readPk 400 wCfgFn off.toNat (by omega)).trans hv)

private theorem wSettle_rd_u64 (j : Nat) (hj : j < 8) (k : Pubkey)
    (hk : (wSettleTx.metas[j]'hj).key = k) (off : UInt64)
    (ho : off.toNat + 8 ≤ (wDb4.acctOrEmpty (wSettleTx.metas[j]'hj).key).data.size) :
    wSettleS0.readU64 ((wSettleSlot j).dataPtr + off) = dbWord wDb4 k off :=
  (txSlot_u64 (L := wLayout3) wSettle_bounds (j := j) hj (wSettle_nd hj) off ho).trans
    (congrArg (fun p => dbWord wDb4 p off) hk)

private theorem epoch_ext {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Nat} {g1 g2 : List Nat}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
    (he : e1 = e2) (hf : f1 = f2) (hg : g1 = g2) :
    Epoch.mk a1 b1 c1 d1 e1 f1 g1 = Epoch.mk a2 b2 c2 d2 e2 f2 g2 := by
  subst ha
  subst hb
  subst hc
  subst hd
  subst he
  subst hf
  subst hg
  rfl

private theorem wSettle_activeData :
    readEpoch wSettleS0 (wSettleSlot 1) [wSettleSlot 7] = dbEpoch wDb4 wEpKey [wBidRec] := by
  have hW (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      wSettleS0.readU64 ((wSettleSlot 1).dataPtr + off) = dbWord wDb4 wEpKey off :=
    wSettle_rd_u64 1 (by decide) wEpKey rfl off (hFit ho wSettle_S1)
  have hRc : wSettleS0.readU64 ((wSettleSlot 7).dataPtr + BidOff.amount) =
      dbWord wDb4 wBidRec BidOff.amount :=
    wSettle_rd_u64 7 (by decide) wBidRec rfl BidOff.amount (hFit (by decide) wSettle_S7)
  exact epoch_ext
    (congrArg UInt64.toNat (hW EpochOff.quotePot (by decide)))
    (congrArg UInt64.toNat (hW EpochOff.totalBids (by decide)))
    (congrArg UInt64.toNat (hW EpochOff.virtBids (by decide)))
    (congrArg UInt64.toNat (hW EpochOff.quotePaid (by decide)))
    (congrArg UInt64.toNat (hW EpochOff.claimedBids (by decide)))
    (congrArg UInt64.toNat (hW EpochOff.claimedQuote (by decide)))
    (congrArg (fun x : UInt64 => [x.toNat]) hRc)

private theorem wSettle_reads_q :
    splBalance wSettleS0 (wSettleView wLayout3.quoteVaultKey) =
      dbWord wDb4 wLayout3.quoteVaultKey SPL_TOKEN_AMOUNT_OFF := by
  have hVq : wSettleView wLayout3.quoteVaultKey = wSettleSlot 6 :=
    (congrArg wSettleView (rfl : wLayout3.quoteVaultKey = wQuoteVault)).trans wSettleView_qv
  unfold splBalance
  rw [hVq]
  exact wSettle_rd_u64 6 (by decide) wLayout3.quoteVaultKey rfl SPL_TOKEN_AMOUNT_OFF (hFit (by decide) wSettle_S6)

private theorem wSettle_reads_t :
    splBalance wSettleS0 (wSettleView wLayout3.targetEscrowKey) =
      dbWord wDb4 wLayout3.targetEscrowKey SPL_TOKEN_AMOUNT_OFF := by
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  unfold splBalance
  rw [hVe]
  exact wSettle_rd_u64 3 (by decide) wLayout3.targetEscrowKey rfl SPL_TOKEN_AMOUNT_OFF (hFit (by decide) wSettle_S3)

private theorem wSettle_reads_flag :
    ∀ key, wLayout3.activeEpoch? = some key →
      wSettleS0.readU8 ((wSettleView key).dataPtr + EpochOff.settled) = dbByte wDb4 key EpochOff.settled := by
  intro key hk
  obtain rfl : key = wEpKey := Option.some.inj hk.symm
  unfold SvmState.readU8
  rw [wSettleView_ep]
  exact (txSlot_u8 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
    EpochOff.settled (hFit (by decide) wSettle_S1)).trans
    (congrArg (fun p => dbByte wDb4 p EpochOff.settled) (rfl : (wSettleTx.metas[1]'(by decide)).key = wEpKey))

theorem wSettle_reads : RewardDbReadback wLayout3 wDb4 wSettleView wSettleS0 := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hAR : wLayout3.activeReceipts = [wBidRec] := rfl
  refine
    { activeQuote := by
        rw [hVc]
        exact wSettle_rd_u64 0 (by decide) wLayout3.cfgKey rfl RewOff.activeQuote (hFit (by decide) wSettle_S0)
      rollover := by
        rw [hVc]
        exact wSettle_rd_u64 0 (by decide) wLayout3.cfgKey rfl RewOff.rolloverQuote (hFit (by decide) wSettle_S0)
      pending := by
        rw [hVc]
        exact wSettle_rd_u64 0 (by decide) wLayout3.cfgKey rfl RewOff.pendingClaims (hFit (by decide) wSettle_S0)
      quote := wSettle_reads_q
      target := wSettle_reads_t
      activeData := fun key hk => by
        obtain rfl : key = wEpKey := Option.some.inj hk.symm
        rw [hAR, List.map_cons, List.map_nil, wSettleView_ep, wSettleView_bidRec]
        exact wSettle_activeData
      activeFlag := wSettle_reads_flag
      settledData := fun _ hp => nomatch hp
      settledFlag := fun _ hp => nomatch hp }

private noncomputable def wSettleBundle :
    TxSlotBundle wDb4 wSettleTx.metas wSettleTx.signers wSettleTx.ix wProgId 8 :=
  { hB := wSettle_bounds
    hLen := by decide
    hNonDup := fun i _ => wSettle_nd i.isLt }

private theorem wSettle_priv {j : Nat} (hj : j < 8)
    (hw : metaIsWritable wSettleTx.metas (wSettleTx.metas[j]'hj).key = true) :
    ∃ b, wSettleS0.callerSlotPrivileges (wSettleSlot j + 72) = some (b, true) := by
  have hP := wSettleBundle.bundle_callerSlotPrivileges_at (i := ⟨j, hj⟩) rfl
  refine ⟨decide (wSettleBundle.key ⟨j, hj⟩ ∈ wSettleTx.signers), ?_⟩
  dsimp only [wSettleS0, wSettleSlot, V]
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
  exact hP.trans (congrArg some (Prod.ext rfl hw))

theorem wSettle_burnPre :
    BurnPre wRewAuth wEpKey wLayout3 wDb4 wSettleTx wSettleView
      (wSettleSlot 2) (wSettleSlot 4) (wSettleSlot 5) (wSettleSlot 6) := by
  have hVc : wSettleView wLayout3.cfgKey = wSettleSlot 0 :=
    (congrArg wSettleView (rfl : wLayout3.cfgKey = wCfgKey)).trans wSettleView_cfg
  have hVe : wSettleView wLayout3.targetEscrowKey = wSettleSlot 3 :=
    (congrArg wSettleView (rfl : wLayout3.targetEscrowKey = wTargetEscrow)).trans wSettleView_esc
  have hI0 := txSlot_info (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
  have hI2 := txSlot_info (L := wLayout3) wSettle_bounds (j := 2) (by decide) (wSettle_nd (by decide))
  have hI3 := txSlot_info (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
  have hI4 := txSlot_info (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
  have hI5 := txSlot_info (L := wLayout3) wSettle_bounds (j := 5) (by decide) (wSettle_nd (by decide))
  have hEscD2 : dbData wDb2 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
    unfold dbData
    rw [wDb2_esc]
    rfl
  have hTmD4 : dbData wDb4 wTargetMint = wTargetMintData := by
    unfold dbData
    change (wDb3.acctOrEmpty wTargetMint).data = _
    rw [wDb3_tMint, wDb2_tMint]
    rfl
  refine
    { active := rfl
      reads := wSettle_reads
      geo := by
        rw [hVc, wSettleView_ep, hVe]
        exact wSettle_geo
      cfgKey := by
        rw [hVc]
        exact hI0.2.2.2.1
      auKey := hI2.2.2.2.1
      bumpEq := by
        rw [hVc]
        exact txSlot_u8 (L := wLayout3) wSettle_bounds (j := 0) (by decide) (wSettle_nd (by decide))
          RewOff.pdaBump (hFit (by decide) wSettle_S0)
      tokProg := hI5.2.2.2.1
      mintOwner := hI4.2.2.2.2.1.trans (by
        change (wDb3.acctOrEmpty wTargetMint).owner = splTokenProgId
        rw [wDb3_tMint, wDb2_tMint]
        rfl)
      escOwner := by
        rw [hVe]
        exact hI3.2.2.2.2.1.trans wDb3_esc_owner
      escMint := by
        rw [hVe, hI4.2.2.2.1]
        have h0 : (wSettleSlot 3).dataPtr = (wSettleSlot 3).dataPtr + 0 := (u64_add_0 _).symm
        rw [h0, txSlot_pk (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
          0 (hFit (by decide) wSettle_S3)]
        change byteArrayReadPubkey (dbData wDb3 wTargetEscrow) 0 = wTargetMint
        have hEq : byteArrayReadPubkey (dbData wDb3 wTargetEscrow) 0 =
            byteArrayReadPubkey (wSplAcctData wTargetMint wRewAuth 0) 0 := by
          unfold byteArrayReadPubkey
          have hW (k : Nat) (hk : k + 8 ≤ 32) :
              byteArrayReadU64 (dbData wDb3 wTargetEscrow) k =
                byteArrayReadU64 (wSplAcctData wTargetMint wRewAuth 0) k :=
            byteArrayReadU64_eq_of_bytes fun i hi =>
              (wDb3_esc_byte (by omega) (Or.inl (by omega))).trans (by rw [hEscD2])
          rw [hW 0 (by decide), hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
        rw [hEq]
        unfold wSplAcctData
        exact (baOfFn_readPk 165 _ 0 (by decide)).trans (by decide)
      escAuth := by
        rw [hVe]
        exact (txSlot_pk (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
          32 (hFit (by decide) wSettle_S3)).trans rfl
      escSize := by
        rw [hVe]
        exact hI3.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wSettle_S3)
      mintSize := hI4.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat wSettle_S4)
      mintInit := by
        have h := txSlot_u8 (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
          45 (hFit (by decide) wSettle_S4)
        exact h.trans (by
          change byteArrayRead (dbData wDb4 wTargetMint) 45 = 1
          rw [hTmD4]
          unfold wTargetMintData
          rw [baOfFn_read 82 _ 45 (by decide)]
          decide)
      escInit := by
        rw [hVe]
        exact txSlot_u8 (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
          108 (hFit (by decide) wSettle_S3)
      escNonNative := by
        rw [hVe]
        rw [txSlot_u32 (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
          109 (hFit (by decide) wSettle_S3)]
        change byteArrayReadU32 (dbData wDb3 wTargetEscrow) 109 = 0
        have hEq : byteArrayReadU32 (dbData wDb3 wTargetEscrow) 109 =
            byteArrayReadU32 (wSplAcctData wTargetMint wRewAuth 0) 109 := by
          unfold byteArrayReadU32
          rw [wDb3_esc_byte (by decide) (Or.inr (by decide)),
            wDb3_esc_byte (by decide) (Or.inr (by decide)),
            wDb3_esc_byte (by decide) (Or.inr (by decide)),
            wDb3_esc_byte (by decide) (Or.inr (by decide)), hEscD2]
        rw [hEq]
        unfold wSplAcctData
        rw [baOfFn_readU32 165 _ 109 (by decide)]
        decide
      escDelegate := by
        rw [hVe]
        exact txSlot_u32 (L := wLayout3) wSettle_bounds (j := 3) (by decide) (wSettle_nd (by decide))
          72 (hFit (by decide) wSettle_S3)
      supplyGe := by
        rw [wSettleView_ep,
          txSlot_u64 (L := wLayout3) wSettle_bounds (j := 1) (by decide) (wSettle_nd (by decide))
            EpochOff.totalBids (hFit (by decide) wSettle_S1),
          txSlot_u64 (L := wLayout3) wSettle_bounds (j := 4) (by decide) (wSettle_nd (by decide))
            36 (hFit (by decide) wSettle_S4)]
        change dbWord wDb3 wEpKey EpochOff.totalBids ≤ dbWord wDb4 wTargetMint 36
        rw [wDb3_ep_totalBids, wDb_word_eq hTmD4 36 (by decide) 1000 (by decide)]
        decide
      callerAccs := fun x hx => by
        rw [hVe] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact txSlot_callerAccount (L := wLayout3) wSettle_bounds (fun _ hk => wSettle_nd hk) (j := 3) (by decide)
        · exact txSlot_callerAccount (L := wLayout3) wSettle_bounds (fun _ hk => wSettle_nd hk) (j := 4) (by decide)
        · exact txSlot_callerAccount (L := wLayout3) wSettle_bounds (fun _ hk => wSettle_nd hk) (j := 2) (by decide)
      keysNodup := by
        rw [hVe, hI3.2.2.2.1, hI4.2.2.2.1]
        decide
      auSizeLe := by
        rw [hI2.2.2.2.2.2.2.1, wSettle_S2]
        decide
      privs := fun x hx => by
        rw [hVe] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact wSettle_priv (j := 3) (by decide) (by decide)
        · exact wSettle_priv (j := 4) (by decide) (by decide) }

end Percolator.Verify.TypedRewardOpenWitnessSettlePre

#print axioms Percolator.Verify.TypedRewardOpenWitnessSettlePre.wSettle_reads
#print axioms Percolator.Verify.TypedRewardOpenWitnessSettlePre.wSettle_burnPre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessSettlePre."

import Percolator.Verify.TypedRewardOpenWitnessTrade

/-!
Account lookup lemmas on `wDb0` and `CompleteRewardDbInv wRewAuth wLayout0 wDb0` for the
Core+Reward-consistent Percolator Issue `#151` witness.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessTrade

theorem wDb0_acct_cfg : wDb0.acctOrEmpty wCfgKey = mkAcct wCfgKey wProgId wCfgData := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_left rfl]

theorem wDb0_acct_ep : wDb0.acctOrEmpty wEpKey = mkAcct wEpKey wProgId wEpData := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_bidRec :
    wDb0.acctOrEmpty wBidRec = mkAcctLam wBidRec wProgId 100 wBidRecData := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_qMint :
    wDb0.acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wQuoteMintData := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_tMint :
    wDb0.acctOrEmpty wTargetMint = mkAcct wTargetMint splTokenProgId wTargetMintData := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_dv :
    wDb0.acctOrEmpty wDexVault =
      mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000) := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_qv :
    wDb0.acctOrEmpty wQuoteVault =
      mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10) := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_te :
    wDb0.acctOrEmpty wTargetEscrow =
      mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0) := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_bidder :
    wDb0.acctOrEmpty wBidder = mkAcctLam wBidder Pubkey.zero 1000 ByteArray.empty := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_bTT :
    wDb0.acctOrEmpty wBidderTargetTok =
      mkAcct wBidderTargetTok splTokenProgId (wSplAcctData wTargetMint wBidder 510) := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb0_acct_bQT :
    wDb0.acctOrEmpty wBidderQuoteTok =
      mkAcct wBidderQuoteTok splTokenProgId (wSplAcctData wQuoteMint wBidder 0) := by
  unfold Chain.acctOrEmpty wDb0
  dsimp only
  unfold wAccts0
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem wDb_word_eq {c : AccountDb} {k : Pubkey} {n : Nat} {f : Nat → UInt8}
    (hD : dbData c k = baOfFn n f) (off : UInt64) (h : off.toNat + 7 < n) (v : UInt64)
    (hv : fnU64 f off.toNat = v) : dbWord c k off = v := by
  unfold dbWord
  rw [hD, baOfFn_readU64 n f off.toNat h]
  exact hv

theorem wDb_pk_eq {c : AccountDb} {k : Pubkey} {n : Nat} {f : Nat → UInt8}
    (hD : dbData c k = baOfFn n f) (off : UInt64) (h : off.toNat + 31 < n) (hN : n < 2 ^ 64)
    (pk : Pubkey)
    (hv : (⟨fnU64 f off.toNat, fnU64 f (off + 8).toNat, fnU64 f (off + 16).toNat,
      fnU64 f (off + 24).toNat⟩ : Pubkey) = pk) : dbPubkey c k off = pk := by
  unfold dbPubkey dbWord
  rw [hD, baOfFn_readU64 n f off.toNat (by omega),
    baOfFn_readU64 n f (off + 8).toNat (by
      have : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega),
    baOfFn_readU64 n f (off + 16).toNat (by
      have : (16 : UInt64).toNat = 16 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega),
    baOfFn_readU64 n f (off + 24).toNat (by
      have : (24 : UInt64).toNat = 24 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega)]
  exact hv

theorem wDb_byte_eq {c : AccountDb} {k : Pubkey} {n : Nat} {f : Nat → UInt8}
    (hD : dbData c k = baOfFn n f) (off : UInt64) (h : off.toNat < n) (v : UInt8)
    (hv : f off.toNat = v) : dbByte c k off = v := by
  unfold dbByte
  rw [hD, baOfFn_read n f off.toNat h]
  exact hv

theorem wDb_u32_eq {c : AccountDb} {k : Pubkey} {n : Nat} {f : Nat → UInt8}
    (hD : dbData c k = baOfFn n f) (off : Nat) (h : off + 3 < n) (v : UInt32)
    (hv : fnU32 f off = v) : byteArrayReadU32 (dbData c k) off = v := by
  rw [hD, baOfFn_readU32 n f off h]
  exact hv

theorem wDb0_cfg_d : dbData wDb0 wCfgKey = wCfgData := by
  unfold dbData
  rw [wDb0_acct_cfg]
  rfl
theorem wDb0_ep_d : dbData wDb0 wEpKey = wEpData := by
  unfold dbData
  rw [wDb0_acct_ep]
  rfl
theorem wDb0_br_d : dbData wDb0 wBidRec = wBidRecData := by
  unfold dbData
  rw [wDb0_acct_bidRec]
  rfl
theorem wDb0_qv_d : dbData wDb0 wQuoteVault = wSplAcctData wQuoteMint wRewAuth 10 := by
  unfold dbData
  rw [wDb0_acct_qv]
  rfl
theorem wDb0_te_d : dbData wDb0 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
  unfold dbData
  rw [wDb0_acct_te]
  rfl

theorem wInitialInv : CompleteRewardDbInv wRewAuth wLayout0 wDb0 := by
  have hAct0 := wDb_word_eq wDb0_cfg_d RewOff.activeQuote (by decide) 0 (by decide)
  have hRoll := wDb_word_eq wDb0_cfg_d RewOff.rolloverQuote (by decide) 10 (by decide)
  have hPend := wDb_word_eq wDb0_cfg_d RewOff.pendingClaims (by decide) 0 (by decide)
  have hQvBal := wDb_word_eq wDb0_qv_d SPL_TOKEN_AMOUNT_OFF (by decide) 10 (by decide)
  have hCfgW0 := wDb_word_eq wDb0_cfg_d RewOff.magic (by decide) (fnU64 wCfgFn 0) rfl
  have hCfgMag : (dbWord wDb0 wCfgKey RewOff.magic).toUInt32 = MAGIC_REWARD := by
    rw [hCfgW0]
    decide
  have hBind : RewardDbBinding wLayout0 wDb0 :=
    { notToken := by decide
      notToken2022 := by decide
      cfgOwner := by
        dsimp only [wLayout0]
        unfold dbOwner
        rw [wDb0_acct_cfg]
        rfl
      quoteOwner := by
        dsimp only [wLayout0]
        unfold dbOwner
        rw [wDb0_acct_qv]
        rfl
      targetOwner := Or.inl (by
        dsimp only [wLayout0]
        unfold dbOwner
        rw [wDb0_acct_te]
        rfl)
      activeOwner := fun _ h => by cases h
      settledOwner := fun _ h => by cases h
      receiptOwner := fun _ h => by cases h
      quoteKey := wDb_pk_eq wDb0_cfg_d RewOff.quoteVault (by decide) (by decide) wQuoteVault (by decide)
      targetKey := wDb_pk_eq wDb0_cfg_d RewOff.targetEscrow (by decide) (by decide) wTargetEscrow (by decide) }
  have hAcc : RewardDbInv wLayout0 wDb0 :=
    { quoteBacking := by
        dsimp only [wLayout0]
        rw [hAct0, hRoll, hPend, hQvBal]
        decide
      targetBacking := fun _ h => by cases h
      activeOpen := fun _ h => by cases h
      activeAccounting := fun _ h => by cases h
      inactive := fun _ => hAct0
      epochs := fun _ h => by cases h
      pendingBacking := by simp [RewardDbLayout.liability, RewardDbLayout.epochs, wLayout0]
      epochDistinct := by decide
      receiptDistinct := by decide
      inactiveReceipts := fun _ => rfl
      binding := hBind }
  have hEpW0 := wDb_word_eq wDb0_ep_d BidOff.magic (by decide) 0 (by decide)
  have hBrW0 := wDb_word_eq wDb0_br_d BidOff.magic (by decide) 0 (by decide)
  have hRec : RewardReceiptExact wLayout0 wDb0 :=
    { active := fun _ h => by cases h
      activeComplete := fun _ h => by cases h
      inactive := fun _ => rfl
      settled := fun _ h => by cases h
      settledComplete := fun _ h => by cases h
      untracked := fun _ _ _ rc _ hB => by
        rcases wDb0_owner_cases rc hB.1 with rfl | rfl | rfl
        · have hM := hB.2.1
          change (dbWord wDb0 wCfgKey RewOff.magic).toUInt32 = MAGIC_BID at hM
          rw [hCfgMag] at hM
          exact absurd hM (by decide)
        · have hM := hB.2.1
          rw [hEpW0] at hM
          exact absurd hM (by decide)
        · have hM := hB.2.1
          rw [hBrW0] at hM
          exact absurd hM (by decide) }
  have hEp : RewardEpochBinding wLayout0 wDb0 :=
    { cfgMagic := hCfgMag
      active := fun _ h => by cases h
      settled := fun _ h => by cases h
      settledDistinct := by decide }
  have hBump := wDb_byte_eq wDb0_cfg_d RewOff.pdaBump (by decide) 0 (by decide)
  have hCust : RewardDbCustody wRewAuth wLayout0 wDb0 :=
    { derived := hBump.symm ▸ wRewAuthPda
      offCurve := wRewAuthOffCurve
      quoteAuthority := wDb_pk_eq wDb0_qv_d 32 (by decide) (by decide) wRewAuth (by decide)
      targetAuthority := wDb_pk_eq wDb0_te_d 32 (by decide) (by decide) wRewAuth (by decide)
      quoteDelegate := wDb_u32_eq wDb0_qv_d 72 (by decide) 0 (by decide)
      targetDelegate := wDb_u32_eq wDb0_te_d 72 (by decide) 0 (by decide)
      quoteCloseAuthority := wDb_u32_eq wDb0_qv_d 129 (by decide) 0 (by decide)
      targetCloseAuthority := wDb_u32_eq wDb0_te_d 129 (by decide) 0 (by decide)
      quoteInitialized := wDb_byte_eq wDb0_qv_d 108 (by decide) 1 (by decide)
      targetInitialized := wDb_byte_eq wDb0_te_d 108 (by decide) 1 (by decide)
      distinct := by decide
      quoteMint := (wDb_pk_eq wDb0_qv_d 0 (by decide) (by decide) wQuoteMint (by decide)).trans
        (wDb_pk_eq wDb0_cfg_d RewOff.quoteMint (by decide) (by decide) wQuoteMint (by decide)).symm
      targetMint := (wDb_pk_eq wDb0_te_d 0 (by decide) (by decide) wTargetMint (by decide)).trans
        (wDb_pk_eq wDb0_cfg_d RewOff.targetMint (by decide) (by decide) wTargetMint (by decide)).symm
      targetProgram := (show dbOwner wDb0 wTargetEscrow = splTokenProgId by
        unfold dbOwner
        rw [wDb0_acct_te]
        rfl).trans
        (wDb_pk_eq wDb0_cfg_d RewOff.targetTokProg (by decide) (by decide) splTokenProgId (by decide)).symm }
  exact ⟨hAcc, hRec, hEp, hCust⟩

end Percolator.Verify.TypedRewardOpenWitnessFixture

#print axioms Percolator.Verify.TypedRewardOpenWitnessFixture.wInitialInv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessFixture."

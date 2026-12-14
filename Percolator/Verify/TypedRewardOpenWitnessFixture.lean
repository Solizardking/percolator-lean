import Percolator.Verify.TypedRewardOpenWitnessData

/-!
Concrete witness invariant, foreign step, and Agave transaction-bound proofs for Percolator
Issue `#151`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessData

theorem wDb_acct_cfg (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wCfgKey = mkAcct wCfgKey wProgId wCfgData := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp

theorem wDb_acct_ep (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wEpKey = mkAcct wEpKey wProgId wEpData := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wEpKey == wCfgKey) = false by decide]

theorem wDb_acct_dex (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wDexKey = mkAcct wDexKey wCoreProg (wDexData v t) := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wDexKey == wCfgKey) = false by decide, show (wDexKey == wEpKey) = false by decide]

theorem wDb_acct_mkt (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wMktKey = mkAcct wMktKey wCoreProg (wMktData r) := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wMktKey == wCfgKey) = false by decide, show (wMktKey == wEpKey) = false by decide,
    show (wMktKey == wDexKey) = false by decide]

theorem wDb_acct_mint (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wMintData := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wQuoteMint == wCfgKey) = false by decide, show (wQuoteMint == wEpKey) = false by decide,
    show (wQuoteMint == wDexKey) = false by decide, show (wQuoteMint == wMktKey) = false by decide]

theorem wDb_acct_dv (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wDexVault =
      mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault v) := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wDexVault == wCfgKey) = false by decide, show (wDexVault == wEpKey) = false by decide,
    show (wDexVault == wDexKey) = false by decide, show (wDexVault == wMktKey) = false by decide,
    show (wDexVault == wQuoteMint) = false by decide]

theorem wDb_acct_qv (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wQuoteVault =
      mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10) := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wQuoteVault == wCfgKey) = false by decide, show (wQuoteVault == wEpKey) = false by decide,
    show (wQuoteVault == wDexKey) = false by decide, show (wQuoteVault == wMktKey) = false by decide,
    show (wQuoteVault == wQuoteMint) = false by decide, show (wQuoteVault == wDexVault) = false by decide]

theorem wDb_acct_te (v t r : UInt64) (fd : ByteArray) :
    (mkWDb v t r fd).acctOrEmpty wTargetEscrow =
      mkAcct wTargetEscrow splTokenProgId (wSplAcctData wTargetMint wRewAuth 0) := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [show (wTargetEscrow == wCfgKey) = false by decide, show (wTargetEscrow == wEpKey) = false by decide,
    show (wTargetEscrow == wDexKey) = false by decide, show (wTargetEscrow == wMktKey) = false by decide,
    show (wTargetEscrow == wQuoteMint) = false by decide, show (wTargetEscrow == wDexVault) = false by decide,
    show (wTargetEscrow == wQuoteVault) = false by decide]

theorem wDb_acct_empty (v t r : UInt64) (fd : ByteArray) (k : Pubkey)
    (h1 : (k == wCfgKey) = false) (h2 : (k == wEpKey) = false) (h3 : (k == wDexKey) = false)
    (h4 : (k == wMktKey) = false) (h5 : (k == wQuoteMint) = false) (h6 : (k == wDexVault) = false)
    (h7 : (k == wQuoteVault) = false) (h8 : (k == wTargetEscrow) = false)
    (h9 : (k == wForeignKey) = false) :
    (mkWDb v t r fd).acctOrEmpty k =
      { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false } := by
  unfold Chain.acctOrEmpty mkWDb wAccts
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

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
  unfold dbData wDb0
  rw [wDb_acct_cfg]
  rfl
theorem wDb0_ep_d : dbData wDb0 wEpKey = wEpData := by
  unfold dbData wDb0
  rw [wDb_acct_ep]
  rfl
theorem wDb0_qv_d : dbData wDb0 wQuoteVault = wSplAcctData wQuoteMint wRewAuth 10 := by
  unfold dbData wDb0
  rw [wDb_acct_qv]
  rfl
theorem wDb0_te_d : dbData wDb0 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
  unfold dbData wDb0
  rw [wDb_acct_te]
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
        unfold dbOwner wDb0
        rw [wDb_acct_cfg]
        rfl
      quoteOwner := by
        dsimp only [wLayout0]
        unfold dbOwner wDb0
        rw [wDb_acct_qv]
        rfl
      targetOwner := Or.inl (by
        dsimp only [wLayout0]
        unfold dbOwner wDb0
        rw [wDb_acct_te]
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
  have hRec : RewardReceiptExact wLayout0 wDb0 :=
    { active := fun _ h => by cases h
      activeComplete := fun _ h => by cases h
      inactive := fun _ => rfl
      settled := fun _ h => by cases h
      settledComplete := fun _ h => by cases h
      untracked := fun _ _ _ rc _ hB => by
        rcases wDb_owner_cases 500 0 0 (ByteArray.mk #[1]) rc hB.1 with rfl | rfl
        · have hM := hB.2.1
          change (dbWord wDb0 wCfgKey RewOff.magic).toUInt32 = MAGIC_BID at hM
          rw [hCfgMag] at hM
          exact absurd hM (by decide)
        · have hM := hB.2.1
          rw [hEpW0] at hM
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
        unfold dbOwner wDb0
        rw [wDb_acct_te]
        rfl).trans
        (wDb_pk_eq wDb0_cfg_d RewOff.targetTokProg (by decide) (by decide) splTokenProgId (by decide)).symm }
  exact ⟨hAcc, hRec, hEp, hCust⟩

theorem wForeignStep : RewardDbForeignStep wLayout0 wDb0 wDb1 := by
  have hQ0 : dbData wDb0 wQuoteVault = wSplAcctData wQuoteMint wRewAuth 10 := wDb0_qv_d
  have hQ1 : dbData wDb1 wQuoteVault = wSplAcctData wQuoteMint wRewAuth 10 := by
    unfold dbData wDb1
    rw [wDb_acct_qv]
    rfl
  have hT0 : dbData wDb0 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := wDb0_te_d
  have hT1 : dbData wDb1 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
    unfold dbData wDb1
    rw [wDb_acct_te]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, UInt64.le_refl _⟩
  · intro k hOwn
    rcases wDb_owner_cases 500 0 0 (ByteArray.mk #[1]) k hOwn with rfl | rfl
    · refine ⟨?_, ?_⟩
      · unfold dbOwner wDb1
        rw [wDb_acct_cfg]
        rfl
      · unfold dbData wDb1 wDb0
        rw [wDb_acct_cfg, wDb_acct_cfg]
    · refine ⟨?_, ?_⟩
      · unfold dbOwner wDb1
        rw [wDb_acct_ep]
        rfl
      · unfold dbData wDb1 wDb0
        rw [wDb_acct_ep, wDb_acct_ep]
  · intro k hNe hOwn
    rcases wDb_owner_cases 1000 500 500 (ByteArray.mk #[2, 3, 4]) k hOwn with rfl | rfl
    · exact absurd (by
        unfold dbOwner wDb0
        rw [wDb_acct_cfg]
        rfl) hNe
    · exact absurd (by
        unfold dbOwner wDb0
        rw [wDb_acct_ep]
        rfl) hNe
  · intro k hk
    rcases hk with rfl | rfl
    · dsimp only [wLayout0]
      unfold dbOwner wDb1 wDb0
      rw [wDb_acct_qv, wDb_acct_qv]
    · dsimp only [wLayout0]
      unfold dbOwner wDb1 wDb0
      rw [wDb_acct_te, wDb_acct_te]
  · intro k hk _ _
    rcases hk with rfl | rfl
    · dsimp only [wLayout0]
      rw [hQ1, hQ0]
    · dsimp only [wLayout0]
      rw [hT1, hT0]
  · change (byteArrayReadU64 (dbData wDb0 wQuoteVault) _).toNat ≤
      (byteArrayReadU64 (dbData wDb1 wQuoteVault) _).toNat
    rw [hQ0, hQ1]
    exact Nat.le_refl _
  · change (byteArrayReadU64 (dbData wDb0 wTargetEscrow) _).toNat ≤
      (byteArrayReadU64 (dbData wDb1 wTargetEscrow) _).toNat
    rw [hT0, hT1]
    exact Nat.le_refl _

end Percolator.Verify.TypedRewardOpenWitnessFixture

#print axioms Percolator.Verify.TypedRewardOpenWitnessFixture.wInitialInv
#print axioms Percolator.Verify.TypedRewardOpenWitnessFixture.wForeignStep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessFixture."

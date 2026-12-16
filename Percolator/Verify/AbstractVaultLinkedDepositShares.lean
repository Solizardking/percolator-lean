import Percolator.Verify.AbstractVaultLinkedDeposit
import Percolator.Verify.AbstractLinkedCpiTx
import LeanSVM.Verify.Hygiene

/-!
Share side of the compiled `PercolatorVault` Op 2 with its linked Core CPI (Issue #176).

`vault_deposit_linked_shares`: every successful compiled `handleDepositVault` on a linked Core transaction
acts on the companion share projection as a mint at named keys, `VaultMintAt`, which is the body of
`AbstractComp6VaultMint.VaultMintUpd` with its two keys fixed to accounts 0 and 1. Every record off the vault
(slot 0) and the
receipt (slot 1) is unchanged, because the pre-CPI writes stay in those two accounts and the Core CPI writes
only Core-owned and SPL-owned accounts. The committed vault account keeps its 304-byte size, so its record is
not a receipt. A receipt record at slot 1 has an empty queue when the receipt was fresh, and otherwise keeps
the queue of the entry receipt record while its shares do not shrink. The premises are those of
`vault_deposit_linked_core_refines` plus `CoreSep` (Core and the token programs are untracked).
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositShares

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractAuthenticLinkedMarshal Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractLinkedCpiTx Percolator.Verify.AbstractVaultLinkedDeposit

/-- An account of vault size never projects to a receipt record. -/
theorem notReceipt_of_vaultSize {track : List Pubkey} {a : ChainAcct} {r : ShareRec}
    (hS : a.data.size = PvOff.size.toNat) (h : shareRecOf track a = some r) : ¬ r.isReceipt := by
  have h1 : PvOff.size.toNat ≠ InsuranceModule.InsPoolOff.size.toNat := by decide
  have h2 : PvOff.size.toNat ≠ InsuranceModule.InsRecOff.size.toNat := by decide
  have h3 : PvOff.size.toNat ≠ PvRecOff.size.toNat := by decide
  unfold shareRecOf at h
  simp only [hS, h1, h2, h3, false_and, true_and, ite_false] at h
  split at h
  · split at h
    · cases h
      simp [ShareRec.isReceipt]
    · cases h
  · cases h

/-- A receipt record of an account of vault-receipt size is a vault receipt with its own words. -/
theorem receipt_words_of_size {track : List Pubkey} {a : ChainAcct} {r : ShareRec}
    (hS : a.data.size = PvRecOff.size.toNat) (h : shareRecOf track a = some r) :
    a.owner ∈ track ∧ r.pending = shareWord a PvRecOff.pendingWithdrawShares ∧
      r.shares = shareWord a PvRecOff.shares := by
  have h1 : PvRecOff.size.toNat ≠ InsuranceModule.InsPoolOff.size.toNat := by decide
  have h2 : PvRecOff.size.toNat ≠ InsuranceModule.InsRecOff.size.toNat := by decide
  have h3 : PvRecOff.size.toNat ≠ PvOff.size.toNat := by decide
  unfold shareRecOf at h
  simp only [hS, h1, h2, h3, false_and, true_and, ite_false] at h
  split at h
  · rename_i hT
    split at h
    · cases h
      exact ⟨hT, rfl, rfl⟩
    · cases h
  · cases h

/-- Share-side effect of a deposit into receipt `rec` of vault `v`. It is the body of
    `AbstractComp6VaultMint.VaultMintUpd` at named keys: `⟨v, rec, h⟩` proves `VaultMintUpd sh sh'`. -/
def VaultMintAt (v rec : Pubkey) (sh sh' : Shares) : Prop :=
  (∀ k, k ≠ v → k ≠ rec → sh' k = sh k) ∧
    (∀ rv', sh' v = some rv' → ¬ rv'.isReceipt) ∧
    (∀ r', sh' rec = some r' → r'.isReceipt →
      r'.pending = 0 ∨ ∃ r, sh rec = some r ∧ r.isReceipt ∧ r'.pending = r.pending ∧ r.shares ≤ r'.shares)

/-- **Share side of the linked vault deposit**: a mint into the receipt at account 1 of the vault at
    account 0. -/
theorem vault_deposit_linked_shares {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} {track : List Pubkey}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore9 : metaKeyOrZero metas 9 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hSep : CoreSep coreId track)
    (hRun : PercolatorVault.handleDepositVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)) = .ok () post) :
    VaultMintAt (metaKeyOrZero metas 0) (metaKeyOrZero metas 1) (sharesOf track c)
      (sharesOf track (commitTx c metas sg post)) := by
  obtain ⟨hLen, staged, hNd, hW0, hW1, -, hOwn1, hFr, hSz0, hSz1, ⟨hWp, hWs⟩, w', -, -, -, hShare⟩ :=
    vault_deposit_linked_full hR bounds hNeCore hNeSpl hNe22 hCore9 hV hRun
  have hSh := hShare track hSep
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCore coreId) bounds
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen
  have hAg (j : Fin 10) := cMid_slot_agree bounds hLen hNd hW0 hW1 hFr j
  have hDl (j : Nat) (hj : j < 10) : ((txAccSpecs c metas sg)[j]'(by omega)).dataLen =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'(by omega)).key).data.size := by
    have hbk := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hj hSL) (hNd ⟨j, hj⟩)
    dsimp only at hbk
    exact hbk.2.2.1.symm.trans (linked_slot_header (coreId := coreId) (modId := vaultId)
      (hCpi := linkedCore coreId) bounds (by omega) (hNd ⟨j, hj⟩)).2.2.1
  have hDl0 : ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat = PvOff.size.toNat := by
    rw [hDl 0 (by decide), hSz0]
    rfl
  have hDl1 : ((txAccSpecs c metas sg)[1]'(by omega)).dataLen = UInt64.ofNat 152 := by
    rw [hDl 1 (by decide), hSz1]
    rfl
  have hKey (j : Nat) (hj : j < 10) : metaKeyOrZero metas j = (metas[j]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hKey 0 (by decide), hKey 1 (by decide)]
  refine ⟨fun k hk0 hk1 => ?_, fun rv' hrv => ?_, fun r' hr' hIs => ?_⟩
  · rw [hSh]
    have hO := cMid_accts_other bounds hLen hNd hFr hk0 hk1
    refine sharesOf_untouched ⟨fun a ha => ?_, fun hN a' ha' => (hO.2 hN a' ha').2⟩
    obtain ⟨a', h1, h2, h3, -⟩ := hO.1 a ha
    exact ⟨a', h1, h2, h3⟩
  · rw [hSh] at hrv
    unfold sharesOf at hrv
    cases hA : (commitTx c metas sg staged).accts (metas[0]'(by omega)).key with
    | none =>
      rw [hA] at hrv
      cases hrv
    | some a0 =>
      rw [hA] at hrv
      have hSz : a0.data.size = PvOff.size.toNat :=
        (congrArg (fun a => a.data.size) (acctOrEmpty_eq_of_lookup hA)).symm.trans
          ((hAg 0).2.2.2.1.trans hDl0)
      exact notReceipt_of_vaultSize hSz hrv
  · rw [hSh] at hr'
    unfold sharesOf at hr'
    cases hA : (commitTx c metas sg staged).accts (metas[1]'(by omega)).key with
    | none =>
      rw [hA] at hr'
      cases hr'
    | some a1 =>
      rw [hA] at hr'
      have hSz : a1.data.size = PvRecOff.size.toNat :=
        (congrArg (fun a => a.data.size) (acctOrEmpty_eq_of_lookup hA)).symm.trans
          ((hAg 1).2.2.2.1.trans (congrArg UInt64.toNat hDl1))
      obtain ⟨hT1, hP, hS⟩ := receipt_words_of_size hSz hr'
      have hT : vaultId ∈ track :=
        ((cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 1 (Or.inr rfl) a1 hA).trans hOwn1) ▸ hT1
      have hSp := slot_subspan_valid (k := 1) bounds (by omega) (hNd 1) (off := ABI.accDataOffset)
        (w0 := PvRecOff.size) (by
          rw [hDl1]
          decide)
      have hRb (off : Nat) (hOff : off + 8 ≤ 152) : byteArrayReadU64 a1.data off =
          staged.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) +
            UInt64.ofNat off) := by
        obtain ⟨acct, hacct, hval⟩ := commit_readU64 (c := c) (metas := metas) (sg := sg) rfl staged 1
          (metas[1]'(by omega)).key 152 off _ ((hAg 1).2.2.2.2.1.trans hDl1) rfl (by omega) hW1 rfl
          (by decide) hOff (by
            have h2 := hSp.2
            change _ + 152 < 2 ^ 64 at h2
            change (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataOffset).toNat + off + 8 ≤ 2 ^ 64
            omega) (hNd 1)
        obtain rfl := Option.some.inj (hA.symm.trans hacct)
        exact hval
      have hPw : r'.pending = (staged.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
          + PvRecOff.pendingWithdrawShares)).toNat := hP.trans (congrArg UInt64.toNat (hRb 88 (by decide)))
      have hSw : r'.shares = (staged.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
          + PvRecOff.shares)).toNat := hS.trans (congrArg UInt64.toNat (hRb 72 (by decide)))
      by_cases hm : (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)).readU32
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) + PvRecOff.magic) = 0
      · left
        have hc := beq_iff_eq.mpr hm
        rw [hPw, hWp, hc]
        rfl
      · right
        obtain ⟨hMag, hLe⟩ := hWs hm
        have hPres : c.accts (metas[1]'(by omega)).key = some (c.acctOrEmpty (metas[1]'(by omega)).key) :=
          SlotFrameAuto.present_of_data_size_pos (by
            rw [hSz1]
            decide)
        have hM : byteArrayReadU32 (c.acctOrEmpty (metas[1]'(by omega)).key).data 0 = MAGIC_PVREC :=
          (ChainLiveness.serializeTx_slot_readU32_at c metas sg ix vaultId bounds (by omega) (hNd 1) hPres
            PvRecOff.magic (by
              rw [hSz1]
              decide)).symm.trans hMag
        have hW64 (off : UInt64) (hOff : off.toNat + 8 ≤ 152) :=
          linked_slot_readU64 (coreId := coreId) (modId := vaultId) (hCpi := linkedCore coreId) bounds
            (k := 1) (by omega) (hNd 1) hPres (off := off) (by
              rw [hSz1]
              exact hOff)
        refine ⟨_, by
          unfold sharesOf
          rw [hPres]
          exact shareRecOf_vaultReceipt (hOwn1.symm ▸ hT) hSz1 hM, Or.inr rfl, ?_, ?_⟩
        · have hc := beq_false_of_ne hm
          rw [hPw, hWp, hc]
          exact congrArg UInt64.toNat (hW64 PvRecOff.pendingWithdrawShares (by decide))
        · rw [hSw]
          exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (hW64 PvRecOff.shares (by decide))).symm) hLe

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositShares."
end Percolator.Verify.AbstractVaultLinkedDepositShares

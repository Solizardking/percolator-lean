import Percolator.Verify.AbstractVaultLinkedWithdrawFull
import Percolator.Verify.AbstractVaultLinkedDepositShares
import Percolator.Verify.AbstractComp6VaultMint
import LeanSVM.Verify.Hygiene

/-!
Share side of the compiled `PercolatorVault` Op 3 with its linked Core CPI (Issue #176, partial).

`VaultBurnUpd sh sh'` is what a withdrawal does to the share map: every record other than one vault `v` and
one receipt `rec` is unchanged, the record at `v` is not a receipt, and a receipt record at `rec` replaces a
receipt record whose shares and queue both drop by the same burned amount (the queue truncated at zero).
`shareSafe_vaultBurn`: that keeps `ShareSafe` (`pending ≤ shares` on every receipt).

`vault_withdraw_linked_shares`: every successful compiled `handleWithdrawVault` on a linked Core transaction
under the clock-carrying callee acts on the companion share projection as `VaultBurnAt` at accounts 0 and 1.
The burn facts are read from the handler run (`pvApplyWithdrawReceipt`), not assumed. The premises are those
of `vault_withdraw_linked_core_refines` (eleven accounts, partial burn) plus `CoreSep`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawShares

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractAuthenticLinkedMarshal Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractComp6Shares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractLinkedCpiTx Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedDepositShares Percolator.Verify.AbstractVaultLinkedWithdrawFull

/-- Share-side effect of a withdrawal from receipt `rec` of vault `v`, at named keys. -/
def VaultBurnAt (v rec : Pubkey) (sh sh' : Shares) : Prop :=
  (∀ k, k ≠ v → k ≠ rec → sh' k = sh k) ∧
    (∀ rv', sh' v = some rv' → ¬ rv'.isReceipt) ∧
    (∀ r', sh' rec = some r' → r'.isReceipt →
      ∃ r burn, sh rec = some r ∧ r.isReceipt ∧ burn ≤ r.shares ∧ r'.shares = r.shares - burn ∧
        r'.pending = r.pending - burn)

/-- Share-side effect of a vault withdrawal: a burn from one receipt of one vault. -/
def VaultBurnUpd (sh sh' : Shares) : Prop := ∃ v rec : Pubkey, VaultBurnAt v rec sh sh'

/-- A vault withdrawal preserves share safety: shares and queue of the receipt drop together. -/
theorem shareSafe_vaultBurn {sh sh' : Shares} (hS : ShareSafe sh) (h : VaultBurnUpd sh sh') : ShareSafe sh' := by
  obtain ⟨v, rec, hOth, hV, hRec⟩ := h
  intro k r' hk hIs
  by_cases hkv : k = v
  · exact absurd hIs (hV r' (hkv ▸ hk))
  · by_cases hkr : k = rec
    · obtain ⟨r, burn, hr, hrIs, -, hSh, hP⟩ := hRec r' (hkr ▸ hk) hIs
      rw [hP, hSh]
      exact Nat.sub_le_sub_right (hS rec r hr hrIs) burn
    · exact hS k r' ((hOth k hkv hkr).symm.trans hk) hIs

/-- **Share side of the linked vault withdrawal** (eleven accounts, partial burn): a burn from the receipt
    at account 1 of the vault at account 0. -/
theorem vault_withdraw_linked_shares {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} {track : List Pubkey}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11)
    (hPart : byteArrayReadU64 ix 1 ≠
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hSep : CoreSep coreId track)
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    VaultBurnAt (metaKeyOrZero metas 0) (metaKeyOrZero metas 1) (sharesOf track c)
      (sharesOf track (commitTx c metas sg post)) := by
  have hFull := vault_withdraw_linked_full hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hRun
  unfold WithdrawFull at hFull
  obtain ⟨hLen, staged, burn, hNd, hW0, hW1, hOwn1, hFr, hSz0, hSz1, hMag, hBurnLe, hShW, hPdW, w', -, -, hShare⟩ :=
    hFull
  have hSh := hShare track hSep
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c) bounds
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
        linked_slot_readU64 (coreId := coreId) (modId := vaultId) (hCpi := linkedCoreClock coreId c) bounds
          (k := 1) (by omega) (hNd 1) hPres (off := off) (by
            rw [hSz1]
            exact hOff)
      have e72 := congrArg UInt64.toNat (hW64 PvRecOff.shares (by decide))
      have e88 := congrArg UInt64.toNat (hW64 PvRecOff.pendingWithdrawShares (by decide))
      have hLeN := UInt64.le_iff_toNat_le.mp hBurnLe
      refine ⟨_, burn.toNat, by
        unfold sharesOf
        rw [hPres]
        exact shareRecOf_vaultReceipt (hOwn1.symm ▸ hT) hSz1 hM, Or.inr rfl, ?_, ?_, ?_⟩
      · exact Nat.le_trans hLeN (Nat.le_of_eq e72)
      · rw [hSw, hShW, u64_sub_toNat_noWrap hLeN]
        exact congrArg (· - burn.toNat) e72
      · rw [hPw, hPdW]
        exact congrArg (· - burn.toNat) e88

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawShares."
end Percolator.Verify.AbstractVaultLinkedWithdrawShares

import Percolator.Verify.AbstractVaultLinkedWithdrawTrail
import Percolator.Verify.AbstractVaultLinkedWithdrawAny
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 with its linked Core CPI, any account count and any burn (Issue #176).

`vault_withdraw_linked_core_refines_trail` and `vault_withdraw_linked_shares_trail` are
`AbstractVaultLinkedWithdrawAny.vault_withdraw_linked_core_refines_full` and `vault_withdraw_linked_shares_full`
without the premise `hLen11`: the transaction may carry trailing market accounts after the eleven fixed ones,
which the payment CPI passes read-only to Core `WithdrawCollateral`. No premise bounds the account count, the
handler run itself gives `11 ≤ metas.length`. Both follow from
`AbstractVaultLinkedWithdrawTrail.vault_withdraw_linked_trail`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractInsLinkedDeposit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractVaultLinkedDepositShares Percolator.Verify.AbstractVaultLinkedWithdraw
open Percolator.Verify.AbstractVaultLinkedWithdrawShares Percolator.Verify.AbstractVaultLinkedWithdrawClose
open Percolator.Verify.AbstractVaultLinkedWithdrawMid Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
open Percolator.Verify.AbstractVaultLinkedWithdrawLens
open Percolator.Verify.AbstractVaultLinkedWithdrawTrail Percolator.Verify.AbstractAuthenticModuleSlotRead

/-- **Linked vault withdrawal as a top-level Core step, any account count and any burn.** -/
theorem vault_withdraw_linked_core_refines_trail {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) := by
  have hC := vault_withdraw_linked_trail hR bounds hNeCore hNeSpl hNe22 hCore10 hV hRun
  unfold WithdrawTrail at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, w', hR', hStep, -⟩ := hC
  exact ⟨w', hR', hStep⟩

/-- A record of an account of vault-receipt size comes from an account with the receipt magic. -/
private theorem receipt_magic_of_size {track : List Pubkey} {a : ChainAcct} {r : ShareRec}
    (hS : a.data.size = PvRecOff.size.toNat) (h : shareRecOf track a = some r) :
    byteArrayReadU32 a.data 0 = MAGIC_PVREC := by
  have h1 : PvRecOff.size.toNat ≠ InsuranceModule.InsPoolOff.size.toNat := by decide
  have h2 : PvRecOff.size.toNat ≠ InsuranceModule.InsRecOff.size.toNat := by decide
  have h3 : PvRecOff.size.toNat ≠ PvOff.size.toNat := by decide
  unfold shareRecOf at h
  simp only [hS, h1, h2, h3, false_and, true_and, ite_false] at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- **Share side of the linked vault withdrawal, any account count and any burn**: a burn from the receipt
    at account 1 of the vault at account 0. A closed receipt leaves no receipt record. -/
theorem vault_withdraw_linked_shares_trail {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} {track : List Pubkey}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hSep : CoreSep coreId track)
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    VaultBurnAt (metaKeyOrZero metas 0) (metaKeyOrZero metas 1) (sharesOf track c)
      (sharesOf track (commitTx c metas sg post)) := by
  have hC := vault_withdraw_linked_trail hR bounds hNeCore hNeSpl hNe22 hCore10 hV hRun
  unfold WithdrawTrail at hC
  obtain ⟨staged, hLen, hNd, hKeep, hW0, hW1, _, hOwn1, hSz0, hSz1, hMag, hBurnLe, hRec, w', -, -, hShare⟩ := hC
  have hSh := hShare track hSep
  have hLK := lensKept_of_mid bounds hLen hNd hKeep
  have hSzAt (j : Nat) (hj : j < 3) (hW : metaIsWritable metas (metas[j]'(by omega)).key = true) (a : ChainAcct)
      (ha : (commitTx c metas sg staged).accts (metas[j]'(by omega)).key = some a) :
      a = readChainAcctFromSlot staged (metas[j]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
          (c.acctOrEmpty (metas[j]'(by omega)).key).executable ∧
        (staged.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat =
          (c.acctOrEmpty (metas[j]'(by omega)).key).data.size := by
    rw [commitTx_writable_at_slot c metas sg staged hW (by omega) rfl (hNd j hj)] at ha
    exact ⟨(Option.some.inj ha).symm, by
      rw [hLK j (by omega) (hNd j hj)]
      exact (geo bounds (by omega) (hNd j hj)).2.2.2⟩
  rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
  refine ⟨fun k hk0 hk1 => ?_, fun rv' hrv => ?_, fun r' hr' hIs => ?_⟩
  · rw [hSh]
    exact sharesOf_untouched (mid_keep_acct bounds hLen hNd hKeep
      ((keyOr (by omega : 0 < metas.length)).symm ▸ hk0) ((keyOr (by omega : 1 < metas.length)).symm ▸ hk1))
  · rw [hSh] at hrv
    unfold sharesOf at hrv
    cases hA : (commitTx c metas sg staged).accts (metas[0]'(by omega)).key with
    | none =>
      rw [hA] at hrv
      cases hrv
    | some a0 =>
      rw [hA] at hrv
      obtain ⟨rfl, hDl⟩ := hSzAt 0 (by decide) hW0 a0 hA
      exact notReceipt_of_vaultSize ((readChainAcctFromSlot_size ..).trans (hDl.trans hSz0)) hrv
  · rw [hSh] at hr'
    unfold sharesOf at hr'
    cases hA : (commitTx c metas sg staged).accts (metas[1]'(by omega)).key with
    | none =>
      rw [hA] at hr'
      cases hr'
    | some a1 =>
      rw [hA] at hr'
      obtain ⟨rfl, hDl⟩ := hSzAt 1 (by decide) hW1 a1 hA
      have hSz : (readChainAcctFromSlot staged (metas[1]'(by omega)).key
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
          (c.acctOrEmpty (metas[1]'(by omega)).key).executable).data.size = PvRecOff.size.toNat :=
        (readChainAcctFromSlot_size ..).trans (hDl.trans hSz1)
      have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
      have hNW (off : Nat) (hOff : off ≤ 152) :
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)).toNat + off ≤ 2 ^ 64 := by
        rw [AccountView.dataPtr, u64_add_toNat_noWrap (by
          change _ + 88 < 2 ^ 64
          omega)]
        change _ + 88 + _ ≤ 2 ^ 64
        omega
      rcases hRec with hClosed | ⟨hShW, hPdW⟩
      · have hM := receipt_magic_of_size hSz hr'
        rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by
          rw [hDl, hSz1]
          decide) (by
          rw [hDl, AccountView.dataPtr, u64_add_toNat_noWrap (by
            change _ + 88 < 2 ^ 64
            omega)]
          change _ + 88 + _ < 2 ^ 64
          omega)] at hM
        have hC2 : staged.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) +
            UInt64.ofNat 0) = MAGIC_CLOSED := hClosed
        rw [hC2] at hM
        exact absurd hM (by decide)
      · obtain ⟨hT1, hP, hS⟩ := receipt_words_of_size hSz hr'
        have hT : vaultId ∈ track := ((mid_owner bounds hLen hNd hKeep (j := 1) (by decide) hW1 _ hA).trans hOwn1) ▸ hT1
        have hRb (off : Nat) (hOff : off + 8 ≤ 152) := readChainAcctFromSlot_readU64 staged
          (metas[1]'(by omega)).key (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
          (c.acctOrEmpty (metas[1]'(by omega)).key).executable off (by
            rw [hDl, hSz1]
            exact hOff) (hNW (off + 8) hOff)
        have hPw : r'.pending = (staged.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
            + PvRecOff.pendingWithdrawShares)).toNat := hP.trans (congrArg UInt64.toNat (hRb 88 (by decide)))
        have hSw : r'.shares = (staged.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
            + PvRecOff.shares)).toNat := hS.trans (congrArg UInt64.toNat (hRb 72 (by decide)))
        have hPres : c.accts (metas[1]'(by omega)).key = some (c.acctOrEmpty (metas[1]'(by omega)).key) :=
          SlotFrameAuto.present_of_data_size_pos (by
            rw [hSz1]
            decide)
        have hM : byteArrayReadU32 (c.acctOrEmpty (metas[1]'(by omega)).key).data 0 = MAGIC_PVREC :=
          (ChainLiveness.serializeTx_slot_readU32_at c metas sg ix vaultId bounds (by omega) (hNd 1 (by decide)) hPres
            PvRecOff.magic (by
              rw [hSz1]
              decide)).symm.trans hMag
        have hW64 (off : UInt64) (hOff : off.toNat + 8 ≤ 152) :=
          linked_slot_readU64 (coreId := coreId) (modId := vaultId) (hCpi := linkedCoreClock coreId c) bounds
            (k := 1) (by omega) (hNd 1 (by decide)) hPres (off := off) (by
              rw [hSz1]
              exact hOff)
        have e72 := congrArg UInt64.toNat (hW64 PvRecOff.shares (by decide))
        have e88 := congrArg UInt64.toNat (hW64 PvRecOff.pendingWithdrawShares (by decide))
        have hLeN := UInt64.le_iff_toNat_le.mp hBurnLe
        refine ⟨_, (byteArrayReadU64 ix 1).toNat, by
          unfold sharesOf
          rw [hPres]
          exact shareRecOf_vaultReceipt (hOwn1.symm ▸ hT) hSz1 hM, Or.inr rfl, ?_, ?_, ?_⟩
        · exact Nat.le_trans hLeN (Nat.le_of_eq e72)
        · rw [hSw, hShW, u64_sub_toNat_noWrap hLeN]
          exact congrArg (· - (byteArrayReadU64 ix 1).toNat) e72
        · rw [hPw, hPdW]
          exact congrArg (· - (byteArrayReadU64 ix 1).toNat) e88

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny."
end Percolator.Verify.AbstractVaultLinkedWithdrawTrailAny

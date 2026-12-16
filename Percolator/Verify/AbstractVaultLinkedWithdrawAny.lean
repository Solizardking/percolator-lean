import Percolator.Verify.AbstractVaultLinkedWithdraw
import Percolator.Verify.AbstractVaultLinkedWithdrawShares
import Percolator.Verify.AbstractVaultLinkedWithdrawClose
import Percolator.Verify.AbstractVaultLinkedWithdrawLens
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 with its linked Core CPI, for any burn (Issue #176, partial).

`vault_withdraw_linked_core_refines_full` and `vault_withdraw_linked_shares_full` are
`AbstractVaultLinkedWithdraw.vault_withdraw_linked_core_refines` and
`AbstractVaultLinkedWithdrawShares.vault_withdraw_linked_shares` without the partial-burn premise `hPart`. A
burn of the whole receipt closes it before the CPI (closed magic, lamports to the owner): the Core side is
`AbstractVaultLinkedWithdrawClose.vault_withdraw_linked_close`, and on the share side the committed receipt no
longer projects to a receipt record, so the receipt clause of `VaultBurnAt` holds vacuously.

Scope, as a premise: `hLen11`, exactly the eleven fixed accounts, so the CPI has no trailing market accounts.
A withdrawal from a vault portfolio with open legs is NOT covered.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawAny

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

/-- **Linked vault withdrawal as a top-level Core step, any burn** (eleven accounts). -/
theorem vault_withdraw_linked_core_refines_full {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11) (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) := by
  by_cases hPart : byteArrayReadU64 ix 1 =
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat
  · have hC := vault_withdraw_linked_close hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hRun
    unfold WithdrawClose at hC
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w', hR', hStep, -⟩ := hC
    exact ⟨w', hR', hStep⟩
  · exact vault_withdraw_linked_core_refines hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hRun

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

/-- **Share side of the linked vault withdrawal, any burn** (eleven accounts): a burn from the receipt at
    account 1 of the vault at account 0. A closed receipt leaves no receipt record. -/
theorem vault_withdraw_linked_shares_full {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} {track : List Pubkey}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11) (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hSep : CoreSep coreId track)
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    VaultBurnAt (metaKeyOrZero metas 0) (metaKeyOrZero metas 1) (sharesOf track c)
      (sharesOf track (commitTx c metas sg post)) := by
  by_cases hPart : byteArrayReadU64 ix 1 =
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat
  · have hC := vault_withdraw_linked_close hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hRun
    unfold WithdrawClose at hC
    obtain ⟨staged, hLen, hNd, hKeep, hW0, hW1, -, -, hSz0, hSz1, hClosed, w', -, -, hShare⟩ := hC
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
        have hM := receipt_magic_of_size hSz hr'
        have g1 := geo bounds (by omega : 1 < metas.length) (hNd 1 (by decide))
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
  · rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
    have h := vault_withdraw_linked_shares hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hSep hRun
    rwa [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)] at h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawAny."
end Percolator.Verify.AbstractVaultLinkedWithdrawAny

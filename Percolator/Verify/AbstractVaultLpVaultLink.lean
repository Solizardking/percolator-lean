import Percolator.Verify.AbstractVaultLpVaultFrames
import Percolator.Verify.AbstractVaultLpWithdrawPreProof
import Percolator.Verify.AbstractVaultLpVaultGates
import Percolator.Verify.AbstractVaultLpReceiptNi

/-!
Core outer-Vault commit readbacks and general `MemStackOr` commit-preservation helper for
compiled `PercolatorVault` handlers under `deferredCoreCpiHandler` (Issue #131).

`commitTx_acct_unchanged_of_memStackOr` derives account preservation across `commitTx` directly
from handler memory frames EVEN WHEN the account is WRITABLE in `metas` (fixing Astra 6.3 #3).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpVaultLink

open LeanSVM LeanSVM.Verify Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractVaultLpReceiptNi
open Percolator.Verify.AbstractVaultLpDeferredCpi Percolator.Verify.AbstractVaultLpVaultFrames
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Any committed `VaultQueueEffect` preserves `VaultLiveAt` and exact `vaultTotalShares`. -/
theorem vaultLive_of_queueEffect {vaultProgId vaultKey : Pubkey} {c c' : Chain}
    (eff : VaultQueueEffect vaultProgId c c') (hLive : VaultLiveAt vaultProgId vaultKey c) :
    VaultLiveAt vaultProgId vaultKey c' ∧
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey := by
  obtain ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ := hLive
  by_cases hHit : vaultKey = eff.vault
  · subst hHit
    cases Option.some.inj (hva.symm.trans eff.oldVault)
    have hTot : vaultTotalShares c' eff.vault = vaultTotalShares c eff.vault := by
      unfold vaultTotalShares
      rw [acctOrEmpty_eq_of_lookup eff.oldVault, acctOrEmpty_eq_of_lookup eff.newVault, eff.totalEq]
    exact ⟨⟨⟨eff.afterVault, eff.newVault, eff.vaultOwnerEq.trans eff.vaultOwner,
      eff.vaultSizeEq.trans eff.vaultSize, eff.vaultMagicEq.trans eff.vaultMagic⟩,
      hTot.symm ▸ hPos⟩, hTot⟩
  · have hNeRec : vaultKey ≠ eff.receipt := by
      intro hEq
      subst hEq
      cases Option.some.inj (hva.symm.trans eff.oldRec)
      exact (by decide : MAGIC_PVAULT ≠ MAGIC_PVREC) (vMag.symm.trans eff.recMagic)
    obtain ⟨va', hva', hOwn', hData', _⟩ := eff.frame.present vaultKey va
      (fun h => h.elim hHit hNeRec) hva
    exact VaultLiveAt.of_owner_data_eq ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ hva hva' hOwn' hData'

/-- Committed `handleCancelWithdrawVault` preserves `VaultLiveAt` and exact `vaultTotalShares`. -/
theorem pv_cancel_preserves_vault_live {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTx c metas signers ix vaultProgId) = .ok () post) :
    VaultLiveAt vaultProgId vaultKey (commitTx c metas signers post) ∧
    vaultTotalShares (commitTx c metas signers post) vaultKey = vaultTotalShares c vaultKey := by
  obtain ⟨eff⟩ := vault_cancel_commit_effect (hCpi := defaultCpiHandler) bounds run
  exact vaultLive_of_queueEffect eff hLive

/-- General slot-0 commit readback for a live `PercolatorVault` account updating `totalShares`. -/
theorem vault_slot0_commit_readback {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix vaultProgId n) (h0 : 0 < n)
    (hKey : b.key ⟨0, h0⟩ = vaultKey) (hw : TxCommitFrame.WritableSlot b ⟨0, h0⟩)
    (hHdr : AccMemUnchanged b.sPre t (b.slotPtr 0) 88)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hMag : t.readU32 (b.dataPtr 0 + 0) = MAGIC_PVAULT)
    {newTot : UInt64} (hTot : t.readU64 (b.dataPtr 0 + PvOff.totalShares) = newTot)
    (hPos : 0 < newTot.toNat) :
    VaultLiveAt vaultProgId vaultKey (commitTx c metas signers t) ∧
    vaultTotalShares (commitTx c metas signers t) vaultKey = newTot.toNat := by
  obtain ⟨hV, hEq⟩ := AbstractVaultQueueNiReadback.slotReadback_isLiveVault
    (TxCommitFrame.readback_of_header hw hHdr).1 hKey hLive.1 ((congrArg t.readU32 (u64_add_0 _)).symm.trans hMag)
  have hTotEq : vaultTotalShares (commitTx c metas signers t) vaultKey = newTot.toNat :=
    hEq.trans (congrArg UInt64.toNat hTot)
  exact ⟨⟨hV, hTotEq.symm ▸ hPos⟩, hTotEq⟩

/-- Pre-state `totalShares` read at serialized slot 0 equals `vaultTotalShares c vaultKey`. -/
theorem vault_slot0_pre_totalShares {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix vaultProgId n) (h0 : 0 < n)
    (hKey : b.key ⟨0, h0⟩ = vaultKey) (nd0 : b.nonDup ⟨0, h0⟩ = true)
    (hLive : VaultLiveAt vaultProgId vaultKey c) :
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat = vaultTotalShares c vaultKey :=
  (congrArg UInt64.toNat (serializeTxWithCpi_readU64 ..)).symm.trans
    (AbstractVaultQueueNiReadback.bundle_pre_vaultTotalShares (hCpi := defaultCpiHandler) b ⟨0, h0⟩ nd0
      hKey hLive.1)

/-- Any account whose serialized non-dup bytes lie outside `P` is preserved across `commitTx`
even when marked WRITABLE in `metas`. -/
theorem commitTx_acct_unchanged_of_memStackOr {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    {P : Ptr → Prop} {k : Pubkey} {a : ChainAcct}
    (bounds : AgaveTxBounds c metas signers ix) (ha : c.accts k = some a)
    (hFr : MemStackOr (serializeTx c metas signers ix progId) t P)
    (hOut : ∀ j (hj : j < metas.length), metas[j].key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]
                                           exact hj)).isDup = false →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
        (48 + a.data.size) x → ¬ P x) :
    (commitTx c metas signers t).accts k = c.accts k := by
  rw [commitTx_acct_unchanged_of_mem_agree c metas signers ix progId t k a bounds ha]
  · exact ha.symm
  · intro j hj hKeyJ hNdJ p x hx
    have hI := serializeTx_slot_info c metas signers ix progId bounds hj hNdJ
    have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
    have hHi : p.toNat + 88 + _ + _ < 2 ^ 64 := hI.2.1
    have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine hFr x (fun h => h.elim (fun hS => ?_) (hOut j hj hKeyJ hNdJ x hx))
    change (p + 40).toNat ≤ x.toNat ∧ _ at hx
    rw [u64_add_toNat_noWrap (by change _ + 40 < 2 ^ 64
                                 omega)] at hx
    omega

/-- Compiled `handleSetVaultMatcher` under `deferredCoreCpiHandler` preserves EVERY account in `c`
(even when `vault` and `lpPflKey` are WRITABLE in `pvMetas`). -/
theorem pv_setMatcher_commit_frame {vaultProgId : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bounds : AgaveTxBounds c pvMetas pvSigners pvIx)
    (hRun : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv) :
    ∀ k a, c.accts k = some a → (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := by
  have hFr0 := setVaultMatcher_deferred_frame (by change 336 ≤ STACK_MEM_HI.toNat
                                                  decide) (Nat.le_refl _) rfl hRun
  have hFr : MemStackOr (serializeTx c pvMetas pvSigners pvIx vaultProgId) tPv (fun _ => False) :=
    hFr0
  intro k a ha
  exact commitTx_acct_unchanged_of_memStackOr bounds ha hFr (fun _ _ _ _ _ _ h => h)

#print axioms pv_cancel_preserves_vault_live
#print axioms vault_slot0_commit_readback
#print axioms vault_slot0_pre_totalShares
#print axioms commitTx_acct_unchanged_of_memStackOr
#print axioms pv_setMatcher_commit_frame

end Percolator.Verify.AbstractVaultLpVaultLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpVaultLink."

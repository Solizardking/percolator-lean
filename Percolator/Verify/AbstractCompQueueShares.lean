/-
  Percolator.Verify.AbstractCompQueueShares
  Share-side effect of the compiled companion queue handlers (Issue #176).

  `InsuranceModule` Ops 4/5 (`RequestWithdraw` / `CancelWithdraw`) and `PercolatorVault` Ops 5/6
  (`RequestWithdrawVault` / `CancelWithdrawVault`) change receipt `pending` / `exitCap` words and the vault
  `totalPendingShares` word. Over `sharesOf` these are exact `mapUpdate`s, so a queue step is not the identity
  on `CompWorld`.
-/
import Percolator.Verify.AbstractCompShares
import Percolator.Verify.AbstractShareLedgerVaultG
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompQueueShares

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractCompShares

/-- Insurance receipt queue update: one receipt gets a new `pending ≤ shares` and a new `exitCap`. -/
def InsQueueUpd (sh sh' : Shares) : Prop :=
  ∃ rec r pending' exitCap', sh rec = some r ∧ r.kind = .insReceipt ∧ pending' ≤ r.shares ∧
    sh' = mapUpdate sh rec { r with pending := pending', exitCap := exitCap' }

/-- Vault queue update: one receipt gets a new `pending ≤ shares` and `exitCap`, and its vault's
    `totalPendingShares` moves by exactly the receipt's pending delta. -/
def VaultQueueUpd (sh sh' : Shares) : Prop :=
  ∃ v rec rv r total' pending' exitCap', sh v = some rv ∧ rv.kind = .vault ∧ sh rec = some r ∧
    r.kind = .vaultReceipt ∧ r.bound = v ∧ pending' ≤ r.shares ∧
    total' + r.pending = rv.pending + pending' ∧
    sh' = mapUpdate (mapUpdate sh v { rv with pending := total' }) rec
      { r with pending := pending', exitCap := exitCap' }

private theorem ins_receipt_upd {track : List Pubkey} {progId rec : Pubkey} {c c' : AccountDb}
    {a a' : ChainAcct} (hT : progId ∈ track) (hOld : c.accts rec = some a) (hNew : c'.accts rec = some a')
    (hOwn : a.owner = progId) (hSz : a.data.size = InsRecOff.size.toNat)
    (hMag : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT) (hOwnEq : a'.owner = a.owner)
    (hSzEq : a'.data.size = a.data.size) (hMagEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (hPool : byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (hSh : byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (hLe : (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat)
    (hF : AgaveAuto.AccountFrame c c' (fun k => k = rec)) :
    InsQueueUpd (sharesOf track c) (sharesOf track c') := by
  have hT0 : a.owner ∈ track := hOwn.symm ▸ hT
  have hPre := shareRecOf_insReceipt hT0 hSz hMag
  have hPost := shareRecOf_insReceipt (a := a') (hOwnEq.symm ▸ hT0) (hSzEq.trans hSz) (hMagEq.trans hMag)
  refine ⟨rec, ⟨a.owner, .insReceipt, byteArrayReadPubkey a.data InsRecOff.pool.toNat,
      shareWord a InsRecOff.shares, shareWord a InsRecOff.pendingWithdrawShares,
      shareWord a InsRecOff.exitCapPayout⟩,
    shareWord a' InsRecOff.pendingWithdrawShares, shareWord a' InsRecOff.exitCapPayout,
    by simp only [sharesOf, hOld, Option.bind_some, hPre], rfl, hLe, ?_⟩
  funext k
  by_cases hk : k = rec
  · subst hk
    simp only [mapUpdate_self, sharesOf, hNew, Option.bind_some, hPost, shareWord, hOwnEq, hPool, hSh]
  · rw [mapUpdate_ne _ _ hk]
    exact sharesOf_frame_at hF hk

/-- Compiled `InsuranceModule` Op 4 (`RequestWithdraw`): exact insurance receipt queue update. -/
theorem ins_request_shares {track : List Pubkey} {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (hT : progId ∈ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    InsQueueUpd (sharesOf track c) (sharesOf track (commitTx c metas signers t)) := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, hSz, hMag, hOwnEq, hSzEq, hMagEq, hPool, hSh, hLe, _, hF, _, _⟩ :=
    ins_request_commit_effect hB hRun
  exact ins_receipt_upd hT hOld hNew hOwn hSz hMag hOwnEq hSzEq hMagEq hPool hSh hLe hF

/-- Compiled `InsuranceModule` Op 4 reads back the requested amount: the receipt's post-state `pending`
    is exactly the instruction's share word and its `shares` are unchanged. Whenever that word differs from
    the receipt's prior `pending`, the committed step is not the identity on the share projection. -/
theorem ins_request_pending_exact {track : List Pubkey} {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (hT : progId ∈ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ rec r r', sharesOf track c rec = some r ∧ sharesOf track (commitTx c metas signers t) rec = some r' ∧
      r'.pending = (byteArrayReadU64 ix 1).toNat ∧ r'.shares = r.shares ∧
      (r.pending ≠ (byteArrayReadU64 ix 1).toNat →
        sharesOf track (commitTx c metas signers t) ≠ sharesOf track c) := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, hSz, hMag, hOwnEq, hSzEq, hMagEq, _, hSh, _, _, _, _, hExact⟩ :=
    ins_request_commit_effect hB hRun
  have hT0 : a.owner ∈ track := hOwn.symm ▸ hT
  have hPre : sharesOf track c rec = shareRecOf track a := by
    simp only [sharesOf, hOld, Option.bind_some]
  have hPost : sharesOf track (commitTx c metas signers t) rec = shareRecOf track a' := by
    simp only [sharesOf, hNew, Option.bind_some]
  rw [shareRecOf_insReceipt hT0 hSz hMag] at hPre
  rw [shareRecOf_insReceipt (a := a') (hOwnEq.symm ▸ hT0) (hSzEq.trans hSz) (hMagEq.trans hMag)] at hPost
  refine ⟨rec, _, _, hPre, hPost, congrArg UInt64.toNat hExact, congrArg UInt64.toNat hSh, fun hNe hEq => ?_⟩
  have h := (congrFun hEq rec).symm.trans hPost
  rw [hPre] at h
  exact hNe ((congrArg ShareRec.pending (Option.some.inj h)).trans (congrArg UInt64.toNat hExact))

/-- Compiled `InsuranceModule` Op 5 (`CancelWithdraw`): exact insurance receipt queue update. -/
theorem ins_cancel_shares {track : List Pubkey} {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hT : progId ∈ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    InsQueueUpd (sharesOf track c) (sharesOf track (commitTx c metas signers t)) := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, hSz, hMag, hOwnEq, hSzEq, hMagEq, hPool, hSh, hZero, hF, _⟩ :=
    ins_cancel_commit_effect hB hRun
  exact ins_receipt_upd hT hOld hNew hOwn hSz hMag hOwnEq hSzEq hMagEq hPool hSh
    (hZero ▸ Nat.zero_le _) hF

/-- Any committed `VaultQueueEffect` is an exact vault queue update of the share projection. -/
theorem vault_queue_shares {track : List Pubkey} {progId : Pubkey} {c c' : AccountDb}
    (hT : progId ∈ track) (eff : VaultQueueEffect progId c c') :
    VaultQueueUpd (sharesOf track c) (sharesOf track c') := by
  have hTV : eff.beforeVault.owner ∈ track := eff.vaultOwner.symm ▸ hT
  have hTR : eff.beforeRec.owner ∈ track := eff.recOwner.symm ▸ hT
  have hVPre := shareRecOf_vault hTV eff.vaultSize eff.vaultMagic
  have hVPost := shareRecOf_vault (a := eff.afterVault) (eff.vaultOwnerEq.symm ▸ hTV)
    (eff.vaultSizeEq.trans eff.vaultSize) (eff.vaultMagicEq.trans eff.vaultMagic)
  have hRPre := shareRecOf_vaultReceipt hTR eff.recSize eff.recMagic
  have hRPost := shareRecOf_vaultReceipt (a := eff.afterRec) (eff.recOwnerEq.symm ▸ hTR)
    (eff.recSizeEq.trans eff.recSize) (eff.recMagicEq.trans eff.recMagic)
  have hNe : eff.vault ≠ eff.receipt := fun h => by
    have hA := Option.some.inj ((h ▸ eff.oldVault).symm.trans eff.oldRec)
    have hSz := (hA ▸ eff.vaultSize).symm.trans eff.recSize
    exact absurd hSz (by decide)
  refine ⟨eff.vault, eff.receipt,
    ⟨eff.beforeVault.owner, .vault, Pubkey.zero, shareWord eff.beforeVault PvOff.totalShares,
      shareWord eff.beforeVault PvOff.totalPendingShares, 0⟩,
    ⟨eff.beforeRec.owner, .vaultReceipt, byteArrayReadPubkey eff.beforeRec.data PvRecOff.vault.toNat,
      shareWord eff.beforeRec PvRecOff.shares, shareWord eff.beforeRec PvRecOff.pendingWithdrawShares,
      shareWord eff.beforeRec PvRecOff.exitCapPayout⟩,
    shareWord eff.afterVault PvOff.totalPendingShares,
    shareWord eff.afterRec PvRecOff.pendingWithdrawShares, shareWord eff.afterRec PvRecOff.exitCapPayout,
    by simp only [sharesOf, eff.oldVault, Option.bind_some, hVPre], rfl,
    by simp only [sharesOf, eff.oldRec, Option.bind_some, hRPre], rfl, eff.recBinding, eff.pendingBound,
    eff.aggregate, ?_⟩
  funext k
  by_cases hk : k = eff.receipt
  · subst hk
    simp only [mapUpdate_self, sharesOf, eff.newRec, Option.bind_some, hRPost, shareWord, eff.recOwnerEq,
      eff.recBindingEq, eff.sharesEq]
  · rw [mapUpdate_ne _ _ hk]
    by_cases hv : k = eff.vault
    · subst hv
      simp only [mapUpdate_self, sharesOf, eff.newVault, Option.bind_some, hVPost, shareWord, eff.vaultOwnerEq,
        eff.totalEq]
    · rw [mapUpdate_ne _ _ hv]
      exact sharesOf_frame_at eff.frame (fun h => h.elim hv hk)

/-- Compiled `PercolatorVault` Ops 5/6 (`RequestWithdrawVault` / `CancelWithdrawVault`). -/
theorem vault_queue_op_shares {track : List Pubkey} {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (isCancel : Bool) (hT : progId ∈ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : (if isCancel then PercolatorVault.handleCancelWithdrawVault ACC_MEM_LO
             else PercolatorVault.handleRequestWithdrawVault ACC_MEM_LO)
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    VaultQueueUpd (sharesOf track c) (sharesOf track (commitTx c metas signers t)) := by
  cases isCancel
  · obtain ⟨eff⟩ := vault_request_commit_effect hB hRun
    exact vault_queue_shares hT eff
  · obtain ⟨eff⟩ := vault_cancel_commit_effect hB hRun
    exact vault_queue_shares hT eff

/-- A queue update that changes the receipt's `pending` word is not the identity on the share map. -/
theorem insQueueUpd_ne {sh : Shares} {rec : Pubkey} {r : ShareRec} {pending' exitCap' : Nat}
    (hr : sh rec = some r) (hNe : pending' ≠ r.pending) :
    mapUpdate sh rec { r with pending := pending', exitCap := exitCap' } ≠ sh := fun h => by
  have h1 := congrFun h rec
  rw [mapUpdate_self, hr] at h1
  exact hNe (congrArg ShareRec.pending (Option.some.inj h1))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompQueueShares."
end Percolator.Verify.AbstractCompQueueShares

import Percolator.Verify.AbstractGovFreshLockCommit

/-!
# Constructive Fresh `LockVoteCoins` (`magic = 0 → GOV_ESCROW_MAGIC`) & `GovernanceModule.dispatch`

Composes the fresh prefix, the SPL `TransferInputs` and the commit readbacks with the authentic voter-signed
`TransferChecked` CPI into an existence theorem for compiled `handleLockVoteCoins` / `dispatch`.
-/

namespace Percolator.Verify.AbstractGovFreshLockExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.AbstractGovFreshLockPrefix Percolator.Verify.AbstractGovFreshLockRun
open Percolator.Verify.AbstractGovFreshLockInputs Percolator.Verify.AbstractGovFreshLockCommit

/-- All 7 accounts in `lockMetas` are pairwise distinct. -/
def LockKeysDistinct (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) : Prop :=
  ((lockMetas cfg escrowKey ownerKey ownerTokKey).map TxAccMeta.key).Nodup

private theorem lockIx_size (amount : UInt64) : (lockIx amount).size = 9 :=
  mkIxU8U64_size 1 amount

private def lockBundle {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} {amount : UInt64}
    (hDist : LockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hR : GovRealmLive cfg c) (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hOwnerSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hTokSz : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    TxSlotBundle c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] (lockIx amount) cfg.govProg 7 :=
  mkBundle hDist (by simp [lockMetas, mkMetas, MAX_TX_ACCOUNTS])
    (by
      rw [lockIx_size]
      decide) fun m hm => by
    simp only [lockMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hR.realmSize ▸ by decide
    · exact hESz ▸ by decide
    · exact hOwnerSz
    · exact hSrc.destLive.size ▸ by decide
    · exact hR.mintSize ▸ by decide
    · exact hR.vaultSize ▸ by decide
    · exact hTokSz

/-- Agave transaction bounds for `lockMetas` and `lockIx`. -/
theorem lockBounds {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain}
    (hDist : LockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hR : GovRealmLive cfg c) (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hOwnerSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hTokSz : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH) (amount : UInt64) :
    AgaveTxBounds c (lockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey, escrowKey]
      (lockIx amount) :=
  (lockBundle (amount := amount) hDist hR hESz hSrc hOwnerSz hTokSz).hB

/-- **Constructive Fresh `LockVoteCoins` and `GovernanceModule.dispatch`**: initializes a fresh escrow and
    moves `amount` from `ownerTokKey` to `cfg.vaultKey` under the authentic `defaultCpiHandler`. -/
theorem gov_dispatch_freshLock_exists {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c)
    (hEEx : (c.accts escrowKey).isSome = true)
    (hEOwn : (c.acctOrEmpty escrowKey).owner = cfg.govProg)
    (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hEFresh : (escrowRecord c escrowKey).magic = 0)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hDist : LockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hOwnerSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hTokSz : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hPos : 0 < amount.toNat)
    (hSrcBal : amount.toNat ≤ (splTokenAmount c ownerTokKey).toNat)
    (hVaultFit : (splTokenAmount c cfg.vaultKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := lockMetas cfg escrowKey ownerKey ownerTokKey
    let sg := [ownerKey, escrowKey]
    let ix := lockIx amount
    let s0 := serializeTx c metas sg ix cfg.govProg
    ∃ sPost,
      handleLockVoteCoins ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas sg sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas sg ix = c' ∧
      FreshLockPost cfg escrowKey ownerKey ownerTokKey amount c c' := by
  intro metas sg ix s0
  obtain ⟨b, nd⟩ : ∃ b : TxSlotBundle c (lockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey, escrowKey]
      (lockIx amount) cfg.govProg 7, ∀ i : Fin 7, b.nonDup i = true :=
    ⟨lockBundle hDist hR hESz hSrc hOwnerSz hTokSz, fun _ => rfl⟩
  have hKeyNe : ∀ i j : Fin 7, i ≠ j → b.key i ≠ b.key j := fun i j hne h =>
    hne (Fin.ext (List.Nodup.eq_of_getElem_eq hDist (by simp [lockMetas, mkMetas])
      (by simp [lockMetas, mkMetas]) (by simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using h)))
  have hWrt : ∀ k ∈ [escrowKey, ownerTokKey, cfg.vaultKey],
      metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) k = true := by
    simp [metaIsWritable, lockMetas, mkMetas]
  obtain ⟨mid, hPre, hMeta, hFrMid, hEscMid⟩ :=
    freshLockPrefix_of_bundle b nd (lockIx_size amount) (mkIxU8U64_arg 1 amount) rfl rfl rfl rfl rfl rfl rfl
      (.head _) (.tail _ (.head _)) (hWrt _ (.head _)) hWf hR hEOwn hESz hEFresh hPos
  have hInp := lockTransferInputs_of_bundle b nd rfl rfl rfl rfl rfl rfl (hWrt _ (.tail _ (.head _)))
    (hWrt _ (.tail _ (.tail _ (.head _)))) hKeyNe hR hESz hSrc hSrcBal hVaultFit hMeta hFrMid
  have hRoom : StackRoom mid 377 := by
    rw [StackRoom, hMeta.stackSp]
    exact ⟨by decide, by decide⟩
  have hSigner : accCallerSigner mid (b.slotPtr 2) = true := by
    unfold accCallerSigner
    rw [hMeta.callerSlotPrivileges, b.bundle_callerSlotPrivileges_at (nd ⟨2, by decide⟩)]
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, lockMetas, mkMetas]
  obtain ⟨sPost, hCpi, hPost⟩ := tokenTransferChecked_exec_ok hInp hRoom hSigner
  have hHandle : handleLockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost := bind_step hPre hCpi
  have hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 1 := by
      simpa [lockIx, u64_add_0] using readIxByte b (off := 0) (by
        rw [lockIx_size]
        decide)
    unfold GovernanceModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, lockIx_size])
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 1 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hHandle
  exact ⟨sPost, hHandle, hDisp, ChainLiveness.executeChainTxn_of_ok _ _ _ _ _ _ hDisp,
    freshLock_commit_post b nd hR hEEx hEOwn hESz hSrc hSrcBal hVaultFit hFrMid hEscMid hPost⟩

end Percolator.Verify.AbstractGovFreshLockExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovFreshLockExists."

import Percolator.Verify.TypedGovFreshLockCommit

/-!
# Constructive Fresh `LockVoteCoins` (`magic = 0 → GOV_ESCROW_MAGIC`) & `GovernanceModule.dispatch`

Composes `freshLockPrefix_of_bundle`, `lockTransferInputs_of_bundle`, and `freshLock_commit_post`
with authentic SPL Token v1 voter-signed `TransferChecked` (`ConstructiveAuto.tokenTransferChecked_exec_ok`
under `defaultCpiHandler`) to prove that compiled `handleLockVoteCoins` and `GovernanceModule.dispatch`
initialize a fresh escrow (`magic = 0 → GOV_ESCROW_MAGIC`, `amount = lockAmt`, `unlockSlot = 0`),
transfer `lockAmt` from `ownerTokKey` to `cfg.vaultKey`, and preserve all non-dirty accounts.
-/

namespace Percolator.Verify.TypedGovFreshLockExists

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovFreshLockPrefix Percolator.Verify.TypedGovFreshLockRun
open Percolator.Verify.TypedGovFreshLockInputs Percolator.Verify.TypedGovFreshLockCommit

private abbrev i2 : Fin 7 := ⟨2, by decide⟩
private abbrev i3 : Fin 7 := ⟨3, by decide⟩
private abbrev i5 : Fin 7 := ⟨5, by decide⟩

private theorem nodup_getElem_ne {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i]'hi ≠ l[j]'hj := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hp i j hi hj hlt
  · exact Ne.symm (hp j i hj hi hgt)

/-- All 7 accounts in `lockMetas` are pairwise distinct. -/
def LockKeysDistinct (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) : Prop :=
  ((lockMetas cfg escrowKey ownerKey ownerTokKey).map TxAccMeta.key).Nodup

private theorem lockMetas_length (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) :
    (lockMetas cfg escrowKey ownerKey ownerTokKey).length = 7 := rfl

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

private theorem freshLock_of_bundle {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (lockMetas cfg escrowKey ownerKey ownerTokKey)
      [ownerKey, escrowKey] (lockIx amount) cfg.govProg 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hKeyNe : ∀ i j : Fin 7, i ≠ j → b.key i ≠ b.key j)
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c)
    (hEEx : (c.accts escrowKey).isSome = true)
    (hEOwn : (c.acctOrEmpty escrowKey).owner = cfg.govProg)
    (hESz : (c.acctOrEmpty escrowKey).data.size = VoteEscrow.size.toNat)
    (hEFresh : (escrowRecord c escrowKey).magic = 0)
    (hSrc : GovLockSourceLive cfg ownerKey ownerTokKey c)
    (hPos : 0 < amount.toNat)
    (hSrcBal : amount.toNat ≤ (splTokenAmount c ownerTokKey).toNat)
    (hVaultFit : (splTokenAmount c cfg.vaultKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := lockMetas cfg escrowKey ownerKey ownerTokKey
    let sg := [ownerKey, escrowKey]
    let ix := lockIx amount
    ∃ sPost,
      handleLockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas sg sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas sg ix = c' ∧
      FreshLockPost cfg escrowKey ownerKey ownerTokKey amount c c' := by
  intro metas sg ix
  have hIxAmt : byteArrayReadU64 ix 1 = amount := mkIxU8U64_arg 1 amount
  have hWrt1 : metaIsWritable metas escrowKey = true := by
    unfold metas metaIsWritable lockMetas mkMetas
    simp
  have hWrt3 : metaIsWritable metas (b.key i3) = true := by
    change metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) ownerTokKey = true
    unfold metaIsWritable lockMetas mkMetas
    simp
  have hWrt5 : metaIsWritable metas (b.key i5) = true := by
    change metaIsWritable (lockMetas cfg escrowKey ownerKey ownerTokKey) cfg.vaultKey = true
    unfold metaIsWritable lockMetas mkMetas
    simp
  obtain ⟨mid, hPre, hMeta, hFrMid, hEscMid⟩ :=
    freshLockPrefix_of_bundle b nd (lockIx_size amount) hIxAmt rfl rfl rfl rfl rfl rfl rfl
      (by
        change ownerKey ∈ [ownerKey, escrowKey]
        simp)
      (by
        change escrowKey ∈ [ownerKey, escrowKey]
        simp)
      hWrt1 hWf hR hEOwn hESz hEFresh hPos
  have hInp := lockTransferInputs_of_bundle b nd rfl rfl rfl rfl rfl rfl hWrt3 hWrt5 hKeyNe
    hR hESz hSrc hSrcBal hVaultFit hMeta hFrMid
  have hRoom : StackRoom mid 377 := by
    rw [StackRoom, hMeta.stackSp]
    exact ⟨by decide, by decide⟩
  have hSigner : accCallerSigner mid (b.slotPtr 2) = true := by
    unfold accCallerSigner
    rw [hMeta.callerSlotPrivileges, b.bundle_callerSlotPrivileges_at (nd i2)]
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
  have hExec : executeChainTxn c cfg.govProg GovernanceModule.dispatch metas sg ix =
      commitTx c metas sg sPost := by
    unfold executeChainTxn
    change (match GovernanceModule.dispatch ACC_MEM_LO b.sPre with
      | .ok () sPost' => commitTx c metas sg sPost'
      | .err _ _ => c) = _
    rw [hDisp]
  exact ⟨sPost, hHandle, hDisp, hExec,
    freshLock_commit_post b nd hR hEEx hEOwn hESz hSrc hSrcBal hVaultFit hFrMid hEscMid hPost⟩

/-- **Constructive Fresh `LockVoteCoins` and `GovernanceModule.dispatch`**:
    Initializes a fresh escrow (`magic = 0 → GOV_ESCROW_MAGIC`, `amount = lockAmt`, `unlockSlot = 0`)
    via compiled `handleLockVoteCoins` / `GovernanceModule.dispatch` under authentic `defaultCpiHandler`
    voter-signed SPL `TransferChecked`, debiting `ownerTokKey` and crediting `cfg.vaultKey`. -/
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
  let b := lockBundle (amount := amount) hDist hR hESz hSrc hOwnerSz hTokSz
  have hnd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  have hKeyNe : ∀ i j : Fin 7, i ≠ j → b.key i ≠ b.key j := fun i j hne => by
    have h := nodup_getElem_ne hDist (i := i.val) (j := j.val)
      (by simp [lockMetas_length]) (by simp [lockMetas_length]) (Fin.val_ne_of_ne hne)
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using h
  exact freshLock_of_bundle b hnd hKeyNe hWf hR hEEx hEOwn hESz hEFresh hSrc hPos hSrcBal hVaultFit

end Percolator.Verify.TypedGovFreshLockExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFreshLockExists."

import Percolator.Verify.AbstractGovUnlockCpiInputs
import Percolator.Verify.AbstractGovUnlockCpiPost

/-!
# Constructive `UnlockVoteCoins` and `GovernanceModule.dispatch` Liveness

Composes `unlockPrefix_succeeds` with the authentic SPL Token v1 PDA-signed `TransferChecked`
execution (`ConstructiveAuto.tokenTransferCheckedSigned_exec_ok` under `defaultCpiHandler`) to
prove that compiled `handleUnlockVoteCoins` and `GovernanceModule.dispatch` succeed and commit
exact escrow debit `amount` and exact SPL token vault-to-owner transfer `amount`.

Only the run itself and the committed vault balance are derived forward. The committed escrow record
and destination balance come from the backward `AbstractGovUnlockCpiPost.unlock_cpi_bundle` applied
to that run, once its existential amount is pinned to `amount` by the vault balance.
-/

namespace Percolator.Verify.AbstractGovUnlockExists

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.AbstractGovUnlockPrefix Percolator.Verify.AbstractGovUnlockMidReads
open Percolator.Verify.AbstractGovUnlockCpiInputs

/-- **Constructive `UnlockVoteCoins` and `GovernanceModule.dispatch` Liveness**:
    For any live governance realm, live voter escrow, and distinct initialized destination SPL
    token account with `0 < amount ≤ escrow.amount`, `escrow.unlockSlot ≤ c.slot`, and SPL vault
    backing `amount ≤ splTokenAmount c cfg.vaultKey` (with non-overflowing destination balance),
    the canonical owner-signed 8-account transaction executes compiled `handleUnlockVoteCoins` AND
    compiled `GovernanceModule.dispatch` to `.ok () sPost` under authentic `defaultCpiHandler`
    SPL Token `TransferChecked`, debiting `escrow.amount` by exact `amount` and transferring
    exact `amount` tokens from `cfg.vaultKey` to `ownerTokKey` in the committed chain state. -/
theorem gov_dispatch_unlockVoteCoins_exists {cfg : GovRealmCfg}
    {escrowKey ownerKey ownerTokKey : Pubkey} {c : Chain} {amount : UInt64}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hSz : UnlockSizeBounds cfg ownerKey c)
    (hPos : 0 < amount.toNat) (hLe : amount.toNat ≤ (escrowAmount c escrowKey).toNat)
    (hSlot : (escrowUnlockSlot c escrowKey).toNat ≤ c.slot.toNat)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64) :
    let metas := unlockMetas cfg escrowKey ownerKey ownerTokKey
    let ix := unlockIx amount
    let s0 := serializeTx c metas [ownerKey] ix cfg.govProg
    ∃ sPost,
      handleUnlockVoteCoins ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [ownerKey] ix = c' ∧
      escrowRecord c' escrowKey =
        { escrowRecord c escrowKey with amount := escrowAmount c escrowKey - amount } ∧
      (escrowAmount c' escrowKey).toNat = (escrowAmount c escrowKey).toNat - amount.toNat ∧
      (splTokenAmount c' cfg.vaultKey).toNat = (splTokenAmount c cfg.vaultKey).toNat - amount.toNat ∧
      (splTokenAmount c' ownerTokKey).toNat = (splTokenAmount c ownerTokKey).toNat + amount.toNat := by
  intro metas ix s0
  obtain ⟨mid, hPre, hMeta, hFrMid, -⟩ := unlockPrefix_succeeds hR hE hD hDist hSz hPos hLe hSlot
  have nd := unlockBundle_nonDup hR hE hD hDist hSz amount
  generalize unlockBundle hR hE hD hDist hSz amount = b at nd hPre hMeta hFrMid
  have hInp := unlockTransferInputs b nd hR hE hD hDist hVaultBal hDestFit hMeta hFrMid
  have hRoom : StackRoom mid 449 := by
    rw [StackRoom, hMeta.stackSp]
    exact ⟨by decide, by decide⟩
  have hFit1 : VoteEscrow.amountOff.toNat + (8 : UInt64).toNat ≤ (b.acct 1).data.size :=
    Nat.le_trans (by decide : _ ≤ VoteEscrow.size.toNat) (Nat.le_of_eq hE.size.symm)
  have hAuthKey : accKey mid (b.slotPtr 6) = cfg.escAuthKey :=
    mid_accKey_eq (i := 6) (nd 6) (nd 1) (by decide) hFit1 hFrMid
  have hPda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW (readPubkey mid (AccountView.keyPtr (b.slotPtr 0)))
      cfg.bump) mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr 6)) := by
    rw [show readPubkey mid (AccountView.keyPtr (b.slotPtr 0)) = cfg.realmKey from
      mid_accKey_eq (i := 0) (nd 0) (nd 1) (by decide) hFit1 hFrMid, hMeta.callerProgramId, hAuthKey]
    exact hWf.pdaMatch
  obtain ⟨sPost, hCpi, hPost⟩ := tokenTransferCheckedSigned_exec_ok hInp hRoom
    (WireAuto.CpiBufAuto.inAccMem_sub (bundle_inAccMem b (i := 0) (nd 0) (sz := 0) (Nat.zero_le _)) (by decide))
    (hMeta.callerProgramId ▸ rfl) hPda (hAuthKey ▸ hWf.offCurve)
  have hHandle : handleUnlockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost :=
    bind_step hPre hCpi
  have hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 2 := by
      simpa [unlockIx, u64_add_0] using readIxByte b (off := 0) (by
        rw [unlockIx_size]
        decide)
    unfold GovernanceModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [ixSlice, unlockIx_size])
    refine bind_step (congrArg (SvmStep.ok · b.sPre) hTag) ?_
    exact hHandle
  have hSz3 : (b.acct 3).data.size = 165 := hD.size
  have hSz5 : (b.acct 5).data.size = 165 := hR.vaultSize
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFrameAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 3, 5]) :=
    (hFrMid.trans_union hPost.memory).weaken fun x hx => by
      rcases hx with h1 | h5 | h3
      · exact AccountFrameAuto.inDirtyDataSlots_of_field b (i := 1) (by decide) (nd 1) hFit1 x h1
      · exact AccountFrameAuto.inDirtyDataSlots_of_field b (i := 5) (by decide) (nd 5) (by omega) x h5
      · exact AccountFrameAuto.inDirtyDataSlots_of_field b (i := 3) (by decide) (nd 3) (by omega) x h3
  obtain ⟨vOld, hvOld⟩ := Option.isSome_iff_exists.mp hR.vaultExists
  obtain ⟨vNew, hvNew, -, -, -, -, -, -, hvU64, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFrameAll (i := 5) (nd 5) hvOld
      (show metaIsWritable _ cfg.vaultKey = true by simp [metaIsWritable, unlockMetas, mkMetas])
  have hVault : splTokenAmount (commitTx c metas [ownerKey] sPost) cfg.vaultKey =
      splTokenAmount c cfg.vaultKey - amount := by
    have hSzOld : vOld.data.size = 165 := by simpa [Chain.acctOrEmpty, hvOld] using hR.vaultSize
    change (commitTx c metas [ownerKey] sPost).accts cfg.vaultKey = some vNew at hvNew
    unfold splTokenAmount Chain.acctOrEmpty
    rw [hvNew, hvU64 64 (by omega)]
    exact hPost.sourceBalance.trans (congrArg (· - amount)
      (mid_splBalance_eq (i := 5) (nd 5) (nd 1) (by decide) hFit1 (by omega) hFrMid))
  obtain ⟨_, amt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV, hDst, -, -, -, -,
    ⟨-, -, -, -, hEsc⟩, -⟩ := AbstractGovUnlockCpiPost.unlock_cpi_bundle hR b.hB hHandle
  obtain rfl : amt = amount := (UInt64.sub_right_inj _).mp (hV.symm.trans hVault)
  exact ⟨sPost, hHandle, hDisp, ChainLiveness.executeChainTxn_of_ok c cfg.govProg _ metas [ownerKey] ix hDisp,
    hEsc, (congrArg (·.amount.toNat) hEsc).trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)),
    (congrArg UInt64.toNat hVault).trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hVaultBal)),
    (congrArg UInt64.toNat hDst).trans (u64_add_toNat_noWrap hDestFit)⟩

end Percolator.Verify.AbstractGovUnlockExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockExists."

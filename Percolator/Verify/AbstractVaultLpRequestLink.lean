import Percolator.Verify.AbstractVaultLpVaultLink

/-!
Compiled Op 5 (`PercolatorVault.dispatch` -> `handleRequestWithdrawVault`) commit-level linkage
and non-interference (Issue #150).

Allows WRITABLE `vaultKey`, WRITABLE `lpPflKey`, and WRITABLE `otherRecKey` while proving:
- `VaultLiveAt` and exact `vaultTotalShares` preservation,
- `lpPflKey` owner/data preservation,
- every unsigned LP's `ProtectedVaultReceipt` (`shares`, `pendingWithdrawShares`, `owner`, `data`)
  is preserved verbatim.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpRequestLink

open LeanSVM LeanSVM.Verify Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultLpVaultLink
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Compiled `handleRequestWithdrawVault` (Op 5) preserves any unsigned LP's
`ProtectedVaultReceipt` verbatim — even when `otherRecKey` is marked writable in `metas`. -/
theorem pv_request_withdraw_preserves_other_receipt
    {vaultProgId vaultKey otherRecKey lpOwner : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hNoSign : lpOwner ∉ sg)
    (hRun : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post) :
    (commitTx c metas sg post).accts otherRecKey = c.accts otherRecKey ∧
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner (commitTx c metas sg post) ∧
    vaultSharesOf (commitTx c metas sg post) otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf (commitTx c metas sg post) otherRecKey = vaultPendingOf c otherRecKey := by
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, _, _, _, count, markers,
    _, vowned, vlen, vmagic, rowned, rlen, rmagic, _, effect⟩ :=
    vault_request_effect (by change 272 ≤ STACK_MEM_HI.toNat
                             decide) (Nat.le_refl _) hRun
  obtain ⟨b, nd, rfl, rfl, rfl⟩ : ∃ b : TxSlotBundle c metas sg ix vaultProgId 2,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix vaultProgId hCpi bounds
    rw [valid.parseIxOnly_valid] at parsed
    cases parsed
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length] at count
    rw [valid.nextCursor_at (by rw [txAccSpecs_length]
                                omega)] at c1
    cases c1
    refine ⟨{ hB := bounds, hLen := by omega, hNonDup := fun i _ => ?_ }, fun _ => rfl, rfl, rfl, rfl⟩
    apply nonDup_of_marker_on_validInput valid
    apply markers
    have hCas : i.val = 0 ∨ i.val = 1 := by omega
    rcases hCas with eq | eq
    all_goals simp only [eq]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  simp only [accOwner, serializeTxWithCpi_readPubkey, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readU32, PvOff.magic, PvRecOff.magic, u64_add_0]
    at vowned vlen vmagic rowned rlen rmagic
  obtain ⟨va, vold, _, vs, _, vspan⟩ :=
    b.unpack_owned_magic_slot (nd 0) (by decide) (vowned.trans b.lift_progId) vlen vmagic
  obtain ⟨ra, rold, _, rs, _, rspan⟩ :=
    b.unpack_owned_magic_slot (nd 1) (by decide) (rowned.trans b.lift_progId) rlen rmagic
  have vacct : b.acct 0 = va := acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := acctOrEmpty_eq_of_lookup rold
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd 0) (nd 1) (vacct ▸ vs ▸ Nat.le_refl _) (racct ▸ rs ▸ Nat.le_refl _)
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat :=
    (FrameAuto.slot_spanValid (FrameAuto.slot_subspan (i := 0) (w := 1) (nd 0) (Nat.le_trans
      (by decide : ABI.accIsWritableOffset.toNat + (1 : UInt64).toNat ≤ 88)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) (nd 0)).1
  obtain ⟨_, frame, _, _⟩ := effect vspan rspan disjoint header
  have hNoSlot1 := vault_slot1_receipt_requires_owner_signer (hCpi := hCpi) bounds hRec hNoSign
    (Or.inr (Or.inr (Or.inl hRun)))
  have hNe1 : otherRecKey ≠ b.key 1 := fun eq => hNoSlot1 (by
    have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
    simp only [TypedWithdrawQueueNiAgave.KeyAt, List.getElem?_eq_getElem h1, Option.map_some]
    exact congrArg some eq.symm)
  have hNe0 : otherRecKey ≠ b.key 0 := (vault_slot0_not_receipt hRec vold (Or.inl vs)).symm
  obtain ⟨r, hr, _⟩ := hRec.1
  have hUnch : (commitTx c metas sg post).accts otherRecKey = c.accts otherRecKey :=
    b.commitTx_untouched_of_memStackOr (dirty := [0, 1]) rfl
      (frame.weaken fun x hW => b.inDirtyDataSlots_sub_inDirtySlots (hW.elim
        (AccountFrameAuto.inDirtyDataSlots_of_field b (i := 0) (by decide) (nd 0)
          (vacct ▸ vs ▸ by decide) x)
        (AccountFrameAuto.inDirtyDataSlots_of_field b (i := 1) (by decide) (nd 1)
          (racct ▸ rs ▸ by decide) x)))
      (fun i _ hK _ => by
        have hCas : i.val = 0 ∨ i.val = 1 := by omega
        rcases hCas with eq | eq
        · exact hNe0 ((congrArg b.key (Fin.ext eq)).symm.trans hK).symm
        · exact hNe1 ((congrArg b.key (Fin.ext eq)).symm.trans hK).symm)
      (fun hNone => nomatch hr.symm.trans hNone)
  exact ⟨hUnch, hRec.of_owner_data_eq hr (hUnch.trans hr) rfl rfl⟩

/-- Compiled `PercolatorVault.dispatch` Op 5 (`RequestWithdrawVault`) preserves `lpPflKey`
(even when WRITABLE), `VaultLiveAt` + exact `vaultTotalShares` (with WRITABLE `vaultKey`), and
every unsigned LP's `ProtectedVaultReceipt` verbatim. -/
theorem pv_request_withdraw_dispatch_ni
    {coreProgId vaultProgId vaultKey lpPflKey otherRecKey lpOwner : Pubkey}
    {c : Chain} {prePfl : ChainAcct}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hNonEmpty : 0 < ix.size) (hOp5 : byteArrayRead ix 0 = 5)
    (hVaultNeCore : vaultProgId ≠ coreProgId)
    (hPflLk : c.accts lpPflKey = some prePfl) (hPflOwn : prePfl.owner = coreProgId)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hNoSign : lpOwner ∉ sg)
    (hDispatch : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post) :
    let c' := commitTx c metas sg post
    (∃ postPfl, c'.accts lpPflKey = some postPfl ∧
      postPfl.owner = prePfl.owner ∧ postPfl.data = prePfl.data) ∧
    VaultLiveAt vaultProgId vaultKey c' ∧
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey ∧
    c'.accts otherRecKey = c.accts otherRecKey ∧
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c' ∧
    vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas sg ix vaultProgId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix vaultProgId bounds 0 hNonEmpty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp5] at read
  have hReq := vault_dispatch_request_run parsed read hDispatch
  obtain ⟨eff⟩ := vault_request_commit_effect bounds hReq
  have hPflNe : ¬ (lpPflKey = eff.vault ∨ lpPflKey = eff.receipt) := by
    rintro (rfl | rfl)
    · cases Option.some.inj (hPflLk.symm.trans eff.oldVault)
      exact hVaultNeCore (eff.vaultOwner.symm.trans hPflOwn)
    · cases Option.some.inj (hPflLk.symm.trans eff.oldRec)
      exact hVaultNeCore (eff.recOwner.symm.trans hPflOwn)
  obtain ⟨postPfl, hPostPfl, hPflOwnEq, hPflDataEq, _⟩ := eff.frame.present lpPflKey prePfl hPflNe hPflLk
  have hVaultRes := vaultLive_of_queueEffect eff hLive
  obtain ⟨hRecEq, hRec', hSh', hPend'⟩ := pv_request_withdraw_preserves_other_receipt bounds hRec hNoSign hReq
  exact ⟨⟨postPfl, hPostPfl, hPflOwnEq, hPflDataEq⟩, hVaultRes.1, hVaultRes.2, hRecEq, hRec', hSh', hPend'⟩

#print axioms pv_request_withdraw_preserves_other_receipt
#print axioms pv_request_withdraw_dispatch_ni

end Percolator.Verify.AbstractVaultLpRequestLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpRequestLink."

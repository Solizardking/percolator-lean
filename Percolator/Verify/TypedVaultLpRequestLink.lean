import Percolator.Verify.TypedVaultLpVaultLink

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

namespace Percolator.Verify.TypedVaultLpRequestLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpVaultLink
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

private theorem request_bundle5 {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {vault receipt owner pfl perc : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas sg ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) =
      .ok (n, vault, slice, pid) (serializeTxWithCpi c metas sg ix progId hCpi))
    (c1 : AccountView.nextCursor vault (serializeTxWithCpi c metas sg ix progId hCpi) =
      .ok receipt (serializeTxWithCpi c metas sg ix progId hCpi))
    (c2 : AccountView.nextCursor receipt (serializeTxWithCpi c metas sg ix progId hCpi) =
      .ok owner (serializeTxWithCpi c metas sg ix progId hCpi))
    (c3 : AccountView.nextCursor owner (serializeTxWithCpi c metas sg ix progId hCpi) =
      .ok pfl (serializeTxWithCpi c metas sg ix progId hCpi))
    (c4 : AccountView.nextCursor pfl (serializeTxWithCpi c metas sg ix progId hCpi) =
      .ok perc (serializeTxWithCpi c metas sg ix progId hCpi))
    (count : 5 ≤ n.toNat)
    (markers : ∀ a ∈ [vault, receipt, owner, pfl, perc],
      (serializeTxWithCpi c metas sg ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas sg ix progId 5,
      (∀ i, b.nonDup i = true) ∧ vault = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas sg).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas sg).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas sg).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas sg).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas sg).length)] at c4
  cases c4
  let b : TxSlotBundle c metas sg ix progId 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := fun i _ => by
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have hCas : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hCas with eq | eq | eq | eq | eq
      all_goals simp only [eq]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp
      · simp
      · simp }
  exact ⟨b, fun _ => rfl, rfl, rfl, rfl⟩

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
  have room : 272 ≤ (serializeTxWithCpi c metas sg ix vaultProgId hCpi).stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    _, vowned, vlen, vmagic, rowned, rlen, rmagic, _, effect⟩ :=
    vault_request_effect room (Nat.le_refl _) hRun
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := request_bundle5 bounds parsed c1 c2 c3 c4 count markers
  have own (i : Fin 5) (hO : accOwner (serializeTxWithCpi c metas sg ix vaultProgId hCpi)
      (b.slotPtr i.val) = readPubkey (serializeTxWithCpi c metas sg ix vaultProgId hCpi) b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = vaultProgId := by
    simp only [accOwner, serializeTxWithCpi_readPubkey] at hO
    change readPubkey b.sPre _ = readPubkey b.sPre _ at hO
    exact hO.trans b.lift_progId
  have vl : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen
  have rl : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen
  have vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvOff.magic, u64_add_0] using vmagic
  have rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      PvRecOff.magic, u64_add_0] using rmagic
  obtain ⟨va, vold, _, vs, _, vspan⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) (own 0 vowned) vl vm
  obtain ⟨ra, rold, _, rs, _, rspan⟩ := b.unpack_owned_magic_slot (nd 1) (by decide) (own 1 rowned) rl rm
  have vacct : b.acct 0 = va := acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := acctOrEmpty_eq_of_lookup rold
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd 0) (nd 1) (vacct ▸ vs ▸ Nat.le_refl _) (racct ▸ rs ▸ Nat.le_refl _)
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hFit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
    have hHi := info.2.1
    change (b.slotPtr 0).toNat + 88 + _ + _ < 2 ^ 64 at hHi
    have add := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    have hI0 := info.1
    omega
  obtain ⟨_, frame, _, _⟩ := effect vspan rspan disjoint header
  have hNoSlot1 := vault_slot1_receipt_requires_owner_signer (hCpi := hCpi) bounds hRec hNoSign
    (Or.inr (Or.inr (Or.inl hRun)))
  have hNe1 : otherRecKey ≠ b.key 1 := fun eq => hNoSlot1 (by
    have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
    simp only [TypedWithdrawQueueNiAgave.KeyAt, List.getElem?_eq_getElem h1, Option.map_some]
    exact congrArg some eq.symm)
  have hNe0 : otherRecKey ≠ b.key 0 := (vault_slot0_not_receipt hRec vold (Or.inl vs)).symm
  obtain ⟨r, hr, _⟩ := hRec.1
  have hUnch : (commitTx c metas sg post).accts otherRecKey = c.accts otherRecKey := by
    refine commitTx_acct_unchanged_of_memStackOr bounds hr frame (fun j hj hKeyJ ndj x hx hW => ?_)
    have hNeJ0 : j ≠ 0 := by
      rintro rfl
      exact hNe0 hKeyJ.symm
    have hNeJ1 : j ≠ 1 := by
      rintro rfl
      exact hNe1 hKeyJ.symm
    have hInfo := serializeTx_slot_info c metas sg ix vaultProgId bounds hj ndj
    have hOrig : c.acctOrEmpty (metas[j]'hj).key = r := acctOrEmpty_eq_of_lookup (hKeyJ ▸ hr)
    have hBnd := hInfo.2.1
    rw [hOrig] at hBnd
    have hOff : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      change (b.slotPtr j).toNat + 88 + r.data.size + _ < 2 ^ 64 at hBnd
      omega)
    have hFull : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      change inSpanNat (b.slotPtr j + 40) (48 + r.data.size) x at hx
      unfold inSpanNat at hx
      rw [hOff] at hx
      rw [hOrig]
      exact ⟨by omega, by omega⟩
    have hDisjSlot (i : Fin 5) (hNeI : j ≠ i.val) (off w' sz : UInt64)
        (hSpanI : SpanValid (b.dataPtr i.val) sz) (hFit : off.toNat + w'.toNat ≤ sz.toNat)
        (hSzI : (b.acct i).data.size = sz.toNat)
        (hHit : inSpan (AccountView.dataPtr (b.slotPtr i.val) + off) w' x) : False :=
      inSlotFull_disjoint_of_ne c metas sg ix vaultProgId bounds
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hNeI.symm (b.hNonDup i (nd i)) ndj (x := x) hFull (by
          have hDi := (b.slot_info (nd i)).2.1
          have hDpi : (b.dataPtr i.val).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
          have hOi : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
            (hSpanI.field_noWrap hFit).1
          change inSpan (b.dataPtr i.val + off) w' x at hHit
          unfold inSpan at hHit
          rw [hOi, hDpi] at hHit
          have hSz : (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size = sz.toNat := hSzI
          unfold inSlotFull
          rw [hSz]
          exact ⟨by omega, by omega⟩)
    rcases hW with h0 | h1
    · exact hDisjSlot 0 hNeJ0 PvOff.totalPendingShares 8 PvOff.size vspan (by decide) (vacct.symm ▸ vs) h0
    · exact hDisjSlot 1 hNeJ1 PvRecOff.pendingWithdrawShares 64 PvRecOff.size rspan (by decide)
        (racct.symm ▸ rs) h1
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
  have hVaultRes : VaultLiveAt vaultProgId vaultKey (commitTx c metas sg post) ∧
      vaultTotalShares (commitTx c metas sg post) vaultKey = vaultTotalShares c vaultKey := by
    obtain ⟨⟨va, hva, vOwn, vSz, vMag⟩, hPos⟩ := hLive
    by_cases hHit : vaultKey = eff.vault
    · subst hHit
      cases Option.some.inj (hva.symm.trans eff.oldVault)
      have hTot : vaultTotalShares (commitTx c metas sg post) eff.vault =
          vaultTotalShares c eff.vault := by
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
  obtain ⟨hRecEq, hRec', hSh', hPend'⟩ := pv_request_withdraw_preserves_other_receipt bounds hRec hNoSign hReq
  exact ⟨⟨postPfl, hPostPfl, hPflOwnEq, hPflDataEq⟩, hVaultRes.1, hVaultRes.2, hRecEq, hRec', hSh', hPend'⟩

#print axioms pv_request_withdraw_preserves_other_receipt
#print axioms pv_request_withdraw_dispatch_ni

end Percolator.Verify.TypedVaultLpRequestLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpRequestLink."

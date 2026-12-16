import Percolator.Verify.TypedInsResolvedExitBridge
import Percolator.Verify.AbstractAuthenticCorePoolFrame
import LeanSVM.Verify.Hygiene

/-!
# Post-`commitTx` Persistent SPL Settlement Readback (Issue #163)

Applies `commitTx_withdraw_spl_dest_credit` (and its vault counterpart) to connect the
VM-level SPL credit/debit from `ins_withdraw_dispatch_end_to_end` directly to the committed
withdrawal chain `commitTx b.chain metasW sgW sPost`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitCommitReadback

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractInsDelayedBridge
open Percolator.Verify.TypedInsResolvedExitBridge
open Percolator.Verify.AbstractAuthenticCorePoolFrame

/-- Committed SPL vault token account balance readback after `commitTx`. -/
theorem commitTx_withdraw_spl_vault_debit {c : Chain} {metasW : List TxAccMeta}
    {sgW : List Pubkey} {sPost : SvmState} {vaultKey : Pubkey} {vaultAcct : ChainAcct}
    {preBal payout : UInt64}
    (h7 : 7 < metasW.length) (hK7 : (metasW[7]'h7).key = vaultKey)
    (hNd7 : ((txAccSpecs c metasW sgW)[7]'(txAccSpecs_length c metasW sgW ▸ h7)).isDup = false)
    (hWrt7 : metaIsWritable metasW vaultKey = true)
    (hGet : (commitTx c metasW sgW sPost).accts vaultKey = some vaultAcct)
    (hSz : 72 ≤ vaultAcct.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 7)).toNat + 64 + 8 ≤
      2 ^ 64)
    (hSpl : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 7) = preBal - payout) :
    byteArrayReadU64 vaultAcct.data 64 = preBal - payout := by
  have hRd := commitTx_slot_readU64 c metasW sgW sPost h7 hK7 hNd7 hWrt7 hGet 64 (by omega) hNW
  exact hRd.trans hSpl

private theorem valid_linked_input (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (modId coreId : Pubkey) (bounds : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (serializeLinkedInsTx c metas sg ix modId coreId)
      ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) := by
  have lift : ∀ (s : SvmState) (lp : List (List UInt8)),
      ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) →
      ValidSerializedInput { s with linkedCalleeProgs := lp } ACC_MEM_LO
        (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
    fun _ _ hv => ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩
  exact lift _ _ (serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId _ bounds)

private theorem next_nonDup_slot {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {k : Nat} {next : AccountView}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hk : k < specs.length)
    (hNonDup : requireNonDup (accPtr ACC_MEM_LO specs k) s = .ok () s)
    (hNext : AccountView.nextCursor (accPtr ACC_MEM_LO specs k) s = .ok next s) :
    (specs[k]'hk).isDup = false ∧ next = accPtr ACC_MEM_LO specs (k + 1) := by
  have hMark : s.readU8 (accPtr ACC_MEM_LO specs k) = ABI.nonDupMarker :=
    ((requireNonDup_ok_iff ..).mp hNonDup).1
  have hSlot := hv.slotsValid k hk
  have hNd : (specs[k]'hk).isDup = false := by
    cases hd : (specs[k]'hk).isDup with
    | false => rfl
    | true =>
      simp only [ValidAccSlot, hd, ↓reduceIte] at hSlot
      exact False.elim (hSlot.2 (hSlot.1.symm.trans hMark))
  exact ⟨hNd, (SvmStep.ok.inj (hNext.symm.trans (hv.nextCursor_at hk))).1⟩

private theorem writable_of_nonDup_flag {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {k : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false)
    (hFlag : ((serializeLinkedInsTx c metas sg ix modId coreId).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accIsWritableOffset) != 0) = true) :
    metaIsWritable metas (metas[k]'hk).key = true := by
  have hI := (serializeTx_slot_info c metas sg ix modId bounds hk hNd).2.2.2.2.2.2.2.2.1
  have hNe : (serializeTx c metas sg ix modId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accIsWritableOffset) ≠ 0 := by
    simpa [serializeLinkedInsTx, serializeTxWithCpi, SvmState.readU8] using hFlag
  exact hI.mp hNe

/-- Derives committed withdrawal chain `commitTx` destination & vault SPL balance readbacks
    directly from `EndToEndPoolHyps`, `AgaveTxBounds`, and the VM-level SPL settlement equations
    using `commitTx_withdraw_spl_dest_credit` and `commitTx_withdraw_spl_vault_debit`. -/
theorem commitTx_withdraw_spl_settlement {c : Chain} {metasW : List TxAccMeta}
    {sgW : List Pubkey} {ixW : ByteArray} {modId coreId : Pubkey} {sPost : SvmState}
    {nW : UInt64} {ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {progIdW : Ptr} {ixSliceW : LeanSVM.ByteSlice} {ins preDest preVlt payout : UInt64}
    (boundsW : AgaveTxBounds c metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (H : EndToEndPoolHyps 0 (serializeLinkedInsTx c metasW sgW ixW modId coreId) ACC_MEM_LO nW
      (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 1)
      ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW ins)
    (hDest : splBalance sPost destW = preDest + payout)
    (hVlt : splBalance sPost vaultW = preVlt - payout) :
    (∃ destAcct,
      (commitTx c metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
      (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = preDest + payout)) ∧
    (∃ vaultAcct,
      (commitTx c metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
      (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = preVlt - payout)) := by
  have hv := valid_linked_input c metasW sgW ixW modId coreId boundsW
  have hSL : 10 ≤ (txAccSpecs c metasW sgW).length := (txAccSpecs_length c metasW sgW).symm ▸ hLenW10
  have hP := H.parsed
  have hG := H.guards.nd
  obtain ⟨_, h2⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c2
  rw [h2] at hP hG
  obtain ⟨_, h3⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c3
  rw [h3] at hP hG
  obtain ⟨_, h4⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c4
  rw [h4] at hP hG
  obtain ⟨_, h5Eq⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c5
  rw [h5Eq] at hP hG
  obtain ⟨hNd5, h6⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c6
  rw [h6] at hP hG
  obtain ⟨_, h7Eq⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c7
  rw [h7Eq] at hP hG
  obtain ⟨hNd7, _⟩ := next_nonDup_slot hv (by omega) (hG _ (by simp)) hP.c8
  have hW5 : metaIsWritable metasW (metasW[5]'(by omega)).key = true :=
    writable_of_nonDup_flag boundsW (by omega) hNd5 (h5Eq ▸ H.wDest)
  have hW7 : metaIsWritable metasW (metasW[7]'(by omega)).key = true :=
    writable_of_nonDup_flag boundsW (by omega) hNd7 (h7Eq ▸ H.wVault)
  have hB5 := nonDup_slot_bounds hv (k := 5) (by omega) hNd5
  have hB7 := nonDup_slot_bounds hv (k := 7) (by omega) hNd7
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hNW5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 5)).toNat + 64 + 8 ≤
      2 ^ 64 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 5) (b := 88)
      (by omega)
    change (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 5 + 88).toNat + 64 + 8 ≤ 2 ^ 64
    omega
  have hNW7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 7)).toNat + 64 + 8 ≤
      2 ^ 64 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 7) (b := 88)
      (by omega)
    change (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 7 + 88).toNat + 64 + 8 ≤ 2 ^ 64
    omega
  have hGet5 := commitTx_writable_at_slot c metasW sgW sPost hW5 (by omega) rfl hNd5
  have hGet7 := commitTx_writable_at_slot c metasW sgW sPost hW7 (by omega) rfl hNd7
  refine ⟨⟨_, hGet5, fun hSz5 => ?_⟩, ⟨_, hGet7, fun hSz7 => ?_⟩⟩
  · exact commitTx_withdraw_spl_dest_credit (by omega) rfl hNd5 hW5 hGet5 hSz5 hNW5 (h5Eq ▸ hDest)
  · exact commitTx_withdraw_spl_vault_debit (by omega) rfl hNd7 hW7 hGet7 hSz7 hNW7 (h7Eq ▸ hVlt)

/-- Lifts the VM-level withdrawal payment conclusion from `ins_withdraw_dispatch_end_to_end`
    to include post-`commitTx` persistent SPL destination & vault balance readbacks. -/
theorem commitTx_withdraw_spl_pay_lift {c : Chain} {metasW : List TxAccMeta}
    {sgW : List Pubkey} {ixW : ByteArray} {modId coreId : Pubkey} {sPost : SvmState}
    {nW : UInt64} {ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {progIdW : Ptr} {ixSliceW : LeanSVM.ByteSlice} {ins : UInt64} {pay : Nat}
    (boundsW : AgaveTxBounds c metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (H : EndToEndPoolHyps 0 (serializeLinkedInsTx c metasW sgW ixW modId coreId) ACC_MEM_LO nW
      (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 1)
      ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW ins)
    (hPayW : 0 < pay → ∃ payout : UInt64,
      payout.toNat = pay ∧
      splBalance sPost destW =
        splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) destW + payout ∧
      splBalance sPost vaultW =
        splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) vaultW - payout ∧
      sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
        (serializeLinkedInsTx c metasW sgW ixW modId coreId).readU64
          (mktW.dataPtr + MktOff.insurance) - payout) :
    0 < pay → ∃ payout : UInt64,
      payout.toNat = pay ∧
      splBalance sPost destW =
        splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) destW + payout ∧
      splBalance sPost vaultW =
        splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) vaultW - payout ∧
      sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
        (serializeLinkedInsTx c metasW sgW ixW modId coreId).readU64
          (mktW.dataPtr + MktOff.insurance) - payout ∧
      (∃ destAcct,
        (commitTx c metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 =
          splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) destW + payout)) ∧
      (∃ vaultAcct,
        (commitTx c metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 =
          splBalance (serializeLinkedInsTx c metasW sgW ixW modId coreId) vaultW - payout)) := by
  intro hPos
  obtain ⟨payout, hPOut, hDest, hVlt, hMkt⟩ := hPayW hPos
  have hCmt := commitTx_withdraw_spl_settlement boundsW hLenW10 H hDest hVlt
  exact ⟨payout, hPOut, hDest, hVlt, hMkt, hCmt.1, hCmt.2⟩

#print axioms commitTx_withdraw_spl_vault_debit
#print axioms commitTx_withdraw_spl_settlement
#print axioms commitTx_withdraw_spl_pay_lift

end Percolator.Verify.TypedInsResolvedExitCommitReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitCommitReadback."

import Percolator.Verify.AbstractShareLedgerVaultTraceC
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
theorem withdraw_bookkeeping_execution {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead : Nat} {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {burn : UInt64} {initial clocked queuedState valued aligned booked u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (ev : a.vault = b.slotPtr 0) (er : a.receipt = b.slotPtr 1) (_eo : a.owner = b.slotPtr 2)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat)
    (recSize : (b.acct 1).data.size = PvRecOff.size.toNat) (wp : WritableSlot b 0) (wr : WritableSlot b 1)
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (recFull : SpanValid a.receipt 240) (ownSpan : SpanValid a.owner 88)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (recOwnDisj : spansDisjoint a.receipt 240 a.owner 88) (vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240)
    (vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88) (initialMem : initial.mem = b.sPre.mem)
    (_initialFrame : MemStackOr b.sPre initial (fun _ => False))
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (initialVaultMagic : initial.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT)
    (clockFrame : MemStackOr initial clocked (fun _ => False))
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame' : MemStackOr queuedState valued (fun _ => False))
    (alignFrame' : MemStackOr valued aligned (fun _ => False))
    (b1Frame : MemStackOr aligned booked (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (b2Frame : MemStackOr booked u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
      inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (a.owner + ABI.accLamportsOffset) 8 x))
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (queueTotal : (queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
      (clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
        min burn.toNat (clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat)
    (covered : burn ≤ aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares))
    (totalCovered : burn ≤ aligned.readU64 (a.vault.dataPtr + PvOff.totalShares))
    (totalWritten : booked.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) - burn) (applyRun : pvApplyWithdrawReceipt a.receipt a.owner
      (aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) - burn) burn booked = .ok () u)
    (room : 8 ≤ booked.stackSp.toNat) (hi : booked.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ ks, VaultShareLedgerInv progId vault ks dead (commitTx c metas signers u) := by
  obtain ⟨readShares, readPending, readMagic, readTotal, initialTotal, readQueue, initialQueue,
    initialPending, initialMagic, initialBinding⟩ := withdraw_stage_readbacks vspan rspan recFull ownSpan
      dataDisj recOwnDisj vaultRecGeom vaultOwnGeom clockFrame queueFrame freshFrame' alignFrame' b1Frame b2Frame
  obtain ⟨oldReceipt, oldShares, oldPending⟩ := withdraw_entry_receipt b nd recOwner recSize oldMagic oldBinding
  have initialRead64 (p : Ptr) : initial.readU64 p = b.sPre.readU64 p :=
    readU64_eq_of_mem_eq (fun k _ => congrFun initialMem (p + UInt64.ofNat k))
  have initialRead32 (p : Ptr) : initial.readU32 p = b.sPre.readU32 p :=
    readU32_eq_of_mem_eq (fun k _ => congrFun initialMem (p + UInt64.ofNat k))
  have initialKey (p : Ptr) : readPubkey initial p = readPubkey b.sPre p := readKey_of_mem_eq initialMem p
  have beforeShares : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) := by
    have keep : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.shares) := readShares
    rw [keep, er]
    exact initialRead64 _
  have beforePending : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) := by
    have keep : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := readPending
    rw [keep, er]
    exact initialRead64 _
  by_cases tracked : b.key 0 = vault
  · have queued : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ≤
        aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [beforeShares, beforePending, oldShares, oldPending]
      exact inv.pending_le _ (inv.receipts.complete _ (tracked ▸ oldReceipt))
    obtain ⟨shares, pending, closed, retained⟩ := vault_receipt_burn_effect recFull ownSpan recOwnDisj
      room hi covered queued applyRun
    have fields : WithdrawLedgerFields b burn.toNat u := by
      refine ⟨wp, wr, poolOwner, recOwner, poolSize, recSize, oldMagic, oldBinding, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← beforeShares]
        exact UInt64.le_iff_toNat_le.mp covered
      · change u.readU32 (AccountView.dataPtr (b.slotPtr 0) + PvOff.magic) = MAGIC_PVAULT
        rw [← ev]
        have h := initialVaultMagic
        have keep : u.readU32 (a.vault.dataPtr + PvOff.magic) =
        initial.readU32 (a.vault.dataPtr + PvOff.magic) := readMagic
        exact keep.trans h
      · change (u.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.totalShares)).toNat = _
        rw [← ev]
        have keep : u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        booked.readU64 (a.vault.dataPtr + PvOff.totalShares) := readTotal
        have before : aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) =
            b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) := by
          have eq : aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        initial.readU64 (a.vault.dataPtr + PvOff.totalShares) := initialTotal
          rw [eq, ev]
          exact initialRead64 _
        rw [keep, totalWritten, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp totalCovered), before]
      · change (u.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.totalPendingShares)).toNat = _
        rw [← ev]
        have keep : u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
        queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) := readQueue
        have poolBefore : clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
            b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares) := by
          have eq : clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
        initial.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) := initialQueue
          rw [eq, ev]
          exact initialRead64 _
        have pendingBefore : clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
            b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) := by
          have eq : clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := initialPending
          rw [eq, er]
          exact initialRead64 _
        rw [keep, queueTotal, poolBefore, pendingBefore]
      · rw [beforeShares, er] at shares
        exact shares
      · rw [beforePending, er] at pending
        exact pending
      · intro nonzero
        have ne : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) ≠
            burn := by
          intro eq
          rw [← beforeShares, eq, Nat.sub_self] at nonzero
          exact nonzero rfl
        have remaining : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) -
            burn ≠ 0 := by
          intro zero
          apply ne
          apply UInt64.toNat_inj.mp
          have sub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
          have zeroNat := congrArg UInt64.toNat zero
          rw [sub] at zeroNat
          have le := UInt64.le_iff_toNat_le.mp covered
          change _ - _ = 0 at zeroNat
          omega
        have keepBinding := withdraw_partial_binding rspan room hi remaining applyRun
        refine ⟨?_, ?_⟩
        · change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
          rw [← er, retained ne]
          have before : booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
              b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) := by
            have eq : booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
        initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) := initialMagic
            rw [eq, er]
            exact initialRead32 _
          exact before.trans oldMagic
        · change readPubkey u (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _
          rw [← er, keepBinding]
          have before : readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
              readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) := by
            have eq : readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
        readPubkey initial (a.receipt.dataPtr + PvRecOff.vault) := initialBinding
            rw [eq, er]
            exact initialKey _
          exact before.trans oldBinding
      · intro empty
        have eq : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
            burn := by
          apply UInt64.toNat_inj.mp
          rw [← beforeShares] at empty
          have le := UInt64.le_iff_toNat_le.mp covered
          omega
        change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
        rw [← er]
        exact closed eq
    exact withdraw_bookkeeping_preserves b nd inv fields frame
  · have headers := (withdraw_pre_cpi_facts b nd frame).1
    have pool := readback_of_fields wp (headers 0).1 (headers 0).2
    have recRead := readback_of_fields wr (headers 1).1 (headers 1).2
    have postKey : byteArrayReadPubkey ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
        PvRecOff.vault.toNat = readPubkey u (b.dataPtr 1 + PvRecOff.vault) := by
      rw [recRead.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (by
        rw [recSize]
        decide) (by
        have := recRead.span_valid.2
        omega), UInt64.ofNat_toNat]
      rfl
    have postMagic : byteArrayReadU32 ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
        PvRecOff.magic.toNat = u.readU32 (b.dataPtr 1 + PvRecOff.magic) := by
      rw [recRead.data_eq, byteArrayReadU32_readByteArray _ _ _ _ (by
        rw [recSize]
        decide) (by
        have := recRead.span_valid.2
        omega), UInt64.ofNat_toNat]
      rfl
    have postRec : ¬ VaultRecBound progId vault (commitTx c metas signers u) (b.key 1) := by
      by_cases empty : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) - burn = 0
      · rw [empty] at applyRun
        have closed := (vault_apply_full_effect recFull ownSpan recOwnDisj applyRun).2.1
        apply vault_closed_not_receipt
        change byteArrayReadU32 _ PvRecOff.magic.toNat = _
        rw [postMagic]
        change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
        rw [← er]
        exact closed
      · have keepBinding := withdraw_partial_binding rspan room hi empty applyRun
        have binding : readPubkey u (a.receipt.dataPtr + PvRecOff.vault) = b.key 0 := by
          rw [keepBinding, initialBinding, er, initialKey]
          exact oldBinding
        rintro ⟨a', lookup, _, _, _, bound⟩
        have postBound : byteArrayReadPubkey ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
            PvRecOff.vault.toNat = vault := by
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
          exact bound
        rw [postKey] at postBound
        change readPubkey u (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _ at postBound
        rw [← er, binding] at postBound
        exact tracked postBound
    refine ⟨keys, withdraw_untracked_frame inv (withdraw_pre_cpi_facts b nd frame).2 tracked oldReceipt
      (Nat.le_of_eq poolSize.symm) ?_ postRec⟩
    rw [pool.data_size_eq, poolSize]
    exact Nat.le_refl _
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."

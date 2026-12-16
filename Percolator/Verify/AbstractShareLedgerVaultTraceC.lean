import Percolator.Verify.AbstractShareLedgerVaultTraceB
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
theorem withdraw_suffix_word {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState} {p : Ptr}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (frame : MemStackOr b.sPre u (withdrawFootprint b)) (span : SpanValid p 9) (above : (b.slotPtr 3).toNat ≤ p.toNat) :
    u.readU64 (p + 1) = b.sPre.readU64 (p + 1) := by
  have off := span.field_noWrap (off := 1) (w := 8) (by decide)
  apply readU64_eq_of_memEqRange off.2.1
  intro x hit
  apply withdraw_suffix_frame b nd frame x
  have inside := span.inSpan_sub (off := 1) (w := 8) (by decide) hit
  unfold inSpan at inside
  omega
theorem readKey_of_mem_eq {s t : SvmState} (same : s.mem = t.mem) (p : Ptr) :
    readPubkey s p = readPubkey t p := by
  have word (q : Ptr) : s.readU64 q = t.readU64 q :=
    readU64_eq_of_mem_eq (fun k _ => congrFun same (q + UInt64.ofNat k))
  simp only [readPubkey, word]
theorem withdraw_context {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {initial : SvmState} {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {ixMin : UInt64}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (entry : WithdrawEntry ACC_MEM_LO initial a ixMin)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10]) :
    entry.count.toNat = metas.length ∧ (b.acct 0).owner = progId ∧ (b.acct 1).owner = progId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      WritableSlot b 0 ∧ WritableSlot b 1 ∧
      SpanValid a.vault.dataPtr PvOff.size ∧ SpanValid a.receipt.dataPtr PvRecOff.size ∧
      SpanValid a.receipt 240 ∧ SpanValid a.owner 88 ∧
      spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size ∧
      spansDisjoint a.receipt 240 a.owner 88 ∧ spansDisjoint a.vault 392 a.receipt 240 ∧
      spansDisjoint a.vault 392 a.owner 88 ∧ MemStackOr b.sPre initial (fun _ => False) ∧
      b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0 ∧
      SpanValid entry.slice.ptr ixMin ∧ (b.slotPtr 3).toNat ≤ entry.slice.ptr.toNat := by
  have fixed := bindings
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨ev, er, eo, ed, ex, epfl, ea, em, edv, et, ep⟩ := fixed
  have initialMem : initial.mem = b.sPre.mem := by
    rw [← initialEq]
    rfl
  have hdr (i : Fin 11) := deposit_serial_header b i (nd i) initialMem
  have sizeNat (i : Fin 11) := deposit_size_nat b i (nd i)
  have parsed := (b.validInputWithCpi hCpi).parseIxOnly_valid
  change Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = _ at parsed
  rw [initialEq] at parsed
  have parsedEq := (SvmStep.ok.inj (parsed.symm.trans entry.parsed)).1
  have count : entry.count.toNat = metas.length := by
    have eq := congrArg Prod.fst parsedEq
    dsimp only at eq
    rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (b.validInputWithCpi hCpi).lenLt64]
    exact txAccSpecs_length c metas signers
  have pid : readPubkey initial entry.program = progId := by
    have eq := congrArg (fun r => r.2.2.2) parsedEq
    dsimp only at eq
    have ptr : entry.program = b.progIdPtr := eq.symm
    rw [ptr]
    rw [← initialEq]
    change readPubkey b.sPre b.progIdPtr = progId
    exact b.lift_progId
  have poolOwner : (b.acct 0).owner = progId := by
    have h := entry.vaultOwner
    rw [ev] at h
    exact (hdr 0).2.1.symm.trans (h.trans pid)
  have recOwner : (b.acct 1).owner = progId := by
    have h := entry.receiptOwner
    rw [er] at h
    exact (hdr 1).2.1.symm.trans (h.trans pid)
  have poolSize : (b.acct 0).data.size = PvOff.size.toNat := by
    have h := entry.vaultSize
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 0).data.size := (hdr 0).2.2
    rw [ev, head] at h
    exact (sizeNat 0).symm.trans (congrArg UInt64.toNat h)
  have recSize : (b.acct 1).data.size = PvRecOff.size.toNat := by
    have h := entry.receiptSize
    have head : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2
    rw [er, head] at h
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat h)
  have writable (i : Fin 11) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem] using flag)⟩
  have wp := writable 0 (ev ▸ entry.vaultWritable)
  have wr := writable 1 (er ▸ entry.receiptWritable)
  have vspan : SpanValid a.vault.dataPtr PvOff.size := by
    rw [ev]
    have span : SpanValid (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) := (b.slot_spanValid (nd 0)).1
    rw [poolSize, UInt64.ofNat_toNat] at span
    exact span
  have rspan : SpanValid a.receipt.dataPtr PvRecOff.size := by
    rw [er]
    have span : SpanValid (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size) := (b.slot_spanValid (nd 1)).1
    rw [recSize, UInt64.ofNat_toNat] at span
    exact span
  have headerSpan (i : Fin 11) : SpanValid (b.slotPtr i.val) 88 := by
    have h := b.slot_info (nd i)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1, by
      change _ + 88 < 2 ^ 64
      omega⟩
  have recFull : SpanValid a.receipt 240 := by
    rw [er]
    have h : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 < 2 ^ 64 := (b.slot_info (nd 1)).2.1
    exact ⟨(headerSpan 1).1, by
      rw [recSize] at h
      change _ + 240 < 2 ^ 64
      change _ + 88 + 152 + 10240 < 2 ^ 64 at h
      omega⟩
  have ownSpan : SpanValid a.owner 88 := eo ▸ headerSpan 2
  have dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size := by
    rw [ev, er]
    exact b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1)
      (Nat.le_of_eq poolSize.symm) (Nat.le_of_eq recSize.symm)
  have recOwnDisj : spansDisjoint a.receipt 240 a.owner 88 := by
    rw [er, eo]
    have h := slotDisjoint (b := b) (i := 1) (j := 2) (by decide) (nd 1) (nd 2)
    change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 1).toNat at h
    rw [recSize] at h
    unfold spansDisjoint
    change _ + 240 ≤ _ ∨ _ + 88 ≤ _
    change _ + 88 + 152 + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at h
    omega
  have vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240 := by
    rw [ev, er]
    have h := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) (nd 0) (nd 1)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 1).toNat ∨
      (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [poolSize, recSize] at h
    unfold spansDisjoint
    change _ + 392 ≤ _ ∨ _ + 240 ≤ _
    change _ + 88 + 304 + 10240 ≤ _ ∨ _ + 88 + 152 + 10240 ≤ _ at h
    omega
  have vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88 := by
    rw [ev, eo]
    have h := slotDisjoint (b := b) (i := 0) (j := 2) (by decide) (nd 0) (nd 2)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [poolSize] at h
    unfold spansDisjoint
    change _ + 392 ≤ _ ∨ _ + 88 ≤ _
    change _ + 88 + 304 + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at h
    omega
  have initialFrame : MemStackOr b.sPre initial (fun _ => False) := by
    intro x _
    exact congrFun initialMem x
  have oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC := by
    rw [← b.sPreCpi_readU32 hCpi]
    change (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr 1 + PvRecOff.magic) = _
    rw [initialEq]
    change initial.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
    rw [← er]
    exact entry.receiptMagic
  have oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0 := by
    rw [← b.sPreCpi_readPubkey hCpi]
    change readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 1 + PvRecOff.vault) = _
    rw [initialEq]
    change readPubkey initial (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _
    rw [← er]
    exact entry.receiptVault.trans (ev ▸ (hdr 0).1)
  have valid := b.validInputWithCpi hCpi
  have noWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have enoughSpecs : 11 ≤ b.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have endNat : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := valid.accPtr_toNat (Nat.le_refl b.specs.length)
  have slotNat := valid.accPtr_toNat (by omega : 3 ≤ b.specs.length)
  have ptrEq : entry.slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 := (congrArg (fun r => r.2.2.1.ptr) parsedEq).symm
  have lenEq : entry.slice.len = UInt64.ofNat ix.size := (congrArg (fun r => r.2.2.1.len) parsedEq).symm
  have ptrNat : entry.slice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [ptrEq, u64_add_toNat_noWrap (by
      change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 < 2 ^ 64
      rw [endNat]
      omega)]
    change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 = _
    rw [endNat]
  have ixEnough : ixMin.toNat ≤ ix.size := by
    have enough := UInt64.le_iff_toNat_le.mp entry.enough.2
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at enough
    exact enough
  have ixSpan : SpanValid entry.slice.ptr ixMin := by
    unfold SpanValid
    rw [ptrNat]
    exact ⟨by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega, by omega⟩
  have ixAbove : (b.slotPtr 3).toNat ≤ entry.slice.ptr.toNat := by
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ _
    rw [slotNat, ptrNat]
    have := accOffsetNat_le_total (accs := b.specs) (by omega : 3 ≤ b.specs.length)
    omega
  exact ⟨count, poolOwner, recOwner, poolSize, recSize, wp, wr, vspan, rspan, recFull, ownSpan,
    dataDisj, recOwnDisj, vaultRecGeom, vaultOwnGeom, initialFrame, oldMagic, oldBinding, ixSpan, ixAbove⟩
theorem withdraw_stage_readbacks {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {initial clocked queuedState valued aligned booked u : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (recFull : SpanValid a.receipt 240) (ownSpan : SpanValid a.owner 88)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (_recOwnDisj : spansDisjoint a.receipt 240 a.owner 88) (vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240)
    (vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88)
    (clockFrame : MemStackOr initial clocked (fun _ => False))
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame : MemStackOr queuedState valued (fun _ => False))
    (alignFrame : MemStackOr valued aligned (fun _ => False))
    (b1Frame : MemStackOr aligned booked (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (b2Frame : MemStackOr booked u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
      inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (a.owner + ABI.accLamportsOffset) 8 x)) :
    aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) = initial.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
    booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
    u.readU32 (a.vault.dataPtr + PvOff.magic) = initial.readU32 (a.vault.dataPtr + PvOff.magic) ∧
    u.readU64 (a.vault.dataPtr + PvOff.totalShares) = booked.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
    aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) = initial.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
    u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
      queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) ∧
    clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
      initial.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) ∧
    clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
    booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) = initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
    readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
      readPubkey initial (a.receipt.dataPtr + PvRecOff.vault) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_pres_close
theorem withdraw_partial_binding {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (valid : SpanValid receipt.dataPtr PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nonzero : remaining ≠ 0) (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    readPubkey t (receipt.dataPtr + PvRecOff.vault) = readPubkey s (receipt.dataPtr + PvRecOff.vault) := by
  have frame := (vault_apply_partial_effect valid room hi nonzero run).1
  exact frame.readPubkey_outside valid (by decide) (by
    intro x hit write
    have fit := valid.field_noWrap (by decide :
      PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
    have binding := valid.field_noWrap (by decide :
      PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)
    unfold inSpan at hit write
    rw [fit.1] at write
    rw [binding.1] at hit
    change _ + 8 ≤ _ ∧ _ < _ + 8 + 32 at hit
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at write
    omega)
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."

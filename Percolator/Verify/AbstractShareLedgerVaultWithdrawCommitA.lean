import Percolator.Verify.AbstractShareLedgerVaultWithdrawD
/-!
Serialized withdrawal frames, exact bookkeeping readback, and payout-stage extraction.
The prefix frame includes receipt and owner rent-transfer lamports. Zero-payout continuation
preservation follows from the exact bookkeeping fields. The full handler-to-commit composition
and positive-payout CPI preservation remain outstanding.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVaultWithdraw
/-- Rollback uses the original enumeration and dead shares. Successful runs use the supplied bridge. -/
theorem vault_compiled_withdraw_preserves_of_success {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : VaultShareLedgerInv progId vault keys dead c)
    (success : ∀ post, PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post →
      ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers post)) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rcases vault_compiled_withdraw_cases bounds nonempty opcode with reverted | committed
  · rw [reverted]
    exact ⟨keys, inv⟩
  · obtain ⟨post, run, result⟩ := committed
    rw [result]
    exact success post run
/-- A successful checked prefix identifies eleven distinct serialized account slots. -/
theorem withdraw_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {ixMin : UInt64}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) a ixMin) :
    ∃ b : TxSlotBundle c metas signers ix progId 11, a.vault = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧
      a.owner = b.slotPtr 2 ∧ a.destTok = b.slotPtr 3 ∧ a.dex = b.slotPtr 4 ∧ a.vaultPfl = b.slotPtr 5 ∧
      a.vaultAuthPda = b.slotPtr 6 ∧ a.mint = b.slotPtr 7 ∧ a.dexVault = b.slotPtr 8 ∧ a.tokProg = b.slotPtr 9 ∧
      a.percProg = b.slotPtr 10 := by
  let specs := txAccSpecs c metas signers
  have valid := bounds.valid_input_withCpi progId hCpi
  have parsed := valid.parseIxOnly_valid
  rw [entry.parsed] at parsed
  have count : entry.count = UInt64.ofNat specs.length := by exact congrArg (fun r => r.1) (SvmStep.ok.inj parsed).1
  have first : a.vault = accPtr ACC_MEM_LO specs 0 := by exact congrArg (fun r => r.2.1) (SvmStep.ok.inj parsed).1
  have enough : 11 ≤ specs.length := by
    have h := entry.enough.1
    rw [count] at h
    have conv : (UInt64.ofNat specs.length).toNat = specs.length := UInt64.toNat_ofNat_of_lt valid.lenLt64
    have hn := UInt64.le_iff_toNat_le.mp h
    rw [conv] at hn
    exact hn
  have len : 11 ≤ (txAccSpecs c metas signers).length := enough
  have slot1 : a.receipt = accPtr ACC_MEM_LO specs 1 := by
    have step := entry.cursor0
    rw [first, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot2 : a.owner = accPtr ACC_MEM_LO specs 2 := by
    have step := entry.cursor1
    rw [slot1, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot3 : a.destTok = accPtr ACC_MEM_LO specs 3 := by
    have step := entry.cursor2
    rw [slot2, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot4 : a.dex = accPtr ACC_MEM_LO specs 4 := by
    have step := entry.cursor3
    rw [slot3, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot5 : a.vaultPfl = accPtr ACC_MEM_LO specs 5 := by
    have step := entry.cursor4
    rw [slot4, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot6 : a.vaultAuthPda = accPtr ACC_MEM_LO specs 6 := by
    have step := entry.cursor5
    rw [slot5, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot7 : a.mint = accPtr ACC_MEM_LO specs 7 := by
    have step := entry.cursor6
    rw [slot6, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot8 : a.dexVault = accPtr ACC_MEM_LO specs 8 := by
    have step := entry.cursor7
    rw [slot7, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot9 : a.tokProg = accPtr ACC_MEM_LO specs 9 := by
    have step := entry.cursor8
    rw [slot8, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have slot10 : a.percProg = accPtr ACC_MEM_LO specs 10 := by
    have step := entry.cursor9
    rw [slot9, valid.nextCursor_at (by omega)] at step
    exact (SvmStep.ok.inj step).1.symm
  have nd : ∀ i : Fin 11, specs[i.val].isDup = false := by
    intro i
    apply nonDup_of_marker_on_validInput valid (by omega)
    have mark := entry.markers
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
    rcases cases with idx | idx | idx | idx | idx | idx | idx | idx | idx | idx | idx
    · have h := mark a.vault (by simp)
      rw [first] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.receipt (by simp)
      rw [slot1] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.owner (by simp)
      rw [slot2] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.destTok (by simp)
      rw [slot3] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.dex (by simp)
      rw [slot4] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.vaultPfl (by simp)
      rw [slot5] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.vaultAuthPda (by simp)
      rw [slot6] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.mint (by simp)
      rw [slot7] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.dexVault (by simp)
      rw [slot8] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.tokProg (by simp)
      rw [slot9] at h
      simpa only [SvmState.readU8, idx] using h
    · have h := mark a.percProg (by simp)
      rw [slot10] at h
      simpa only [SvmState.readU8, idx] using h
  let b : TxSlotBundle c metas signers ix progId 11 :=
    ⟨bounds, by simpa only [specs, txAccSpecs_length] using enough, fun _ => true, fun i _ => nd i⟩
  refine ⟨b, first, slot1, slot2, slot3, slot4, slot5, slot6, slot7, slot8, slot9, slot10⟩
open Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM.Verify.TxCommitFrame
/-- Receipt closure also writes the two rent-transfer lamport words. -/
def withdrawFootprint {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) : Ptr → Prop :=
  fun x => dirtyData b [0, 1] x ∨
    inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x
private theorem withdraw_header_avoids {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) {i : Fin 11}
    (nd : b.nonDup i = true) {x : Ptr} (hit : inSpan (b.slotPtr i.val) 88 x) :
    ¬ dirtyData b [0, 1] x := by
  rintro ⟨j, _, nj, inside⟩
  have hi := b.slot_info nd
  have hj := b.slot_info nj
  have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hit
  change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at inside
  unfold inSpanNat at inside
  rw [dp] at inside
  change _ ≤ _ ∧ _ < _ + 88 at hit
  by_cases eq : j = i
  · subst j
    omega
  · have disjoint := slotDisjoint eq nj nd
    unfold SlotDisjoint at disjoint
    change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disjoint
    rcases disjoint with before | after
    · omega
    · omega
/-- The widened prefix frame preserves owner and length fields, and all clean account data. -/
theorem withdraw_pre_cpi_facts {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre t (withdrawFootprint b)) : (∀ i : Fin 11,
      accOwner t (b.slotPtr i.val) = (b.acct i).owner ∧
      (t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size) ∧
    AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key 0 ∨ k = b.key 1) := by
  have lamports (i j : Fin 11) (x : Ptr)
      (hit : inSlotHeaderOrData (b.slotPtr i.val) (b.acct i).data.size x) :
      ¬ inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x :=
    TypedSimpleWire.lamports_avoid b (nd j) (D := fun _ => False)
      i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) id x hit
  constructor
  · intro i
    have info := b.slot_info (nd i)
    have span : SpanValid (b.slotPtr i.val) 88 :=
      ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) info.1, by
        change _ + 88 < 2 ^ 64
        omega⟩
    have keep (x : Ptr) (hit : inSpan (b.slotPtr i.val) 88 x)
        (field : inSlotHeaderOrData (b.slotPtr i.val) (b.acct i).data.size x) :
        t.mem x = b.sPre.mem x := by
      apply frame x
      rintro (stack | data | rent | refund)
      · have low := span.1
        unfold inSpan at hit
        omega
      · exact withdraw_header_avoids b (nd i) hit data
      · exact lamports i 1 x field rent
      · exact lamports i 2 x field refund
    have owner : AccMemUnchanged b.sPre t (b.slotPtr i.val + ABI.accOwnerOffset) 32 := by
      intro x hit
      exact (keep x (span.inSpan_sub (by decide) hit) (Or.inl hit)).symm
    have len : AccMemUnchanged b.sPre t (b.slotPtr i.val + ABI.accDataLenOffset) 8 := by
      intro x hit
      exact (keep x (span.inSpan_sub (by decide) hit) (Or.inr (Or.inl hit))).symm
    refine ⟨?_, ?_⟩
    · have equal := owner.readPubkey
        (span.subspan (off := ABI.accOwnerOffset) (subSz := 32) (by decide))
        (off := 0) (by decide)
      simp only [u64_add_0] at equal
      exact equal.symm.trans info.2.2.2.2.1
    · have equal := (len.readU64
        (span.subspan (off := ABI.accDataLenOffset) (subSz := 8) (by decide)) (off := 0) (by decide)).symm
      simp only [u64_add_0] at equal
      rw [equal, info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have bound := info.2.1
        omega)]
  · apply AgaveAuto.accountFrame_of_avoid b.hB rfl frame
    apply AgaveAuto.SlotsAvoid.union
    · apply AgaveAuto.SlotsAvoid.of_dirtyData
      intro k member
      simpa only [dirtyKeys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using member
    · exact (TypedSimpleWire.lamports_avoid b (nd 1)).union
        (TypedSimpleWire.lamports_avoid b (nd 2))
open Percolator.PercolatorVault
theorem withdraw_receipt_frame_shared {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88)
    (_disjoint : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (owner + ABI.accLamportsOffset) 8 x) := by
  have data : SpanValid receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  by_cases nonzero : remaining ≠ 0
  · have effect := vault_apply_partial_effect data room hi nonzero run
    apply effect.1.weaken
    intro x hit
    exact Or.inl (data.inSpan_sub (by decide) hit)
  · have zero : remaining = 0 := Classical.not_not.mp nonzero
    subst remaining
    unfold pvApplyWithdrawReceipt at run
    simp only [beq_self_eq_true, ite_true] at run
    obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
    have effect := LeanSVM.CPI.zeroWords_exact receipt.dataPtr 0 (PvRecOff.size >>> 3) s z (by
      have bound := data.2
      change receipt.dataPtr.toNat + 0 + 19 * 8 < 2 ^ 64
      change receipt.dataPtr.toNat + 152 < 2 ^ 64 at bound
      omega) zeroRun
    have zeroFrame : MemStackOr s z (inSpan receipt.dataPtr PvRecOff.size) := by
      intro x outside
      apply effect.2.2 x
      have avoids : ¬ inSpan receipt.dataPtr PvRecOff.size x := fun hit => outside (Or.inr hit)
      change ¬ (receipt.dataPtr.toNat ≤ x.toNat ∧ x.toNat < receipt.dataPtr.toNat + 152) at avoids
      change x.toNat < receipt.dataPtr.toNat + 0 ∨ receipt.dataPtr.toNat + 0 + 19 * 8 ≤ x.toNat
      omega
    svm_symexec run
    svm_frame_close
theorem write64_linked (s : SvmState) (p value : UInt64) :
    (s.writeU64 p value).linkedCalleeProgs = s.linkedCalleeProgs := rfl
end Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit."

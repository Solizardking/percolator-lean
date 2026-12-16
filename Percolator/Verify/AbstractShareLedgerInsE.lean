import Percolator.Verify.AbstractShareLedgerInsD
namespace Percolator.Verify.AbstractShareLedgerIns
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
/-- Shared CPI frame for caller-owned slots and external-assignment receipt exclusion. -/
theorem ins_cpi_commit_frame_shared {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler) (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (notRec : ∀ j (info : CpiAccountInfo), b.nonDup j = true → AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 →
      info ∈ (call.inv u).infos → cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size → (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) :
    (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId → TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
    (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true → memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size → (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  have foreign : accKey s program ≠ progId := by
    have noSelf := env.noSelf u.mem (call.inv u) (CpiInvokeAuto.proposal call u) ok.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey s program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ progId at noSelf
    rwa [key] at noSelf
  refine ⟨fun j writable owned => ins_cpi_caller_owned_readback b j wire frame hi writable
      headers mapped programWindow foreign direct owned,
    fun j info nd member writable owned ownerPtr lamportsPtr dataPtr dataLen before =>
      notRec j info nd (fun x hx => (headers j nd x hx).trans (wire.above x (Nat.le_trans hi
        (Nat.le_trans (by decide) (Nat.le_trans (b.slot_info nd).1 hx.1)))).symm)
        member writable owned ownerPtr lamportsPtr dataPtr dataLen before⟩
/-- The deposit CPI frames caller-owned slots and excludes receipts on external assignments. -/
theorem ins_deposit_cpi_commit_frame {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler) (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9) (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 24)
    (mintNot82 : ∀ src mnt rest', resolveDefaultCpiInfos u.mem (call.inv u) = some (src :: mnt :: rest') →
      mnt.dataLen ≠ 82) : (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
      TxCommitFrame.SlotReadback b t j ∧ AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
    (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) info = true → memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
      info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size → (b.acct j).owner ≠ progId →
      ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) :=
  ins_cpi_commit_frame_shared b wire frame hi headers mapped programWindow direct env ok
    (fun j _ nd header member writable owned ownerPtr lamportsPtr dataPtr dataLen before =>
      ins_deposit_cpi_commit_assigned_not_receipt b j nd header env ok.run length opcode mintNot82
        member writable owned ownerPtr lamportsPtr dataPtr dataLen before)
end Percolator.Verify.AbstractShareLedgerIns
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerIns."

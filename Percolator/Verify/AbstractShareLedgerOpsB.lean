import Percolator.Verify.AbstractShareLedgerOpsA
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
/-- Cancellation writes only the queue and timer region of an authenticated receipt. -/
theorem ins_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleCancelWithdraw input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧ (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0) := by
  unfold InsuranceModule.handleCancelWithdraw at run
  svm_symexec run using [ins_clock]
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3, hreq_4, fun valid =>
    ⟨by svm_pres_close, by svm_pres_close⟩⟩
private theorem request_nav_readonly {kind : UInt8} {base : Ptr} {s t : SvmState} {v : UInt64}
    (run : InsuranceModule.requestNav kind base s = .ok v t) : t = s := by
  unfold InsuranceModule.requestNav at run
  split at run
  · svm_symexec run
    exact hpost
  · svm_symexec run
    exact hpost
private theorem request_nav_branch {β : Type} {cond : Bool} {kind : UInt8} {base : Ptr}
    {f : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (run : (if cond then InsuranceModule.requestNav kind base >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  cases cond
  · exact ⟨0, run⟩
  · obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨v, request_nav_readonly head ▸ tail⟩
/-- Requests write only the authenticated receipt queue, with a covered amount and positive delay. -/
theorem ins_request_effect {input : Ptr} {kind : UInt8} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleRequestWithdrawK kind input s = .ok () t) :
    ∃ (pool receipt owner market : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, market, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (receipt.dataPtr + InsRecOff.pool) = accKey s pool ∧
      s.readU64 (pool + ABI.accDataLenOffset) ≥ InsPoolOff.size ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧ 9 ≤ ix.len.toNat ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        (t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1)) := by
  unfold InsuranceModule.handleRequestWithdrawK at run
  svm_symexec run using [InsuranceModule.checkInsPool]
  obtain ⟨nav, run⟩ := request_nav_branch run
  have stackRoom : MathSpecs.StackRoom s 8 := ⟨by omega, stackHi⟩
  svm_symexec run using [ins_clock]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_1, hreq_6, hreq_7, hreq_8,
    hreq_9, hreq_4, UInt64.lt_iff_toNat_lt.mp hreq_12, UInt64.le_iff_toNat_le.mp hreq, fun valid => ?_⟩
  have same : t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (ix.ptr + 1) := by svm_pres_close
  exact ⟨by svm_pres_close, same ▸ UInt64.le_iff_toNat_le.mp hreq_15, same⟩
theorem strict_bundle_exists {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c metas signers ix) (n : Nat) (count : n ≤ (txAccSpecs c metas signers).length)
    (hNd : ∀ i : Fin n, ((txAccSpecs c metas signers)[i.val]'( Nat.lt_of_lt_of_le i.isLt count)).isDup = false) :
    ∃ b : TxSlotBundle c metas signers ix progId n, ∀ i, b.nonDup i = true :=
  ⟨{ hB := bounds, hLen := txAccSpecs_length c metas signers ▸ count, hNonDup := fun i _ => hNd i },
    fun _ => rfl⟩
theorem strict4_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool receipt owner market : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix) (parsed : Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (pool, receipt, owner, market, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) : ∃ b : TxSlotBundle c metas signers ix progId 4,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, rfl, nd0, nd1, nd2, nd3⟩ := valid.parseStrict4_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 4 count
    (fun i => match i with | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3)
  exact ⟨b, nd, rfl, rfl, rfl⟩
/-- Closing authenticates an empty receipt, stamps it closed, and transfers only lamports. -/
theorem ins_close_effect {input : Ptr} {s t : SvmState} (run : InsuranceModule.handleCloseReceipt input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      s.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 ∧
      (SpanValid receipt.dataPtr InsRecOff.size → SpanValid receipt 88 → SpanValid owner 88 →
        spansDisjoint receipt.dataPtr InsRecOff.size (owner + ABI.accLamportsOffset) 8 →
        spansDisjoint receipt.dataPtr InsRecOff.size (receipt + ABI.accLamportsOffset) 8 →
        MemStackOr s t (fun x => inSpan receipt.dataPtr InsRecOff.size x ∨
          inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) ∧
        t.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at run
  svm_symexec run
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_3, hreq_4, hreq_5, hreq_7,
    fun valid recSpan ownerSpan ownerDisj recDisj => ⟨by svm_pres_close, by svm_pres_close⟩⟩
theorem strict2_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {receipt owner : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr} (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (receipt, owner, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) : ∃ b : TxSlotBundle c metas signers ix progId 2,
      (∀ i, b.nonDup i = true) ∧ receipt = b.slotPtr 0 ∧ owner = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, rfl, nd0, nd1⟩ := valid.parseStrict2_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 2 count (fun i => match i with | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1)
  exact ⟨b, nd, rfl, rfl, rfl⟩
theorem ins_rec_unpack_slot {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) (nd : b.nonDup j = true)
    (writableGuard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr j.val) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (len : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size)
    (magic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (b.dataPtr j.val + InsRecOff.magic) = MAGIC_INS_RECPT) : ∃ a : ChainAcct,
      c.accts (b.key j) = some a ∧ a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧ SpanValid (b.dataPtr j.val) InsRecOff.size ∧
      b.acct j = a ∧ metaIsWritable metas (b.key j) = true := by
  have idEq : readPubkey b.sPre b.progIdPtr = progId := by
    simpa only [TxSlotBundle.sPre, TxSlotBundle.progIdPtr, TxSlotBundle.specs] using
      serializeTx_progId_eq c metas signers ix progId b.hB
  have own : accOwner b.sPre (b.slotPtr j.val) = progId :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr j.val)).symm.trans owned).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans idEq)
  have mag : b.sPre.readU32 (b.dataPtr j.val) = MAGIC_INS_RECPT := by
    simpa only [InsRecOff.magic, u64_add_0, TxSlotBundle.dataPtr] using
      (SlotFrameAuto.readCpi SvmState.readU32 b (b.dataPtr j.val + InsRecOff.magic)).symm.trans magic
  have lenPre : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size :=
    (SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr j.val + ABI.accDataLenOffset)).symm.trans len
  obtain ⟨a, old, ao, size, am, span⟩ := b.unpack_owned_magic_slot nd (by decide) own lenPre mag
  have wrPre : b.sPre.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← SlotFrameAuto.readCpi SvmState.readU8 b (b.slotPtr j.val + ABI.accIsWritableOffset) (hCpi := hCpi)]
    exact writableGuard
  have wr : metaIsWritable metas (b.key j) = true := (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp wrPre
  exact ⟨a, old, ao, size, am, span, AgaveAuto.acctOrEmpty_eq_of_lookup old, wr⟩
theorem cpi_stackRoom {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {k : Nat} (hk : k ≤ STACK_MEM_HI.toNat) :
    MathSpecs.StackRoom (serializeTxWithCpi c metas signers ix progId hCpi) k :=
  ⟨hk, Nat.le_refl _⟩
theorem within_slot_hdr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {i : Fin n} (nd : b.nonDup i = true) (off w : UInt64) (h : off.toNat + w.toNat ≤ 88) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val + off) w :=
  FrameAuto.slot_subspan nd (by
    unfold FrameAuto.slotSize
    omega)
theorem slot_pfx_span {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {i : Fin n} (nd : b.nonDup i = true) (w : UInt64) (h : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat) :
    SpanValid (b.slotPtr i.val) w :=
  FrameAuto.slot_spanValid (SlotFrameAuto.slotPrefix nd h) nd
private theorem insRec_field_disj {base o w : Ptr} (span : SpanValid base InsRecOff.size)
    (ho : o.toNat + w.toNat ≤ 88) :
    ∀ x, inSpan (base + o) w x → ¬ inSpan (base + InsRecOff.pendingWithdrawShares) 40 x :=
  fun _ hx => not_inSpan_of_spansDisjoint
    (FrameAuto.fields_disjoint span (Nat.le_trans ho (by decide)) (by decide)
      (Or.inl (by
        change o.toNat + w.toNat ≤ 88
        exact ho))).symm hx
theorem ins_pending_commit_core {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {t : SvmState} (nd : b.nonDup j = true)
    (writableGuard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr j.val) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (len : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size)
    (magic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (b.dataPtr j.val + InsRecOff.magic) = MAGIC_INS_RECPT) (frame : SpanValid (b.dataPtr j.val) InsRecOff.size →
      MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
        (inSpan (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) 40)) : ∃ (a a' : ChainAcct),
      c.accts (b.key j) = some a ∧ (commitTx c metas signers t).accts (b.key j) = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat =
        t.readU64 (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) ∧ byteArrayReadU64 a.data InsRecOff.shares.toNat =
        b.sPre.readU64 (b.dataPtr j.val + InsRecOff.shares) ∧ byteArrayReadPubkey a.data InsRecOff.pool.toNat =
        readPubkey b.sPre (b.dataPtr j.val + InsRecOff.pool) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) ∧
      (metas[j.val]?).map TxAccMeta.key = some (b.key j) ∧
      SpanValid (b.dataPtr j.val) InsRecOff.size := by
  obtain ⟨a, old, ao, size, am, span, _, writable⟩ := ins_rec_unpack_slot b j nd writableGuard owned len magic
  have hFrame := frame span
  have dataFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
      (b.inDirtyDataSlots [j.val]) := hFrame.weaken fun _ hx =>
    TypedSimpleWire.in_slot_dirty nd (by simp) old size (span.inSpan_sub (by decide) hx)
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, readKey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites
      (s0 := serializeTxWithCpi c metas signers ix progId hCpi) rfl dataFrame nd old writable
  have hJ := Nat.lt_of_lt_of_le j.isLt b.hLen
  have preKey := ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix progId b.hB
    (j := j.val) hJ (b.hNonDup j nd) old InsRecOff.pool (size ▸ by decide)
  have preShares := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := j.val) hJ (b.hNonDup j nd) old InsRecOff.shares (size ▸ by decide)
  refine ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, ?_, ?_, ?_,
    read64 _ (size ▸ by decide), preShares.symm, preKey.symm,
    AgaveAuto.accountFrame_of_avoid b.hB rfl dataFrame (AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      fun i hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))), ?_, span⟩
  · exact (read32 0 (size ▸ by decide)).trans
      ((hFrame.readU32_outside span (by decide) (insRec_field_disj span (by decide))).trans (magic.trans am.symm))
  · rw [readKey _ (size ▸ by decide), UInt64.ofNat_toNat,
      hFrame.readPubkey_outside span (by decide) (insRec_field_disj span (by decide))]
    exact (SlotFrameAuto.readCpi readPubkey b (b.dataPtr j.val + InsRecOff.pool) (hCpi := hCpi)).trans preKey
  · rw [read64 _ (size ▸ by decide), UInt64.ofNat_toNat,
      hFrame.readU64_outside span (by decide) (insRec_field_disj span (by decide))]
    exact (SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr j.val + InsRecOff.shares) (hCpi := hCpi)).trans preShares
  · simp only [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem hJ, Option.map_some]
/-- The chain-level effect of a successful cancellation, including accounts absent from the metas. -/
theorem ins_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) : ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0 ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[0]?).map TxAccMeta.key = some rec := by
  have room := cpi_stackRoom (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := progId) (hCpi := hCpi) (k := 41) (by decide)
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, effect⟩ :=
    ins_cancel_effect room.1 room.2 run
  obtain ⟨b, nd, rfl, _, rfl⟩ := strict2_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq, _, _,
      accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 0 (nd 0) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  exact ⟨b.key 0, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq,
    pendEq.trans (effect span).2, accFrame, metaKey⟩
theorem slot_delay {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 4) (nd : b.nonDup 0 = true)
    (poolLen : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size)
    (delay : 0 < (b.sPre.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat) :
    0 < insDelayOf c (b.key 0) := by
  have lenEq := (b.slot_info nd).2.2.2.2.2.2.1
  simp only [Fin.val_zero] at lenEq
  have lenBound := b.hB.2.1 (b.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen))
  change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at lenBound
  have natLen := UInt64.le_iff_toNat_le.mp poolLen
  rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  have old : c.accts (b.key 0) = some (b.acct 0) := SlotFrameAuto.present_of_data_size_pos
    (Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) natLen)
  have read := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen) (b.hNonDup 0 nd)
    old InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) natLen)
  change 0 < (byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat).toNat
  exact read ▸ delay
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."

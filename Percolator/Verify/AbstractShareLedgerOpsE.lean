import Percolator.Verify.AbstractShareLedgerOpsD
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
private theorem stackRoom_sub {s u : SvmState} {need k next : Nat}
    (room : MathSpecs.StackRoom s need) (hsp : u.stackSp = s.stackSp - UInt64.ofNat k)
    (hk : k ≤ need) (hnext : next + k ≤ need) : MathSpecs.StackRoom u next := by
  have hk64 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
    have := s.stackSp.toNat_lt
    have := room.1
    change k < 2 ^ 64
    omega)
  have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := UInt64.ofNat k)
    (Nat.le_trans (by
      rw [hk64]
      exact hk) room.1)
  unfold MathSpecs.StackRoom at room ⊢
  rw [hsp, sub, hk64]
  exact ⟨by omega, Nat.le_trans (Nat.sub_le _ _) room.2⟩
private theorem ins_init_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleInitPool input s = .ok () t) :
    ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      ∃ (delay : UInt64) (kind : UInt8) (top allocated assigned : SvmState),
        (if s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10) then
          CPI.systemTransfer system payer pool
            (s.readU64 (ix.ptr + 10) - s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () top
        else top = s) ∧
        InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
        InsuranceModule.systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧
        ins_fill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
          (s.readU64 (ix.ptr + 2)) delay (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  obtain ⟨delay, run⟩ := optional_u64 run
  obtain ⟨kind, run⟩ := optional_u8 run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg,
    hreq_10, delay, kind, ?_⟩
  split at run
  · rename_i hc
    obtain ⟨⟨⟩, top, transfer, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨top, allocated, assigned, by simpa only [hc, ite_true] using transfer, allocate, assign, fill⟩
  · rename_i hc
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨s, allocated, assigned, by simp only [hc, ite_false], allocate, assign, fill⟩
theorem ins_init_commit_effect {progId trackedPool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧
      (¬ InsRecBound progId trackedPool (commitTx c metas signers t) fresh) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = fresh) := by
  obtain ⟨pool, payer, market, dex, mint, core, system, slice, pid, parsed, writableGuard, sysId, empty,
    delay, kind, top, allocated, assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict7_bundle bounds parsed
  have room : MathSpecs.StackRoom (serializeTxWithCpi c metas signers ix progId hCpi) 848 := cpi_stackRoom (by decide)
  have header (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := slot_pfx_span b (nd i) 88 (by decide)
  have poolMem : SpanValid (b.slotPtr 0) 256 := slot_pfx_span b (nd 0) 256 (by decide)
  have dSz : (168 : UInt64).toNat ≤ (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat := by
    change 168 ≤ _ + 10240
    omega
  have wDat0 := FrameAuto.slot_data_span (b := b) (i := 0) (nd 0) dSz
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid wDat0 (nd 0)
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have inSlot {i : Fin 7} (p w : UInt64) (fit : FrameAuto.WithinSlot b i p w) {x : Ptr} (hx : inSpan p w x) :
      b.inDirtySlots [i.val] x :=
    ⟨i, List.mem_singleton.mpr rfl, nd i, Nat.le_trans fit.1 hx.1, Nat.lt_of_lt_of_le hx.2 fit.2⟩
  have to01 {x : Ptr} (hx : W x) : b.inDirtySlots [0, 1] x := by
    rcases hx with ⟨i, hi, hn, lo, lt⟩ | lam1
    · exact ⟨i, (List.mem_singleton.mp hi) ▸ (by decide : (0 : Nat) ∈ [0, 1]), hn, lo, lt⟩
    · have w1 := within_slot_hdr b (nd 1) ABI.accLamportsOffset 8 (by decide)
      exact ⟨1, by decide, nd 1, Nat.le_trans w1.1 lam1.1, Nat.lt_of_lt_of_le lam1.2 w1.2⟩
  have topEffect : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) top W ∧
      MathSpecs.StackRoom top 648 ∧ top.cpiHandler = hCpi := by
    split at topup
    · have hKey10 : accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 1) ≠
          accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0) := by
        rw [serializeTxWithCpi_accKey, serializeTxWithCpi_accKey]
        intro he
        exact b.key_ne (by decide : (1 : Fin 7) ≠ 0) (nd 1) (nd 0)
          ((b.slot_info (nd 1)).2.2.2.1.symm.trans (he.trans (b.slot_info (nd 0)).2.2.2.1))
      obtain ⟨stackEq, hc, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok policy rfl
        (Nat.le_trans (by decide) room.1) room.2 (b.slot_info (nd 6)).1 (Nat.le_of_lt (header 6).2)
        sysId (b.slot_info (nd 1)).1 (Nat.le_of_lt (header 1).2) (b.slot_info (nd 0)).1
        (Nat.le_of_lt (header 0).2)
        (FrameAuto.slots_disjoint (within_slot_hdr b (nd 1) ABI.accLamportsOffset 8 (by decide))
          (within_slot_hdr b (nd 0) ABI.accLamportsOffset 8 (by decide)) (by decide) (nd 1) (nd 0)) hKey10 topup
      exact ⟨fr.weaken fun _ h =>
        h.elim Or.inr fun h0 => Or.inl
          (inSlot (b.slotPtr 0 + ABI.accLamportsOffset) 8
            (within_slot_hdr b (nd 0) ABI.accLamportsOffset 8 (by decide)) h0),
        stackRoom_sub room stackEq (by decide) (by decide), hc⟩
    · subst top
      exact ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, rfl⟩
  obtain ⟨topW, topRoom, topHandler⟩ := topEffect
  have sysTop := (init_key_frame b nd (topW.weaken fun _ h => to01 h)).trans sysId
  obtain ⟨allocFrame, allocSp, allocHandler⟩ := ins_allocate_frame (topHandler ▸ policy)
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ poolMem (header 6) sysTop allocate
  have sAlloc := topW.trans_same (allocFrame.weaken fun _ hit =>
    Or.inl (hit.elim
      (inSlot (b.slotPtr 0 + ABI.accDataLenOffset) 8 (within_slot_hdr b (nd 0) ABI.accDataLenOffset 8 (by decide)))
      (inSlot (b.dataPtr 0) InsPoolOff.size wDat0)))
  have sysAllocated := (init_key_frame b nd (sAlloc.weaken fun _ h => to01 h)).trans sysId
  obtain ⟨assignFrame, _, _⟩ := ins_assign_frame ((allocHandler.trans topHandler) ▸ policy)
    (stackRoom_sub topRoom allocSp (by decide) (by decide)) (header 0) (header 6) sysAllocated assign
  obtain ⟨fillFrame, magic⟩ := ins_fill_frame poolData fill
  have allFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t W := (sAlloc.trans_same
    (assignFrame.weaken fun _ h => Or.inl (inSlot (b.slotPtr 0 + ABI.accOwnerOffset) 32
      (within_slot_hdr b (nd 0) ABI.accOwnerOffset 32 (by decide)) h))).trans_same
    (fillFrame.weaken fun _ h => Or.inl (inSlot (b.dataPtr 0) InsPoolOff.size wDat0 h))
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := [0])
      (dirty := fun k => k = b.key 0) fun i hi =>
        congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union (TypedSimpleWire.lamports_avoid b (nd 1))
  have wrPre : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← SlotFrameAuto.readCpi SvmState.readU8 b (b.slotPtr 0 + ABI.accIsWritableOffset) (hCpi := hCpi)]
    exact writableGuard
  have writable : metaIsWritable metas (b.key 0) = true := (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp wrPre
  have initialSize : (b.acct 0).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have sizeBound := bounds.2.1 (b.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at sizeBound
    have natLen := congrArg UInt64.toNat
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr 0 + ABI.accDataLenOffset)).symm.trans empty)
    rwa [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  refine ⟨b.key 0, initialSize, ?_, AgaveAuto.accountFrame_of_avoid bounds rfl allFrame avoid⟩
  rintro ⟨a, post, _, size, receiptMagic, _⟩
  have read := commitTx_slot_readU32 c metas signers t
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl (b.hNonDup 0 (nd 0)) writable post
    0 (size ▸ by decide) (by
      change (b.dataPtr 0).toNat + a.data.size < 2 ^ 64
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : insReceiptLayout.size ≤
        InsPoolOff.size.toNat) _) poolData.2)
  have poolMagic : byteArrayReadU32 a.data 0 = MAGIC_INS_POOL := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using read.trans magic
  exact (by decide : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT) (poolMagic ▸ receiptMagic)
/-- Initializing an empty account frames every pre-existing live pool and receipt. -/
theorem ins_init_ledger {progId pool fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (empty : (c.acctOrEmpty fresh).data.size = 0) (noReceipt : ¬ InsRecBound progId pool c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead c' := by
  have notReceipt : ¬ InsRecBound progId pool c fresh := fun ⟨a, old, _, size, _, _⟩ => by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
    exact (by decide : InsRecOff.size.toNat ≠ 0) empty
  have different : pool ≠ fresh := fun eq => by
    obtain ⟨pa, hpa, _, ps, _⟩ := inv.poolLive
    rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup hpa] at empty
    change pa.data.size = 168 at ps
    omega
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k :=
    if eq : k = fresh then eq ▸ iff_of_false noReceipt notReceipt
    else clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  refine insLedger_of_frame inv frame different
    ⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
      fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩
    (fun _ hk => hk)
    (sumMap_congr fun k hk => ins_shares_eq_clean inv frame hk (fun h => notReceipt (h ▸ inv.receipts.sound k hk)))
    (fun hf => False.elim (notReceipt (inv.receipts.sound _ hf)))
    (fun hf _ => False.elim (notReceipt (inv.receipts.sound _ hf)))
theorem ins_dispatch_peel {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (run : InsuranceModule.dispatch input s = .ok () t) :
    (if s.readU8 ix.ptr == 0 then InsuranceModule.handleInitPool input
     else if s.readU8 ix.ptr == 1 then InsuranceModule.handleDeposit input
     else if s.readU8 ix.ptr == 2 then InsuranceModule.handleWithdraw input
     else if s.readU8 ix.ptr == 3 then InsuranceModule.handleCloseReceipt input
     else if s.readU8 ix.ptr == 4 then InsuranceModule.handleRequestWithdraw input
     else if s.readU8 ix.ptr == 5 then InsuranceModule.handleCancelWithdraw input
     else SolanaM.fail PErr.invalidInstruction) s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0] using tail
theorem ins_compiled_op_elim {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {op : UInt8} {handler : Ptr → SolanaM Unit} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op)
    (dispatchRun : ∀ {n first slice pid s t},
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, slice, pid) s →
      s.readU8 slice.ptr = op → InsuranceModule.dispatch ACC_MEM_LO s = .ok () t → handler ACC_MEM_LO s = .ok () t)
    {P : Chain → Prop} (hErr : P c)
    (hOk : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      P (commitTx c metas signers t)) :
    P (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact hErr
  | ok result t =>
    cases result
    exact hOk t (dispatchRun parsed read run)
/-- Successful dispatch of opcode 0 reaches exactly the initialization handler. -/
theorem ins_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleInitPool input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run
/-- Op 0 leaves every existing pool ledger intact, with the same keys and exact dead shares. -/
theorem ins_compiled_init_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_init_run p op r) inv
    fun _ selected =>
      let ⟨_, empty, noReceipt, frame⟩ := ins_init_commit_effect (trackedPool := pool) bounds policy selected
      ins_init_ledger empty noReceipt frame inv
theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (zero : f k = 0) : ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a tail ih =>
    by_cases eq : a = k
    · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, zero, Nat.zero_add, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr eq, ite_true, List.map_cons, List.sum_cons, ih]
/-- Closing a zero-share receipt removes exactly that key and keeps the exact dead-share amount. -/
theorem ins_close_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT) (zero : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0)
    (closed : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool (keys.filter (fun x => x != rec)) dead c' ∧
      (byteArrayReadPubkey a.data InsRecOff.pool.toNat ≠ pool → keys.filter (fun x => x != rec) = keys) := by
  have different := inv.poolLive.ne_receipt ⟨a, old, owner, size, magic, rfl⟩
  have retired : ¬ InsRecBound progId pool c' rec := fun ⟨b, hb, _, _, m, _⟩ => by
    cases Option.some.inj (post.symm.trans hb)
    exact (by decide : MAGIC_CLOSED ≠ MAGIC_INS_RECPT) (closed ▸ m)
  have shares (k : Pubkey) (member : k ∈ keys.filter (fun x => x != rec)) :
      insSharesOf c' k = insSharesOf c k :=
    let ⟨mem, neq⟩ := List.mem_filter.mp member
    ins_shares_eq_clean inv frame mem (bne_iff_ne.mp neq)
  have zeroShares : insSharesOf c rec = 0 := by
    simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero, UInt64.reduceToNat]
  refine ⟨insLedger_of_frame inv frame different
    (inv.receipts.close retired (fun k clean => clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame clean))
    (fun _ hk => (List.mem_filter.mp hk).1) ((sumMap_congr shares).trans (sumMap_filter_zero zeroShares))
    (fun hr => absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hr).2))
    (fun hr _ => absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hr).2)), fun otherPool =>
      List.filter_eq_self.mpr fun k member => bne_iff_ne.mpr fun eq => by
        obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec (eq ▸ member)
        cases Option.some.inj (old.symm.trans hb)
        exact otherPool binding⟩
/-- Successful dispatch of opcode 3 reaches exactly the close handler. -/
theorem ins_dispatch_close_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 3) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCloseReceipt input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."

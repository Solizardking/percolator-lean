import Percolator.Verify.AbstractShareLedgerOpsB
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
/-- The chain-level effect of a successful request, including accounts absent from the metas. -/
theorem ins_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) : ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
        (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat ∧
      0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[1]?).map TxAccMeta.key = some rec ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = byteArrayReadU64 ix 1 := by
  have room := cpi_stackRoom (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := progId) (hCpi := hCpi) (k := 49) (by decide)
  obtain ⟨pool, receipt, owner, market, slice, pid, parsed, writableGuard, owned, len, magic,
    binding, poolLen, delay, ixLength, effect⟩ :=
    ins_request_effect room.1 room.2 run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict4_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq,
      preShares, preKey, accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 1 (nd 1) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  obtain ⟨_, pending, exactPending⟩ := effect span
  have delayChain : 0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) := by
    rw [preKey, show readPubkey b.sPre (b.dataPtr (1 : Fin 4).val + InsRecOff.pool) = b.key 0 from
      (SlotFrameAuto.readCpi readPubkey b (b.dataPtr 1 + InsRecOff.pool)).symm.trans
        (binding.trans (SlotFrameAuto.keyAt b 0 (nd 0)))]
    exact slot_delay b (nd 0)
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr 0 + ABI.accDataLenOffset)) ▸ poolLen)
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)) ▸ delay)
  refine ⟨b.key 1, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, ?_,
    delayChain, accFrame, metaKey, ?_⟩
  · rw [pendEq, preShares]
    simp only [TxSlotBundle.dataPtr, Fin.val_one]
    rw [← SlotFrameAuto.readCpi SvmState.readU64 b
      (AccountView.dataPtr (b.slotPtr 1) + InsRecOff.shares) (hCpi := hCpi)]
    exact pending
  · rw [pendEq]
    change t.readU64 (AccountView.dataPtr (b.slotPtr 1) + InsRecOff.pendingWithdrawShares) = _
    rw [exactPending]
    obtain ⟨_, _, _, _, _, _, sliceEq, _⟩ :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseStrict4_ok parsed
    rw [sliceEq] at ixLength ⊢
    change 9 ≤ (UInt64.ofNat ix.size).toNat at ixLength
    rw [UInt64.toNat_ofNat'] at ixLength
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) (Nat.le_trans ixLength (Nat.mod_le _ _))
/-- Successful close commits a retired receipt and frames every other account's owner and data. -/
theorem ins_close_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (run : InsuranceModule.handleCloseReceipt ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) : ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 ∧ byteArrayReadU32 a'.data 0 = MAGIC_CLOSED ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) := by
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, zero, effect⟩ := ins_close_effect run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict2_bundle bounds parsed
  obtain ⟨a, old, ao, size, am, span, acct, writable⟩ := ins_rec_unpack_slot b 0 (nd 0) writableGuard owned len magic
  have recSpan : SpanValid (b.slotPtr 0) 256 := slot_pfx_span b (nd 0) 256 (by decide)
  have recHdr : SpanValid (b.slotPtr 0) 88 := recSpan.mono (by decide)
  have ownerSpan : SpanValid (b.slotPtr 1) 88 := slot_pfx_span b (nd 1) 88 (by decide)
  have nd0 := nd 0
  have nd1 := nd 1
  have ownerDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 1 + ABI.accLamportsOffset) 8 :=
    FrameAuto.slots_disjoint (i := 0) (j := 1) (FrameAuto.slot_data_span (b := b) (i := 0) nd0 (by
      rw [acct, size]
      exact Nat.le_add_right _ _)) (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1
  have recDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 0 + ABI.accLamportsOffset) 8 := by
    have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) nd0)
    have lam := (recHdr.field_noWrap (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 88)).1
    exact Or.inr (by
      change _ ≤ (AccountView.dataPtr (b.slotPtr 0)).toNat
      rw [lam, pd]
      change (b.slotPtr 0).toNat + 72 + 8 ≤ (b.slotPtr 0).toNat + 88
      omega)
  obtain ⟨frame, closed⟩ := effect span recHdr ownerSpan ownerDisj recDisj
  let W := fun x => b.inDirtyDataSlots [0] x ∨
    inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x
  have full : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t W :=
    frame.weaken fun _ hit =>
      hit.elim (fun h => Or.inl (TypedSimpleWire.in_slot_dirty (nd 0) (by simp) old size h)) Or.inr
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [0])
      (dirty := fun k => k = b.key 0) fun i hi =>
        congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union
      ((TypedSimpleWire.lamports_avoid b (nd 1)).union (TypedSimpleWire.lamports_avoid b (nd 0)))
  have recHdr256 : SpanValid (b.slotPtr 0) 256 := recSpan
  have sz136 : InsRecOff.size = 136 := by decide
  have keepSub (p w : UInt64) (fit : FrameAuto.WithinSlot b 0 p w)
      (noData : spansDisjoint p w (b.dataPtr 0) 136)
      (noLam1 : spansDisjoint p w (b.slotPtr 1 + ABI.accLamportsOffset) 8)
      (noLam0 : spansDisjoint p w (b.slotPtr 0 + ABI.accLamportsOffset) 8)
      (x : Ptr) (hx : inSpanNat p w.toNat x) : t.mem x = b.sPre.mem x := by
    have lo0 := (b.slot_info nd0).1
    have stk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hx' : inSpan p w x := hx
    have hMem : t.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x := by
      apply frame x
      rintro (stack | d | l1 | l0)
      · have := fit.1
        have := hx.1
        omega
      · exact not_inSpan_of_spansDisjoint noData (sz136 ▸ d) hx'
      · exact not_inSpan_of_spansDisjoint noLam1 l1 hx'
      · exact not_inSpan_of_spansDisjoint noLam0 l0 hx'
    exact hMem.trans (SlotFrameAuto.readCpi (fun s q => s.mem q) b x)
  have keepOwn : ∀ x, inSpanNat (b.slotPtr 0 + ABI.accOwnerOffset) 32 x → t.mem x = b.sPre.mem x :=
    keepSub (b.slotPtr 0 + ABI.accOwnerOffset) 32 (within_slot_hdr b nd0 ABI.accOwnerOffset 32 (by decide))
      (FrameAuto.fields_disjoint recHdr256 (o₁ := ABI.accOwnerOffset) (w₁ := 32) (o₂ := 88) (w₂ := 136)
        (by decide) (by decide) (Or.inl (by decide)))
      (FrameAuto.slots_disjoint (within_slot_hdr b nd0 ABI.accOwnerOffset 32 (by decide))
        (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1)
      (FrameAuto.fields_disjoint recHdr (o₁ := ABI.accOwnerOffset) (w₁ := 32)
        (o₂ := ABI.accLamportsOffset) (w₂ := 8) (by decide) (by decide) (Or.inl (by decide)))
  have keepLen : ∀ x, inSpanNat (b.slotPtr 0 + ABI.accDataLenOffset) 8 x → t.mem x = b.sPre.mem x :=
    keepSub (b.slotPtr 0 + ABI.accDataLenOffset) 8 (within_slot_hdr b nd0 ABI.accDataLenOffset 8 (by decide))
      (FrameAuto.fields_disjoint recHdr256 (o₁ := ABI.accDataLenOffset) (w₁ := 8) (o₂ := 88) (w₂ := 136)
        (by decide) (by decide) (Or.inl (by decide)))
      (FrameAuto.slots_disjoint (within_slot_hdr b nd0 ABI.accDataLenOffset 8 (by decide))
        (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1)
      (FrameAuto.fields_disjoint recHdr (o₁ := ABI.accDataLenOffset) (w₁ := 8)
        (o₂ := ABI.accLamportsOffset) (w₂ := 8) (by decide) (by decide) (Or.inr (by decide)))
  obtain ⟨a', post, _, _, _, _, _, read32, _⟩ := b.commitTx_dirty_readback t nd0 old writable keepOwn keepLen
  have fit : InsRecOff.shares.toNat + 8 ≤ a.data.size := size ▸ by decide
  have before := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId bounds
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) (b.hNonDup 0 nd0) old InsRecOff.shares fit
  have empty : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 :=
    before.symm.trans ((SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr 0 + InsRecOff.shares)).symm.trans zero)
  have accFrame := AgaveAuto.accountFrame_of_avoid bounds rfl full avoid
  refine ⟨b.key 0, a, a', old, post, ao, size, am, empty, ?_, accFrame⟩
  simpa only [Fin.val_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsRecOff.magic] using
    (read32 0 (size ▸ by decide)).trans closed
theorem receipt_bound_frame {layout : ReceiptLayout} {progId pool k : Pubkey} {c post : Chain} (pos : 0 < layout.size)
    (present : ∀ a, c.accts k = some a → ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    isLiveReceiptFor layout progId pool post k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      omega
    | some a =>
      obtain ⟨d, hd, owner, data⟩ := present a old
      cases Option.some.inj (hb.symm.trans hd)
      exact ⟨a, old, owner ▸ bo, data ▸ bs, data ▸ bm, data ▸ bv⟩
  · rintro ⟨a, ha, ao, az, am, av⟩
    obtain ⟨b, hb, bo, bd⟩ := present a ha
    exact ⟨b, hb, bo.trans ao, bd ▸ az, bd ▸ am, bd ▸ av⟩
theorem clean_receipt_iff {layout : ReceiptLayout} {progId pool rec k : Pubkey} {c c' : Chain}
    (sizePositive : 0 < layout.size)
    (frame : AgaveAuto.AccountFrame c c' (fun key => key = rec)) (clean : k ≠ rec) :
    isLiveReceiptFor layout progId pool c' k ↔ isLiveReceiptFor layout progId pool c k :=
  receipt_bound_frame sizePositive
    (fun a old =>
      let ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      ⟨b, hb, ho, hd⟩)
    (fun old b hb => (frame.absent k clean old b hb).2)
theorem ins_shares_eq_clean {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    {k : Pubkey} (hk : k ∈ keys) (clean : k ≠ rec) : insSharesOf c' k = insSharesOf c k :=
  let ⟨b, hb, _⟩ := inv.receipts.sound k hk
  let ⟨_, hd, _, eq, _⟩ := frame.present k b clean hb
  congrArg (fun d => (byteArrayReadU64 d InsRecOff.shares.toNat).toNat)
    (OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hb hd eq)
theorem insLedger_of_frame {progId pool rec : Pubkey} {c c' : Chain} {keys keys' : List Pubkey} {dead : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (different : pool ≠ rec) (hRecs : ReceiptEnumeration insReceiptLayout progId pool keys' c')
    (hSub : ∀ k ∈ keys', k ∈ keys) (hSum : insSharesSum c' keys' = insSharesSum c keys)
    (hPendRec : rec ∈ keys' → insPendingOf c' rec ≤ insSharesOf c' rec)
    (hDelayRec : rec ∈ keys' → insPendingOf c' rec ≠ 0 → insDelayOf c pool ≠ 0) :
    InsShareLedgerInv progId pool keys' dead c' := by
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.poolLive
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present pool pa different hpa
  have poolData : (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data :=
    OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hpa hpb pbd
  have total : insTotalShares c' pool = insTotalShares c pool :=
    congrArg (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) poolData
  have delay : insDelayOf c' pool = insDelayOf c pool :=
    congrArg (fun d => (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData
  have cleanPend (k : Pubkey) (hk : k ∈ keys') (clean : k ≠ rec) :
      insPendingOf c' k = insPendingOf c k := by
    obtain ⟨b, hb, _⟩ := inv.receipts.sound k (hSub k hk)
    obtain ⟨d, hd, _, eq, _⟩ := frame.present k b clean hb
    exact congrArg (fun x => (byteArrayReadU64 x InsRecOff.pendingWithdrawShares.toNat).toNat)
      (OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hb hd eq)
  refine ⟨hRecs, ⟨pb, hpb⟩, (AgaveAuto.acctOrEmpty_eq_of_lookup hpb).symm ▸ pbo.trans po,
    ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩, total ▸ hSum ▸ inv.totalShares_eq, total ▸ inv.phase,
    fun k hk => if eq : k = rec then eq ▸ hPendRec (eq ▸ hk) else
      (cleanPend k hk eq).symm ▸ (ins_shares_eq_clean inv frame (hSub k hk) eq).symm ▸ inv.pending_le k (hSub k hk),
    fun k hk hn => delay.symm ▸ if eq : k = rec then hDelayRec (eq ▸ hk) (eq ▸ hn) else
      inv.pending_delay k (hSub k hk) ((cleanPend k hk eq) ▸ hn)⟩
/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_queue_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat)
    (delayPositive : rec ∈ keys → insPendingOf c' rec ≠ 0 → insDelayOf c pool ≠ 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have different := inv.poolLive.ne_receipt ⟨a, old, owner, size, magic, rfl⟩
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = rec
    · subst k
      refine ⟨?_, ?_⟩
      · rintro ⟨b, hb, _, _, _, binding⟩
        cases Option.some.inj (post.symm.trans hb)
        exact ⟨a, old, owner, size, magic, bindingEq.symm.trans binding⟩
      · rintro ⟨b, hb, _, _, _, binding⟩
        cases Option.some.inj (old.symm.trans hb)
        exact ⟨a', post, ownerEq.trans owner, sizeEq.trans size, magicEq.trans magic, bindingEq.trans binding⟩
    · exact clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  have shares (k : Pubkey) (hk : k ∈ keys) : insSharesOf c' k = insSharesOf c k := by
    by_cases eq : k = rec
    · subst k
      simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, sharesEq]
    · exact ins_shares_eq_clean inv frame hk eq
  refine insLedger_of_frame inv frame different
    ⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
      fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩
    (fun _ hk => hk) (sumMap_congr shares) (fun _ => by
      simpa only [insPendingOf, insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
        AgaveAuto.acctOrEmpty_eq_of_lookup post, sharesEq] using pending)
    delayPositive
/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_cancel_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead c' :=
  ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq
    (pending ▸ Nat.zero_le _) (fun _ nonzero => absurd (by
      simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending]
      rfl) nonzero) frame inv
theorem ins_seed_frame {s t : SvmState} {buf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64}
    (valid : buf.toNat + 176 ≤ 2 ^ 64)
    (run : InsuranceModule.writeInsPoolPdaSeedsD buf mk cd dl bump tag s = .ok () t) :
    memEqOutside t.mem s.mem (inSpanNat buf 176) ∧ MathSpecs.StackStep s t 0 ∧ t.cpiHandler = s.cpiHandler := by
  unfold InsuranceModule.writeInsPoolPdaSeedsD InsuranceModule.writeInsPoolPdaSeeds
    InsuranceModule.writeInsPoolPdaSeeds5 at run
  svm_symexec +split run
  all_goals
    refine ⟨by svm_pres_close, hstack, ?_⟩
    first
    | solve
      | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
        rfl
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      rfl
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."

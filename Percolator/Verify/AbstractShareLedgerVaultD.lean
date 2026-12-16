import Percolator.Verify.AbstractShareLedgerVaultC
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
/-- Requests change only the vault queue aggregate and the covered receipt queue and timers. -/
theorem vault_request_effect {input : Ptr} {s t : SvmState}
    (room : 272 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner pfl perc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, pid) s ∧ AccountView.nextCursor vault s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ AccountView.nextCursor owner s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok perc s ∧ 5 ≤ n.toNat ∧
      (∀ a ∈ [vault, receipt, owner, pfl, perc], s.readU8 a = ABI.nonDupMarker) ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧ s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧ s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (AccountView.dataPtr receipt + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid (AccountView.dataPtr receipt) PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size (AccountView.dataPtr receipt) PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat → s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) 64 x) ∧
        (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).toNat ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat) := by
  unfold handleRequestWithdrawVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, vault_clock]
  have clockLo := hstack.1
  have clockHi := hstack.2
  obtain ⟨mktStart, run⟩ := vault_cursor_choice run
  svm_symexec run using [vault_nav_step]
  have navLo := hstack.1
  have navHi := hstack.2
  obtain ⟨capPayout, before, capFrame, capStack, run⟩ := vault_cap_choice (by omega) run
  svm_symexec run using [accruePvReceipt]
  all_goals
    refine ⟨n, vault, receipt, owner, vaultPfl, percProg, ix, progId, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq.1,
      mem5 (fun a => s.readU8 a = ABI.nonDupMarker) hreq_1 hreq_2 hreq_3 hreq_4 hreq_5,
      hreq_7, hreq_8, hreq_9, hreq_10, hreq_12, hreq_13, hreq_14, hreq_15, fun _ _ _ _ => ?_⟩
    have writable : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 := by
      suffices eq : _ = s.readU8 (vault + ABI.accIsWritableOffset) from eq ▸ hreq_19
      svm_pres_close
    have pending : t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
        s.readU64 (ix.ptr + 1) := by svm_pres_close
    have stored : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
        before.readU64 (vault.dataPtr + PvOff.totalPendingShares) + s.readU64 (ix.ptr + 1) := by
      svm_pres_close
    have beforeEq : before.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
        s.readU64 (vault.dataPtr + PvOff.totalPendingShares) := by svm_pres_close
    refine ⟨writable, by svm_pres_close, pending ▸ UInt64.le_iff_toNat_le.mp hreq_17.1.1.2, by
      rw [stored, u64_add_toNat_noWrap hadd_1, beforeEq, pending, hreq_18]
      simp only [UInt64.toNat_zero, Nat.add_zero]⟩
def CursorChain (s : SvmState) : List AccountView → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => AccountView.nextCursor a s = .ok b s ∧ CursorChain s (b :: rest)
private theorem cursorChain_at {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {len : UInt64} (valid : ValidSerializedInput s input specs len) : ∀ {views : List AccountView} {i : Nat},
      views ≠ [] → i + views.length ≤ specs.length → views.head? = some (accPtr input specs i) → CursorChain s views →
      ∀ (j : Nat) (hj : j < views.length), views[j]'hj = accPtr input specs (i + j)
  | [], _, hne, _, _, _ => (hne rfl).elim
  | [_], _, _, _, hhd, _ => fun j hj => by
    cases j with
    | zero => exact Option.some.inj hhd
    | succ => simp at hj
  | a :: b :: rest, i, _, hlen, hhd, ⟨hnext, htail⟩ => fun j hj => by
    cases j with
    | zero => exact Option.some.inj hhd
    | succ j' =>
      rw [Option.some.inj hhd, valid.nextCursor_at (by omega)] at hnext
      cases hnext
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j'] using
        cursorChain_at valid (i := i + 1) (by simp) (by simp only [List.length_cons] at hlen ⊢
                                                        omega)
          rfl htail j' (by simp only [List.length_cons] at hj ⊢
                           omega)
theorem bundle_of_cursors {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {a0 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (views : List AccountView) (ne : views ≠ []) (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (n, a0, slice, pid) (serializeTxWithCpi c metas signers ix progId hCpi)) (head : views.head? = some a0)
    (chain : CursorChain (serializeTxWithCpi c metas signers ix progId hCpi) views) (count : views.length ≤ n.toNat)
    (markers : ∀ a ∈ views, (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas signers ix progId views.length,
      (∀ i, b.nonDup i = true) ∧ (∀ (i : Fin views.length), views[i.val] = b.slotPtr i.val) ∧
      pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : views.length ≤ (txAccSpecs c metas signers).length := by
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
  have atSlot := cursorChain_at valid (i := 0) ne (by simpa only [Nat.zero_add] using length) head chain
  exact ⟨{
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := fun i _ => by
      apply nonDup_of_marker_on_validInput valid
      have slotEq : views[i.val] = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val := by
        simpa only [Nat.zero_add] using atSlot i.val i.isLt
      rw [← slotEq]
      exact markers _ (List.getElem_mem i.isLt) },
    fun _ => rfl,
    fun i => by simpa only [Nat.zero_add, TxSlotBundle.slotPtr, TxSlotBundle.specs] using atSlot i.val i.isLt,
    rfl⟩
/-- A serialized withdrawal request commits a covered queue change and the matching aggregate. -/
theorem vault_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (run : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    rwritable, vowned, vlen, vmagic, rowned, rlen, rmagic, binding, effect⟩ :=
    vault_request_effect (by change 272 ≤ STACK_MEM_HI.toNat
                             decide) (Nat.le_refl _) run
  obtain ⟨b, nd, slots, pidEq⟩ := bundle_of_cursors [vault, receipt, owner, pfl, perc] (by simp)
    bounds parsed rfl ⟨c1, c2, c3, c4, trivial⟩ count markers
  have h0 : vault = b.slotPtr 0 := slots 0
  have h1 : receipt = b.slotPtr 1 := slots 1
  rw [h0] at vowned vlen vmagic binding effect
  rw [h1] at rwritable rowned rlen rmagic binding effect
  rw [pidEq] at vowned rowned
  exact vault_queue_commit_of_bundle b nd rwritable vowned vlen vmagic rowned rlen rmagic binding effect
/-- Opcode 5 preserves the exact receipt enumeration and dead-share amount. -/
theorem vault_compiled_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_request_run fun _ run =>
    (Classical.choice (vault_request_commit_effect bounds run)).preserves inv
private theorem vault_default_one_byte_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (short : inv.dataLen = 1) : defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
      cases isSplTokenV1
      · rfl
      · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
        repeat' split
        all_goals rfl
    · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
/-- A successful one-byte callback is external to both canonical built-in programs. -/
theorem vault_one_byte_cpi_external {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation} (env : CpiAgaveStrict progId hCpi) (short : inv.dataLen = 1)
    (run : hCpi mem inv = (0, proposed)) :
    ¬ isSystemProgInv mem inv ∧ ¬ isSplTokenV1Inv mem inv := by
  have reject := vault_default_one_byte_rejects (mem := mem) short
  have impossible (canonical : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : False := by
    rw [env.policy.1 mem inv canonical, reject] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  exact ⟨fun system => impossible (Or.inr system), fun token => impossible (Or.inl token)⟩
/-- An owner frame and zero magic on new assignments preserve the exact vault ledger. -/
theorem vault_ledger_of_external_frame {progId vault : Pubkey} {c post : Chain} {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId → 0 < a.data.size →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ 0 < a.data.size) ∨ byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, az⟩ | zero
      · obtain ⟨d, hd, _, data⟩ := owned k a ha ao az
        cases Option.some.inj (hb.symm.trans hd)
        exact ⟨a, ha, ao, data ▸ bs, data ▸ bm, data ▸ bv⟩
      · exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) (zero ▸ bm))
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      obtain ⟨b, hb, bo, data⟩ := owned k a ha ao (size ▸ (by decide : 0 < PvRecOff.size.toNat))
      exact ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  obtain ⟨b, hb, bo, data⟩ := owned vault a ha ao (size ▸ (by decide : 0 < PvOff.size.toNat))
  refine vault_ledger_of_data_eq receipts ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic⟩
    (vault_dataEq ha hb data) (fun k hk => ?_) inv
  obtain ⟨r, hr, ro, rsize, _, _⟩ := inv.receipts.sound k hk
  obtain ⟨r', hr', _, rdata⟩ := owned k r hr ro (rsize ▸ (by decide : 0 < PvRecOff.size.toNat))
  exact vault_dataEq hr hr' rdata
/-- A single external writable key cannot alter old caller-owned ledger accounts. -/
theorem vault_ledger_of_external_slot {progId vault changed : Pubkey} {c post : Chain} {keys : List Pubkey} {dead : Nat}
    (frame : AgaveAuto.AccountFrame c post (fun k => k = changed))
    (foreign : (c.acctOrEmpty changed).owner ≠ progId) (assigned : ∀ a, post.accts changed = some a → a.owner = progId →
      byteArrayReadU32 a.data 0 = 0) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have zeroOfEmpty {d : ByteArray} (h : d.size = 0) : byteArrayReadU32 d 0 = 0 :=
    (ByteArray.size_eq_zero_iff.mp h).symm ▸ rfl
  refine vault_ledger_of_external_frame (fun k a old owner _ => ?_) (fun k b lookup owner => ?_) inv
  · obtain ⟨b, lookup, sameOwner, sameData, _⟩ := frame.present k a
      (fun eq => foreign ((eq ▸ AgaveAuto.acctOrEmpty_eq_of_lookup old) ▸ owner)) old
    exact ⟨b, lookup, sameOwner, sameData⟩
  · by_cases eq : k = changed
    · exact Or.inr (assigned b (eq ▸ lookup) owner)
    · cases old : c.accts k with
      | none => exact Or.inr (zeroOfEmpty (frame.absent k eq old b lookup).2)
      | some a =>
        obtain ⟨d, hd, sameOwner, sameData, _⟩ := frame.present k a eq old
        cases Option.some.inj (lookup.symm.trans hd)
        by_cases positive : 0 < a.data.size
        · exact Or.inl ⟨a, rfl, sameOwner.symm.trans owner, positive⟩
        · exact Or.inr (zeroOfEmpty (sameData.symm ▸ (by omega : a.data.size = 0)))
/-- Owned writable CPI fields read back the callback proposal, including reassigned owner bytes. -/
theorem vault_cpi_owned_header {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) = memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) :=
  cpi_owned_header_shared ok member writable owned ownerFit lengthFit
/-- One-byte external assignment remains zero after syscall writeback, even after growth. -/
theorem vault_one_byte_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) : byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have canonical := vault_one_byte_cpi_external env short ok.success
  exact external_cpi_assigned_zero_shared env ok canonical.2 canonical.1 member writable owned
    ownerFit lengthFit dataFit before after
/-- Commit a stack-only preamble and one external writable CPI account without changing the ledger. -/
theorem vault_one_byte_cpi_commit_frame {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler) (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (only : ∀ other ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) other = true → other = info)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have callFrame := cpi_preserves_other_slots b [j.val] run fun other mem wr => by
    obtain rfl := only other mem wr
    exact ⟨j, List.mem_cons_self, nd, scratch, ownerPtr, lamportsPtr, dataPtr, dataLen⟩
  have frame : MemStackOr b.sPre t (b.inDirtySlots [j.val]) :=
    (prep.trans callFrame.2.2.2.2.1).weaken (fun _ h => h.elim False.elim id)
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl frame (AgaveAuto.SlotsAvoid.of_dirtySlots fun i hi =>
      congrArg b.key (Fin.ext (by simpa only [List.mem_singleton] using hi)))
  have ok := CpiInvokeAuto.signedCall_of_run run
  have canonical := vault_one_byte_cpi_external env short ok.success
  exact vault_ledger_of_external_slot accounts foreign (fun a lookup owner =>
    external_cpi_commit_zero_shared b j env ok canonical.2 canonical.1 nd member writable owned
      ownerPtr lamportsPtr dataPtr dataLen
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) nd)
      foreign lookup owner) inv
open CpiInvokeAuto
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."

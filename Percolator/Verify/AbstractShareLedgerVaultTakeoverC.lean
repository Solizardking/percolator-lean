import Percolator.Verify.AbstractShareLedgerVaultTakeoverB
namespace Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
/-- Committing a counter-only frame preserves the complete vault share ledger. -/
theorem takeover_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {a : ChainAcct} {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (old : c.accts (b.key j) = some a) (size : a.data.size = PvOff.size.toNat)
    (writable : metaIsWritable metas (b.key j) = true)
    (frame : MemStackOr b.sPre t (inSpan (b.dataPtr j.val + PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have acct : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have span : SpanValid (b.dataPtr j.val) PvOff.size := by
    have span := (b.slot_spanValid nd).1
    rw [acct, size] at span
    exact span
  have dataFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [j.val]) := frame.weaken fun x hit => by
    have inside := span.inSpan_sub (by decide :
      PvOff.totalTakeoverFees.toNat + (16 : UInt64).toNat ≤ PvOff.size.toNat) hit
    refine ⟨j, List.mem_cons_self, nd, ?_⟩
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x
    rw [acct, size]
    exact ⟨inside.1, Nat.lt_trans inside.2 (by
      change (b.dataPtr j.val).toNat + 304 < (b.dataPtr j.val).toNat + (304 + 10240)
      omega)⟩
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl
      (dataFrame.weaken fun _ hit => b.inDirtyDataSlots_sub_inDirtySlots hit)
      (AgaveAuto.SlotsAvoid.of_dirtySlots fun i member =>
        congrArg b.key (Fin.ext (by simpa only [List.mem_singleton] using member)))
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame nd old writable
  have notRec {c0 : Chain} {acct0 : ChainAcct} (lk : c0.accts (b.key j) = some acct0)
      (sz0 : acct0.data.size = PvOff.size.toNat) : ¬ VaultRecBound progId vault c0 (b.key j) := by
    rintro ⟨r, lookup, _, rs, _, _⟩
    cases Option.some.inj (lk.symm.trans lookup)
    rw [sz0] at rs
    exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
  have notOld := notRec old size
  have receipts (k : Pubkey) :
      VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k := by
    by_cases eq : k = b.key j
    · exact eq ▸ iff_of_false (notRec post (sizeEq.trans size)) notOld
    · exact takeover_clean_receipt_iff accounts eq
  have keep := vault_takeover_counter_reads span frame
  have magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 := by
    have pre32 := ChainLiveness.serializeTx_slot_readU32_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old 0 (size ▸ by decide)
    rw [read32 0 (size ▸ by decide)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, UInt64.reduceToNat, PvOff.magic,
      TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using
      keep.1.trans pre32
  have wordEq (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat)
      (same : t.readU64 (b.dataPtr j.val + off) = b.sPre.readU64 (b.dataPtr j.val + off)) :
      byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat := by
    rw [read64 off.toNat (size ▸ fit), UInt64.ofNat_toNat, same]
    exact ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old off (size ▸ fit)
  have cleanData (k : Pubkey) (different : k ≠ b.key j) {a0 : ChainAcct} (lookup : c.accts k = some a0) :
      ((commitTx c metas signers t).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a1, lookup', _, dataEq, _⟩ := accounts.present k a0 different lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup lookup']
    exact dataEq
  have vaultWord (off : UInt64) (eq : byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat) :
      (byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty vault).data off.toNat).toNat =
        (byteArrayReadU64 (c.acctOrEmpty vault).data off.toNat).toNat := by
    by_cases same : vault = b.key j
    · subst vault
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, AgaveAuto.acctOrEmpty_eq_of_lookup old, eq]
    · obtain ⟨v0, hv0⟩ := inv.vaultPresent
      exact congrArg (fun d => (byteArrayReadU64 d off.toNat).toNat) (cleanData vault same hv0)
  have recWord (off : UInt64) (k : Pubkey) (member : k ∈ keys) :
      (byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty k).data off.toNat).toNat =
        (byteArrayReadU64 (c.acctOrEmpty k).data off.toNat).toNat := by
    obtain ⟨r, lookup, _⟩ := inv.receipts.sound k member
    exact congrArg (fun d => (byteArrayReadU64 d off.toNat).toNat)
      (cleanData k (fun eq => notOld (eq ▸ inv.receipts.sound k member)) lookup)
  have live : isLiveVault progId (commitTx c metas signers t) vault := by
    obtain ⟨v, lookup, vo, vs, vm⟩ := inv.vaultLive
    by_cases eq : vault = b.key j
    · subst vault
      obtain rfl := Option.some.inj (old.symm.trans lookup)
      exact ⟨a', post, ownerEq.trans vo, sizeEq.trans vs, magicEq.trans vm⟩
    · obtain ⟨v', lookup', ownerEq, dataEq, _⟩ := accounts.present vault v eq lookup
      exact ⟨v', lookup', ownerEq.trans vo, dataEq ▸ vs, dataEq ▸ vm⟩
  exact vault_ledger_of_fields receipts live
    (vaultWord PvOff.totalShares (wordEq PvOff.totalShares (by decide) keep.2.1))
    (vaultWord PvOff.totalPendingShares (wordEq PvOff.totalPendingShares (by decide) keep.2.2.2))
    (recWord PvRecOff.shares) (recWord PvRecOff.pendingWithdrawShares) inv
/-- Concrete marshaling binds every forwarded account to the immutable transaction layout. -/
theorem originalSlot_call_of_wire {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) (ok : SignedCpiCallSpec call u t)
    (direct : cpiModeOf u (call.inv u) = .direct) (bounded : CpiTxReallocBounded L u.cpiHandler) :
    OriginalSlotCall L call u t :=
  ⟨ok, direct, bounded, originalSlot_wire_bind wire slots⟩
theorem vault_trail_append {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView} {budget infoBase payOff : Ptr} {maxTotal n : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < maxTotal) (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat) (hP : payOff.toNat ≤ budget.toNat) (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + infoBase) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x :=
  vault_stage_append bg sc metas infos ne nv rfl rfl bound hM hI hP
    (fun a ha => by simpa only [List.mem_singleton.mp ha] using window)
    (bind_unit_ok rM rfl) (bind_unit_ok rI rfl)
/-- The readonly trail follows the original account cursors before any CPI writeback. -/
inductive TakeoverTrailPath (s : SvmState) : AccountView → List AccountView → Prop where
  | nil (cur) : TakeoverTrailPath s cur []
  | last (cur) (window : AccWindow cur) : TakeoverTrailPath s cur [cur]
  | step {cur next rest} (window : AccWindow cur)
      (cursor : AccountView.nextCursor cur s = .ok next s)
      (tail : TakeoverTrailPath s next (next :: rest)) :
      TakeoverTrailPath s cur (cur :: next :: rest)
/-- The immutable layout includes every nonduplicate transaction slot, including trailing markets. -/
def originalSlotLayoutOfBundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid (b.validInputWithCpi hCpi)
/-- A bounded suffix of a bundle supplies the exact original cursor path used by liquidation. -/
theorem takeover_bundle_trail_path {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    TakeoverTrailPath (b.sPreCpi hCpi) (b.slotPtr start) ((List.range' start count).map b.slotPtr) := by
  induction count generalizing start with
  | zero => exact .nil _
  | succ count ih =>
    have inside : start < n := by omega
    have nondup : b.nonDup ⟨start, inside⟩ = true :=
      nd ⟨start, inside⟩ (Nat.le_refl _) (by
        dsimp
        omega)
    have slot := b.slot_info (i := ⟨start, inside⟩) nondup
    dsimp only at slot
    have window : AccWindow (b.slotPtr start) :=
      ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) slot.1, by
        have := slot.2.1
        omega⟩
    cases count with
    | zero => exact .last _ window
    | succ count =>
      simp only [List.range'_succ, List.map_cons]
      have := b.hLen
      exact TakeoverTrailPath.step window (b.nextCursor_at_cpi hCpi (by omega))
        (ih (start + 1) (by omega) (fun j lo upper => nd j (by omega) (by omega)))
/-- Each trailing view refers to its nonduplicate slot in the same immutable layout. -/
theorem takeover_bundle_trail_slots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    ∀ a ∈ (List.range' start count).map b.slotPtr, ∃ j, a = (originalSlotLayoutOfBundle b hCpi).slotPtr j := by
  intro a member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  obtain ⟨offset, upper, eq⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] at eq
  have lower : start ≤ i := by omega
  have upper : i < start + count := by omega
  have inside : i < n := by omega
  have := b.hLen
  exact ⟨⟨⟨i, by
    rw [txAccSpecs_length]
    omega⟩, b.hNonDup ⟨i, inside⟩ (nd ⟨i, inside⟩ lower upper)⟩, rfl⟩
theorem vault_cursor_scratch {s v : SvmState} {buf cur next : Ptr}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (sc : CpiScratchFrame buf s.stackSp s v) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree := sc.agreeAccMem hi
  have byte : v.readU8 cur = s.readU8 cur := agree cur window.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hw := window.2
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hit => agree x (by
      unfold inSpan at hit
      omega)
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]
theorem trail_ptr_off {buf off idx : Ptr} {b nBase stride : Nat} (h : off = UInt64.ofNat (b + stride * nBase)) :
    buf + off + idx * UInt64.ofNat stride = buf + UInt64.ofNat (b + stride * (nBase + idx.toNat)) := by
  rw [h]
  simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, u64_add_assoc]
  rw [UInt64.mul_comm idx]
theorem trail_idx_lt (i count : Ptr) {maxTrail : Nat}
    (hcb : count.toNat ≤ maxTrail) (hm : maxTrail ≤ 16) (hlt : i.toNat < count.toNat) :
    i < 16 ∧ i < count ∧ (i + 1).toNat = i.toNat + 1 := by
  have h16 : (16 : Ptr).toNat = 16 := rfl
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr hlt,
    u64_add_ofNat_toNat_noWrap (k := 1) (by omega)⟩
theorem trail_step_unfold {cur mPtr iPtr i count : Ptr} {v w : SvmState} (ilt : i < 16) (more : i < count)
    (run : appendTrailReadonlyLoop cur mPtr iPtr i count v = .ok () w) : v.readU8 cur = ABI.nonDupMarker ∧
    ∃ z u, CPI.writeMeta (mPtr + i * 16) cur 0 0 v = .ok () z ∧ CPI.writeAccountInfo (iPtr + i * 56) cur z = .ok () u ∧
      (if i + 1 < count then
        (do let next ← AccountView.nextCursor cur
            appendTrailReadonlyLoop next mPtr iPtr (i + 1) count) u = .ok () w
       else w = u) := by
  rw [appendTrailReadonlyLoop] at run
  simp only [ilt, more, dite_true, ite_true] at run
  obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
  have ⟨marker, unchanged⟩ : v.readU8 cur = ABI.nonDupMarker ∧ z0 = v := by
    unfold PercolatorVault.requireNonDup at req
    svm_symexec req
    exact ⟨by assumption, by assumption⟩
  subst z0
  obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, u, ri, run⟩ := (bind_ok_iff ..).mp run
  refine ⟨marker, z, u, rm, ri, ?_⟩
  split
  · next h =>
    simp only [h, ite_true] at run
    exact run
  · next h =>
    simp only [h, ite_false] at run
    exact ((pure_ok_iff ..).mp run).2
theorem vault_trail_loop {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {budget infoBase mOff iOff payOff i count : UInt64} {nBase maxTrail : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = nBase + i.toNat) (nv : views.length = nBase + i.toNat)
    (hMax : maxTrail ≤ 16) (countBound : count.toNat ≤ maxTrail) (remaining : i.toNat + trail.length = count.toNat)
    (hMO : mOff = UInt64.ofNat (40 + 16 * nBase)) (hIO : iOff = UInt64.ofNat (infoBase.toNat + 56 * nBase))
    (hM : 40 + 16 * (nBase + maxTrail) ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * (nBase + maxTrail) ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat) (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + mOff) (buf + iOff) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + infoBase) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  induction path generalizing i entries views v with
  | nil cur =>
    have le : ¬ i < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by
      simp only [List.length_nil, Nat.add_zero] at remaining
      omega))
    rw [appendTrailReadonlyLoop] at run
    split at run
    all_goals
      try simp only [le, ite_false] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨by simpa only [List.map_nil, List.append_nil] using metas,
        by simpa only [List.append_nil] using infos, sc, fun _ _ => rfl⟩
  | last cur window =>
    simp only [List.length_singleton] at remaining
    obtain ⟨lt16, lt, inc⟩ := trail_idx_lt i count countBound hMax (by omega)
    have stop : ¬ i + 1 < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by
      rw [inc]
      omega))
    obtain ⟨_, z, u, rm, ri, tail⟩ := trail_step_unfold lt16 lt run
    simp only [stop, ite_false] at tail
    subst w
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl, trail_ptr_off hMO] at rm
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl, trail_ptr_off hIO] at ri
    exact vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
  | @step cur next rest window cursor path ih =>
    simp only [List.length_cons] at remaining
    obtain ⟨lt16, lt, inc⟩ := trail_idx_lt i count countBound hMax (by omega)
    have more : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by
      rw [inc]
      omega)
    obtain ⟨_, z, u, rm, ri, tail⟩ := trail_step_unfold lt16 lt run
    simp only [more, ite_true] at tail
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl, trail_ptr_off hMO] at rm
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl, trail_ptr_off hIO] at ri
    obtain ⟨mz, iz, scz, payZ⟩ := vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
    obtain ⟨next0, z2, nc, restRun⟩ := (bind_ok_iff ..).mp tail
    rw [vault_cursor_scratch bg.room.2 scz window cursor] at nc
    cases nc
    have result := ih scz mz iz (by simp [ne, inc, Nat.add_assoc]) (by simp [nv, inc, Nat.add_assoc])
      (by
        simp only [List.length_cons] at remaining ⊢
        omega) restRun
    simp only [List.map_cons, List.append_assoc, List.singleton_append] at result
    exact ⟨result.1, result.2.1, result.2.2.1, fun x hx => (result.2.2.2 x hx).trans (payZ x hx)⟩
end Percolator.Verify.AbstractShareLedgerVaultTakeover
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeover."

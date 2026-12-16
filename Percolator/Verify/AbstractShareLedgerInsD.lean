import Percolator.Verify.AbstractShareLedgerInsC
namespace Percolator.Verify.AbstractShareLedgerIns
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
/-- Before the Core call, only the deposit pool and receipt can have changed account data. -/
theorem ins_deposit_pre_slots_avoid {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) :=
  deposit_slots_avoid_of b poolCanonical receiptCanonical poolSize receiptSize _ (Or.inl rfl) (Or.inr rfl)
/-- Committing the pre-CPI writes frames every other account, including unparsed suffix accounts. -/
theorem ins_deposit_pre_commit_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 10} {initial written : SvmState}
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x)) : AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun k => k = b.key 0 ∨ k = b.key 1) := by
  exact AgaveAuto.accountFrame_of_avoid b.hB pre frame
    (ins_deposit_pre_slots_avoid b poolCanonical receiptCanonical poolSize receiptSize)
/-- Fresh creation adds zero pending shares, and top-ups preserve the queue exactly. -/
theorem ins_deposit_pendingSum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} (nodup : keys.Nodup)
    (pending : insPendingOf c' rec = if rec ∈ keys then insPendingOf c rec else 0)
    (frame : ∀ k ∈ keys, k ≠ rec → insPendingOf c' k = insPendingOf c k) :
    insPendingSum c' (depositKeys rec keys) = insPendingSum c keys := by
  have delta := insPendingSum_delta nodup frame
  by_cases h : rec ∈ keys
  · simp only [depositKeys, h, ite_true] at pending delta ⊢
    omega
  · simp only [depositKeys, h, ite_false] at pending delta ⊢
    change insPendingOf c' rec + insPendingSum c' keys = insPendingSum c keys
    omega
/-- Chain-level deposit assembly covers both the tracked pool and deposits into another pool. -/
theorem ins_deposit_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead minted nav amount : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (oldPoolSize : InsPoolOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : InsPoolOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveInsPool progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = InsRecOff.size.toNat)
    (oldReceipt : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ∨ InsRecBound progId target c rec)
    (created : InsRecBound progId target c' rec) (identity : ∀ k, k ≠ target → k ≠ rec →
      (InsRecBound progId pool c' k ↔ InsRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) (changed : insSharesOf c' rec =
      (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else insSharesOf c rec) + minted)
    (pending : insPendingOf c' rec = if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else insPendingOf c rec)
    (delay : insDelayOf c' target = insDelayOf c target)
    (pricing : (insTotalShares c target = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧
        minted = amount - DEAD_INS_SHARES.toNat ∧ insTotalShares c' target = nav + amount) ∨
      (0 < insTotalShares c target ∧ insTotalShares c' target = insTotalShares c target + minted)) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      insPendingSum c' keys' = insPendingSum c keys ∧
      dead' = if target = pool then
        deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav dead else dead := by
  have notRecOf {ch : Chain} (sz : InsPoolOff.size.toNat ≤ (ch.acctOrEmpty target).data.size)
      {bound : Pubkey} : ¬ InsRecBound progId bound ch target := fun ⟨a, h, _, size, _, _⟩ =>
    (by decide : ¬ InsPoolOff.size.toNat ≤ insReceiptLayout.size)
      (size ▸ AgaveAuto.acctOrEmpty_eq_of_lookup h ▸ sz)
  have bindingOf {ch : Chain} {bound : Pubkey} (r1 : InsRecBound progId bound ch rec)
      (r2 : InsRecBound progId target ch rec) : bound = target := by
    obtain ⟨_, h1, _, _, _, b1⟩ := r1
    obtain ⟨_, h2, _, _, _, b2⟩ := r2
    cases Option.some.inj (h1.symm.trans h2)
    exact b1.symm.trans b2
  have oldBinding {bound : Pubkey} (receipt : InsRecBound progId bound c rec) : bound = target :=
    oldReceipt.elim (fun z => by
        obtain ⟨_, old, _, _, magic, _⟩ := receipt
        exact absurd (magic.symm.trans (AgaveAuto.acctOrEmpty_eq_of_lookup old ▸ z)) (by decide))
      (bindingOf receipt)
  have dataSame {k : Pubkey} (nt : k ≠ target) (nr : k ≠ rec)
      (h : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner⟩ := h
    obtain ⟨a', post, _, data⟩ := owned k a nt nr old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, data]
  have receiptField (off : Nat) (k : Pubkey) (m : k ∈ keys) (nr : k ≠ rec) :
      (byteArrayReadU64 (c'.acctOrEmpty k).data off).toNat = (byteArrayReadU64 (c.acctOrEmpty k).data off).toNat := by
    have r := inv.receipts.sound k m
    have ⟨a, old, owner, _⟩ := r
    exact congrArg (fun d => (byteArrayReadU64 d off).toNat)
      (dataSame (fun eq => notRecOf oldPoolSize (eq ▸ r)) nr ⟨a, old, owner⟩)
  have shares := receiptField InsRecOff.shares.toNat
  have queues := receiptField InsRecOff.pendingWithdrawShares.toNat
  have receipts (k : Pubkey) (nr : k ≠ rec) :
      InsRecBound progId pool c' k ↔ InsRecBound progId pool c k :=
    if eq : k = target then eq ▸ iff_of_false (notRecOf poolSize) (notRecOf oldPoolSize)
    else identity k eq nr
  by_cases tracked : target = pool
  · subst target
    have fresh : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ↔ rec ∉ keys :=
      ⟨fun z m => by
          obtain ⟨_, old, _, _, magic, _⟩ := inv.receipts.sound rec m
          exact absurd (magic.symm.trans (AgaveAuto.acctOrEmpty_eq_of_lookup old ▸ z)) (by decide),
       fun ab => oldReceipt.resolve_right fun r => ab (inv.receipts.complete rec r)⟩
    have iteSwap (f : Chain → Nat) :
        (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else f c) = if rec ∈ keys then f c else 0 := by
      by_cases m : rec ∈ keys
      · rw [ite_eq_right (fun z => fresh.mp z m), ite_eq_left m]
      · rw [ite_eq_left (fresh.mpr m), ite_eq_right m]
    have queue := pending.trans (iteSwap (insPendingOf · rec))
    obtain ⟨dead', ledger, fixed, exactDead⟩ := ins_deposit_ledger inv (live rfl) created receipts
      (changed.trans (congrArg (· + minted) (iteSwap (insSharesOf · rec)))) shares queue queues
      delay pricing
    exact ⟨depositKeys rec keys, dead', ledger, fixed,
      ins_deposit_pendingSum inv.receipts.nodup queue queues, by simpa only [ite_true] using exactDead⟩
  · have notRec : pool ≠ rec := fun eq => by
      obtain ⟨_, old, _, size, _⟩ := inv.poolLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      exact (by decide : InsRecOff.size.toNat ≠ InsPoolOff.size.toNat) (receiptSize.symm.trans size)
    obtain ⟨a, old, owner, size, magic⟩ := inv.poolLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have poolData := dataSame (Ne.symm tracked) notRec ⟨a, old, owner⟩
    have listedNotRec (k : Pubkey) (m : k ∈ keys) : k ≠ rec := fun eq =>
      tracked (oldBinding (eq ▸ inv.receipts.sound rec (eq ▸ m))).symm
    exact ⟨keys, dead, ins_other_pool_ledger inv ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
        (fun k => if eq : k = rec then eq ▸ iff_of_false (fun r => tracked (bindingOf r created).symm)
          (fun r => tracked (oldBinding r).symm) else receipts k eq)
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) poolData)
        (fun k m => shares k m (listedNotRec k m)) (fun k m => queues k m (listedNotRec k m))
        (congrArg (fun d => (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData),
      Or.inr rfl, sumMap_congr (fun k m => queues k m (listedNotRec k m)),
      by simp only [tracked, ite_false]⟩
/-- A newly assigned committed CPI slot has zero magic, even if the callee grows its data. -/
theorem ins_external_cpi_commit_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88) (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s)) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) : byteArrayReadU32 a.data 0 = 0 :=
  external_cpi_commit_zero_shared b j env (CpiInvokeAuto.signedCall_of_run run) notToken notSystem
    nd member writable owned ownerPtr lamportsPtr dataPtr dataLen header foreign lookup owner
/-- Zero magic excludes a newly assigned committed slot from every insurance receipt enumeration. -/
theorem ins_external_cpi_commit_not_receipt {progId pool : Pubkey} {post : Chain} {k : Pubkey}
    (zero : ∀ a, post.accts k = some a → a.owner = progId → byteArrayReadU32 a.data 0 = 0) :
    ¬ InsRecBound progId pool post k := fun ⟨a, lookup, owner, _, magic, _⟩ =>
  absurd ((zero a lookup owner).symm.trans magic) (by decide)
/-- Under a standard `CpiInvokeSpec` whose first two slots are distinct non-dup `dex` and `market`,
    `resolveDefaultCpiInfos` resolves index 1 to a `CpiAccountInfo` with `dataLen ≠ 82`. -/
theorem resolveDefaultCpiInfos_ins_market_size {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {iDex iMkt : Fin n}
    (neIdx : iDex ≠ iMkt) (ndDex : b.nonDup iDex = true) (ndMkt : b.nonDup iMkt = true)
    {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView}
    {e0 e1 : UInt8 × UInt8} {eTail : List CpiInvokeAuto.MetaEntry} {vTail : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDex : AccMemUnchanged b.sPre s (b.slotPtr iDex.val) 88) (hMkt : AccMemUnchanged b.sPre s (b.slotPtr iMkt.val) 88)
    (hEntries : entries = (b.slotPtr iDex.val, e0) :: (b.slotPtr iMkt.val, e1) :: eTail)
    (hViews : views = b.slotPtr iDex.val :: b.slotPtr iMkt.val :: vTail)
    (marketSize : MktOff.size ≤ s.readU64 (b.slotPtr iMkt.val + ABI.accDataLenOffset)) :
    ∀ src mnt rest', resolveDefaultCpiInfos u.mem (call.inv u) = some (src :: mnt :: rest') → mnt.dataLen ≠ 82 := by
  intro src mnt rest' hRes
  unfold resolveDefaultCpiInfos at hRes
  split at hRes
  · cases hRes
  · have hKeyAt (j : Fin n) (nd : b.nonDup j = true)
        (hj : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88) :
        readPubkey u (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := by
      have info := b.slot_info nd
      have hhi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hlo : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      have hnw : (AccountView.keyPtr (b.slotPtr j.val)).toNat + 32 ≤ 2 ^ 64 := by omega
      have hEq : memEqRange u.mem s.mem (AccountView.keyPtr (b.slotPtr j.val)) 32 := fun x hx =>
        have hx1 := UInt64.le_iff_toNat_le.mp hx.1
        wire.above x (by omega)
      exact (readPubkey_eq_of_memEqRange hnw hEq).trans (b.slot_hdr_info_of_unchanged nd hj).1
    have hNeDM : memEq32 u.mem (AccountView.keyPtr (b.slotPtr iDex.val))
        (AccountView.keyPtr (b.slotPtr iMkt.val)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hEq
      have hpk := (memEq32_iff_readPubkey u _ _).mp hEq
      exact b.key_ne neIdx ndDex ndMkt ((hKeyAt iDex ndDex hDex).symm.trans (hpk.trans (hKeyAt iMkt ndMkt hMkt)))
    rw [wire.metas, wire.infos, hEntries, hViews] at hRes
    dsimp only [expectedCpiMetasList, expectedCpiInfosList, expectedCpiMeta, resolveCpiMetaInfos] at hRes
    rw [List.find?_cons, show (expectedCpiInfo s call.infosPtr (b.slotPtr iDex.val)).keyPtr =
        AccountView.keyPtr (b.slotPtr iDex.val) from rfl, memEq32_self] at hRes
    dsimp only at hRes
    rw [List.find?_cons, show (expectedCpiInfo s call.infosPtr (b.slotPtr iDex.val)).keyPtr =
        AccountView.keyPtr (b.slotPtr iDex.val) from rfl, hNeDM] at hRes
    rw [List.find?_cons, show (expectedCpiInfo s (call.infosPtr + 56) (b.slotPtr iMkt.val)).keyPtr =
        AccountView.keyPtr (b.slotPtr iMkt.val) from rfl, memEq32_self] at hRes
    dsimp only at hRes
    cases hTail : resolveCpiMetaInfos u.mem
        (expectedCpiInfo s call.infosPtr (b.slotPtr iDex.val) ::
          expectedCpiInfo s (call.infosPtr + 56) (b.slotPtr iMkt.val) ::
          expectedCpiInfosList s (call.infosPtr + 56 + 56) vTail)
        (expectedCpiMetasList eTail) with
    | none =>
      rw [hTail] at hRes
      cases hRes
    | some tl =>
      rw [hTail] at hRes
      have hm := (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1
      intro eq82
      rw [← hm] at eq82
      exact (by decide : ¬ MktOff.size ≤ (82 : UInt64)) (eq82 ▸ marketSize)
/-- The seven-info deposit wire excludes canonical callbacks before checking new receipt magic. -/
theorem ins_deposit_cpi_commit_assigned_not_receipt {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler) (run : CpiStep call 0 s t) (length : (call.inv s).dataLen = 9)
    (opcode : s.mem (call.inv s).dataPtr = 8 ∨ s.mem (call.inv s).dataPtr = 24) (mintNot82 : ∀ src mnt rest',
      resolveDefaultCpiInfos s.mem (call.inv s) = some (src :: mnt :: rest') → mnt.dataLen ≠ 82)
    (member : info ∈ (call.inv s).infos) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId) :
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j) := by
  have ok := CpiInvokeAuto.signedCall_of_run run
  have external := ins_liquidity_cpi_external env ok.success length
    (opcode.imp id (fun h => Or.inr (Or.inl h))) mintNot82
  apply ins_external_cpi_commit_not_receipt
  intro a lookup assigned
  exact ins_external_cpi_commit_zero b j nd header env run external.1 external.2
    member writable owned ownerPtr lamportsPtr dataPtr dataLen foreign lookup assigned
/-- Commit reads back the original owner and size for any caller-owned writable CPI slot. -/
theorem ins_cpi_caller_owned_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (foreign : accKey s program ≠ progId)
    (direct : cpiModeOf u (call.inv u) = .direct) (owner : (b.acct j).owner = progId) :
    TxCommitFrame.SlotReadback b t j ∧ AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) :=
  cpi_noncallee_readback b j wire frame hi writable headers mapped programWindow
    (by
      rw [(b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.1, owner]
      exact Ne.symm foreign)
    direct
end Percolator.Verify.AbstractShareLedgerIns
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerIns."

import Percolator.Verify.AbstractShareLedgerOpsF
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
/-- Non-owner external transactions preserve every enumerated pending word and hence their sum. -/
theorem ins_external_pendingSum {progId pool ext : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop} (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : InsShareLedgerInv progId pool keys dead c) : insPendingSum c' keys = insPendingSum c keys :=
  sumMap_congr fun k hk => by
    obtain ⟨a, old, owner, _⟩ := inv.receipts.sound k hk
    have own : (c.acctOrEmpty k).owner = progId := (AgaveAuto.acctOrEmpty_eq_of_lookup old).symm ▸ owner
    exact congrArg (fun d => (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat)
      (external_owned_data different run own ⟨a, old⟩).2
/-- A nonzero supply cannot return to the virgin phase while exact dead shares
    remain fixed and the complete live receipt sum is nonnegative. -/
theorem deadPhase_supply_positive {minimum total dead : Nat} (phase : DeadPhase minimum total dead)
    (totalPositive : 0 < total) : minimum ≤ dead := by
  rcases phase with virgin | fixed
  · omega
  · exact fixed
theorem zeroWords_linked (base off count : Ptr) {s t : SvmState} (run : CPI.zeroWords base off count s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs :=
  ((LeanSVM.Verify.LinkedCpiAuto.SwapCpiFree.zeroWords base off count).preserves_cfg run).2
private theorem inSlotHeaderOrData_facts {a : AccountView} {sz : Nat} {x : Ptr} (wm : WireAuto.CpiBufAuto.inAccMem a 88)
    (hx : inSlotHeaderOrData a sz x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 88 + sz ∧
      (x.toNat < (a + ABI.accLamportsOffset).toNat ∨ (a + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) := by
  have ⟨hl, ho, hd, hp⟩ := CpiInvokeAuto.AccWindow.field_addrs wm
  simp only [inSlotHeaderOrData, inSpanNat, AccountView.ownerPtr, AccountView.dataPtr] at hx ho hp
  have hdl : (a + 80).toNat = a.toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using hd
  rcases hx with h | h | h
  · rw [ho] at h
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · rw [hdl] at h
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
  · rw [hp] at h
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
theorem cpi_noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct) (valid : SpanValid p len) (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := (b.slot_info nd).2.1
  have memOf {i : Fin n} (ndi : b.nonDup i = true) :
      WireAuto.CpiBufAuto.inAccMem (b.slotPtr i.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      have := (b.slot_info ndi).2.1
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1 fun a ha =>
    let ⟨i, ndi, eq⟩ := mapped a ha
    CpiInvokeAuto.AccWindow.of_inAccMem (eq ▸ memOf ndi)
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := (b.slot_info ndi).2.1
  have mi := memOf ndi
  have loc := inSlotHeaderOrData_facts (memOf nd) (inside x hx)
  have dlNat : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [(b.slot_hdr_info_of_unchanged ndi (headers i ndi)).2.2.1]
    exact UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      omega)
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [dlNat, (CpiInvokeAuto.AccWindow.field_addrs mi).2.2.2]
    exact slotI
  right
  by_cases eq : i = j
  · subst i
    exact ⟨loc.2.2, Or.inl ⟨wire.not_owned_of_accOwner hi (CpiInvokeAuto.AccWindow.of_inAccMem mi)
      programWindow notOwned, direct⟩⟩
  · rcases TxCommitFrame.slotDisjoint (b := b) eq ndi nd with before | after
    · exact CpiInvokeAuto.AccWindow.disjoint_above mi dataBound (by
        rw [(CpiInvokeAuto.AccWindow.field_addrs mi).2.2.2, dlNat]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact CpiInvokeAuto.AccWindow.disjoint_below mi (by
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))
theorem cpi_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct) : TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := (b.slot_info nd).2.1
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      omega)
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 :=
    FrameAuto.slot_spanValid (within_slot_hdr b nd 40 32 (by decide)) nd
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 :=
    FrameAuto.slot_spanValid (within_slot_hdr b nd 80 8 (by decide)) nd
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_,
    cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
      (b.slot_spanValid nd).1 fun _ hx => Or.inr (Or.inr (by
        change (b.dataPtr j.val).toNat ≤ _ ∧ _ < (b.dataPtr j.val).toNat + (b.acct j).data.size
        simpa only [inSpan, sizeNat] using hx))⟩
  · have eq := ((cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
        ownerSpan fun _ hx => Or.inl hx).readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := ((cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
        lengthSpan fun _ hx => Or.inr (Or.inl hx)).readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]
theorem cpi_info_member (s : SvmState) (p : Ptr) (views : List AccountView) {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons _ _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p, List.mem_cons_self⟩
    · obtain ⟨q, found⟩ := ih (p + 56) tail
      exact ⟨q, List.mem_cons_of_mem _ found⟩
theorem cpi_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (signed : CpiInvokeAuto.SignedCpiCallSpec call u t) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧ AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange n).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi fun a ha p wr => by
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := fun h => by
      subst i
      obtain ⟨q, found⟩ := cpi_info_member s call.infosPtr views ha
      exact readonly q (eq ▸ wire.infos ▸ found) (eq ▸ wr)
    exact ⟨i, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩,
      nd, eq, eq ▸ (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1⟩
  have clean : j.val ∉ dirty := fun member => by
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := (b.slot_info writable.1).2.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := (headers j writable.1).trans fun x hit =>
    full x (by
      simp only [inSpan, len]
      exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
        change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
        omega)⟩)
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩
theorem cpi_other_accounts {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (s0 s1 : Fin n) {s t : SvmState} (pos : 0 < layout.size)
    (nd : ∀ i, b.nonDup i = true) (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s) (fun k => k = b.key s0 ∨ k = b.key s1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => ∃ i : Fin n, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j → (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨ ((b.acct j).owner ≠ progId ∧
          ¬ isLiveReceiptFor layout progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key s0 → k ≠ b.key s1 → (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔
        isLiveReceiptFor layout progId pool c k)) ∧
    (∀ k a, k ≠ b.key s0 → k ≠ b.key s1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (not0 : k ≠ b.key s0) (not1 : k ≠ b.key s1) :
      (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔ isLiveReceiptFor layout progId pool c k) ∧
      (∀ a, c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
    by_cases writable : metaIsWritable metas k = true
    · by_cases parsed : ∃ j : Fin n, k = b.key j
      · obtain ⟨j, rfl⟩ := parsed
        rcases slots j ⟨nd j, writable⟩ with ⟨post, bytes⟩ | ⟨foreign, noReceipt⟩
        · have pre := (TxCommitFrame.readback_of_header ⟨nd j, writable⟩ (headers j (nd j))).1
          have slotJ := (b.slot_info (nd j)).2.1
          have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
            UInt64.toNat_ofNat_of_lt' (by
              change (b.acct j).data.size < 2 ^ 64
              omega)
          have sameData : ((commitTx c metas signers t).acctOrEmpty (b.key j)).data =
              ((commitTx c metas signers s).acctOrEmpty (b.key j)).data := by
            rw [post.data_eq, pre.data_eq]
            exact DispatchFrameTactic.memEqOutside_readByteArray
              (R := fun x => ¬ inSpanNat (b.dataPtr j.val) (b.acct j).data.size x)
              (fun x hx => (bytes x (by
                unfold inSpan
                rw [sizeNat]
                exact Classical.not_not.mp hx)).symm)
              (by
                have := post.span_valid.2
                omega)
              (fun _ hx h => h hx)
          have present (a : ChainAcct) (old : c.accts (b.key j) = some a) :
              ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
            obtain ⟨mid, lookup, owner, data, _⟩ := before.present _ a (fun hit => hit.elim not0 not1) old
            have eq := Option.some.inj (pre.lookup.symm.trans lookup)
            exact ⟨_, post.lookup, post.owner_eq.trans (pre.owner_eq.symm.trans (eq ▸ owner)),
              sameData.trans (eq ▸ data)⟩
          have absent (old : c.accts (b.key j) = none) (a' : ChainAcct)
              (lookup : (commitTx c metas signers t).accts (b.key j) = some a') : a'.data.size = 0 :=
            Option.some.inj (post.lookup.symm.trans lookup) ▸
              (sameData ▸ (before.absent _ (fun hit => hit.elim not0 not1) old _ pre.lookup).2)
          exact ⟨receipt_bound_frame pos present absent, fun a old _ => present a old⟩
        · have foreignOwner {a} (old : c.accts (b.key j) = some a) (owner : a.owner = progId) : False :=
            foreign ((show (b.acct j).owner = a.owner from AgaveAuto.acctOrEmpty_eq_of_lookup old ▸ rfl).trans owner)
          exact ⟨iff_of_false noReceipt (fun ⟨_, old, owner, _⟩ => foreignOwner old owner),
            fun _ old owner => (foreignOwner old owner).elim⟩
      · have present (a : ChainAcct) (old : c.accts k = some a) :
            ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
          let ⟨a', lk, ow, dt, _⟩ := outside.present k a parsed old
          ⟨a', lk, ow, dt⟩
        exact ⟨receipt_bound_frame pos present
          (fun old a' lookup => (outside.absent k parsed old a' lookup).2),
          fun a old _ => present a old⟩
    · have same := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr writable)
      refine ⟨?_, fun a old _ => ⟨a, same.trans old, rfl, rfl⟩⟩
      change (∃ a, (commitTx c metas signers t).accts k = some a ∧ _) ↔ _
      rw [same]
      rfl
  exact ⟨fun k h0 h1 => (perKey k h0 h1).1, fun k a h0 h1 old owner => (perKey k h0 h1).2 a old owner⟩
theorem cpi_owned_writeback_pt {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) {x : Ptr}
    (inside : x - info.ownerPtr < 32 ∨ x - (info.lamportsPtr + 8) < 8 ∨
      x - info.dataPtr < cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))) :
    t.mem x = CpiInvokeAuto.proposal call s x := by
  have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) x = true := by
    refine List.any_eq_true.mpr ⟨info, member, ?_⟩
    simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
      Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains, Bool.true_and]
    rcases inside with h | h | h
    all_goals simp [h]
  rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
  rfl
private theorem u64_sub_lt_of_inSpan {p x w : Ptr} (hx : inSpanNat p w.toNat x) : x - p < w := by
  have h1 := hx.1
  have h2 := hx.2
  rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap h1]
  omega
theorem cpi_owned_header_shared {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) = memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) :=
  ⟨readPubkey_eq_of_memEqRange ownerFit fun _ hx =>
      cpi_owned_writeback_pt ok member writable owned (Or.inl (u64_sub_lt_of_inSpan hx)),
    readU64_eq_of_memEqRange (s2 := { mem := CpiInvokeAuto.proposal call s }) lengthFit fun _ hx =>
      cpi_owned_writeback_pt ok member writable owned (Or.inr (Or.inl (u64_sub_lt_of_inSpan hx)))⟩
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."

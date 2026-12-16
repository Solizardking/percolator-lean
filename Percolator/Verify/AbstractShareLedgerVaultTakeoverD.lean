import Percolator.Verify.AbstractShareLedgerVaultTakeoverC
namespace Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
private theorem trail_step_scratch {s v z u : SvmState} {buf cur budget mOff iOff i : Ptr}
    {maxTrail : Nat} (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (hM : mOff.toNat + maxTrail * 16 ≤ budget.toNat) (hI : iOff.toNat + maxTrail * 56 ≤ budget.toNat)
    (hi_lt : i.toNat < maxTrail) (window : AccWindow cur)
    (rm : CPI.writeMeta (buf + mOff + i * 16) cur 0 0 v = .ok () z)
    (ri : CPI.writeAccountInfo (buf + iOff + i * 56) cur z = .ok () u) :
    CpiScratchFrame buf s.stackSp s u := by
  have := bg.room.1
  have := bg.room.2
  have : STACK_MEM_HI.toNat < UInt64.size := by decide
  have hmLT : mOff.toNat + 16 * i.toNat < UInt64.size := by omega
  have hiLT : iOff.toNat + 56 * i.toNat < UInt64.size := by omega
  have rmList : writeMetasList (buf + mOff + i * 16) [(cur, 0, 0)] v = .ok () z := bind_unit_ok rm rfl
  have riList : writeInfosList (buf + iOff + i * 56) [cur] z = .ok () u := bind_unit_ok ri rfl
  have scZ := sc.step_writeMetasList (by
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl,
      trail_ptr_off (b := mOff.toNat) (nBase := 0) (stride := 16) (by simp), Nat.zero_add]
    exact bg.fit (k := UInt64.ofNat (mOff.toNat + 16 * i.toNat)) (w := 16) (by
      rw [UInt64.toNat_ofNat_of_lt' hmLT]
      omega)) rmList
  exact scZ.step_writeInfosList (by
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl,
      trail_ptr_off (b := iOff.toNat) (nBase := 0) (stride := 56) (by simp), Nat.zero_add]
    exact bg.fit (k := UInt64.ofNat (iOff.toNat + 56 * i.toNat)) (w := 56) (by
      rw [UInt64.toNat_ofNat_of_lt' hiLT]
      omega)) bg.room.2
    (fun a member => by simpa only [List.mem_singleton.mp member] using window) riList
theorem vault_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf budget mOff iOff i count : UInt64} {maxTrail lowBound : Nat}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen) (headers : ∀ j, j < specs.length → lowBound ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v) (hMax : maxTrail ≤ 16)
    (hM : mOff.toNat + maxTrail * 16 ≤ budget.toNat) (hI : iOff.toNat + maxTrail * 56 ≤ budget.toNat)
    (start remaining : Nat) (lower : lowBound ≤ start) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ maxTrail) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + mOff) (buf + iOff) i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  induction remaining generalizing start i v with
  | zero =>
    intro j _ _
    omega
  | succ remaining ih =>
    have startFit : start < specs.length := by omega
    obtain ⟨ilt, more, inc⟩ := trail_idx_lt i count bound hMax (by omega)
    obtain ⟨marker, z, u, rm, ri, tail⟩ := trail_step_unfold ilt more run
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs start).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt startFit)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have nd := nonDup_of_marker_on_validInput valid startFit
      ((headers start startFit lower).1.symm.trans ((sc.agreeAccMem bg.room.2 _ above).symm.trans marker))
    have window : AccWindow (accPtr ACC_MEM_LO specs start) :=
      accWindow_of_originalSlot (L := originalSlotLayoutOfValid valid) ⟨⟨⟨start, startFit⟩, nd⟩, rfl⟩
    have scU := trail_step_scratch bg sc hM hI (by omega) window rm ri
    intro j low high
    by_cases same : j = start
    · exact same ▸ nd
    · have next : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by
        rw [inc]
        omega)
      simp only [next, ite_true] at tail
      obtain ⟨cur, z2, cursor, restRun⟩ := (bind_ok_iff ..).mp tail
      rw [vault_cursor_scratch bg.room.2 scU window (headers start startFit lower).2] at cursor
      cases cursor
      exact ih (i := i + 1) scU (start + 1) (by omega) (by omega) (by omega) restRun j (by omega) (by omega)
private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))
private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0), (s.readU64 (accs + 64), 0, 1)]
private def liquidateCpiFinish (perc : AccountView) (buf vk count : Ptr) (bump : UInt8) : SolanaM Unit := do
  writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
  let seed ← writePvPdaSeeds (buf + 1856) vk bump
  let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
  SolanaM.require (rc == 0) rc
private def liquidateCpiTail (perc trail : AccountView) (buf vk count : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  if 0 < count then appendTrailReadonlyLoop trail (buf + 184) (buf + 944) 0 count
  liquidateCpiFinish perc buf vk count bump
private theorem stage_liquidate_payload {s0 s1 s2 s3 s4 : SvmState} {buf budget qty : Ptr}
    (bg : CpiScratchBudget s0 budget buf) (sc1 : CpiScratchFrame buf s0.stackSp s0 s1) (hB : 1850 ≤ budget.toNat)
    (w2 : storeU8 (buf + 1840) 0 IxOp.liquidate s1 = .ok () s2) (w3 : storeU8 (buf + 1840) 1 1 s2 = .ok () s3)
    (w4 : storeU64 (buf + 1840) 2 qty s3 = .ok () s4) :
    CpiScratchFrame buf s0.stackSp s0 s4 ∧ s4.mem (buf + 1840) = IxOp.liquidate := by
  have h1840 : (1840 : Ptr).toNat = 1840 := rfl
  have h1841 : (1841 : Ptr).toNat = 1841 := rfl
  have h1842 : (1842 : Ptr).toNat = 1842 := rfl
  have h1 : (1 : Ptr).toNat = 1 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have h0 := bg.off_toNat (k := 1840) (by omega)
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0]
    exact bg.fit (k := 1840) (w := 1) (by omega)) w2
  have sc3 := sc2.step_storeU8 (by
    rw [u64_add_assoc]
    exact bg.fit (k := 1841) (w := 1) (by omega)) w3
  have nw4 : (buf + 1840 + 2).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_assoc]
    exact Nat.le_of_lt (bg.lim (k := 1842) (w := 8) (by omega))
  have sc4 := sc3.step_storeU64 (by
    rw [u64_add_assoc]
    exact bg.fit (k := 1842) (w := 8) (by omega)) w4
  have h1840 : inSpanNat (buf + 1840) 1 (buf + 1840) := ⟨Nat.le_refl _, by omega⟩
  have m2 : s2.mem (buf + 1840) = IxOp.liquidate := by
    cases w2
    simp only [u64_add_0, SvmState.writeU8, beq_self_eq_true, ite_true]
  have m3 := WritesWithin.storeU8 (buf + 1840) 1 1 s2 () s3 w3 (buf + 1840) (by
    rw [u64_add_assoc]
    exact bg.disjSpan (k1 := 1840) (k2 := 1841) (w1 := 1) (w2 := 1) (by omega) (by omega) (Or.inl (by omega)) h1840)
  have m4 := WritesWithin.storeU64 (buf + 1840) 2 qty nw4 s3 () s4 w4 (buf + 1840) (by
    rw [u64_add_assoc]
    exact bg.disjSpan (k1 := 1840) (k2 := 1842) (w1 := 1) (w2 := 8) (by omega) (by omega) (Or.inl (by omega)) h1840)
  exact ⟨sc4, m4.trans (m3.trans m2)⟩
/-- Shared prefix of `cpiTakeoverLiquidateSigned` before the optional trailing-account loop. -/
theorem takeover_liquidate_prefix {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) : ∃ buf s22, count.toNat ≤ 16 ∧
      CpiScratchBudget s 1928 buf ∧ CpiScratchFrame buf s.stackSp s s22 ∧
      MetasReady s22 (buf + 40) (takeoverBaseEntries s accs) ∧ InfosReady s s22 (buf + 440) (takeoverBaseViews s accs) ∧
      s22.mem (buf + 1840) = IxOp.liquidate ∧ buf.toNat + 1928 = s.stackSp.toNat ∧
      (do
        if 0 < count then appendTrailReadonlyLoop trail ((buf + 40) + 144) ((buf + 440) + 504) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
        let seed ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
        SolanaM.require (rc == 0) rc) s22 = .ok () t := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 16 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true required.1)
  have same : z = s := required.2
  subst z
  iterate 9 rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨buf, s1, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s2, w2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, w3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, w4, run⟩ := (bind_ok_iff ..).mp run
  have run' : (writeMetasList (buf + 40) (takeoverBaseEntries s accs) >>= fun _ =>
      writeInfosList (buf + 440) (takeoverBaseViews s accs) >>= fun _ =>
      liquidateCpiTail perc trail buf vk count bump) s4 = .ok () t := by
    simpa only [writeMetasList, writeInfosList, liquidateCpiTail, liquidateCpiFinish,
      takeoverBaseEntries, takeoverBaseViews, List.map_cons, List.map_nil,
      bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using run
  obtain ⟨_, s13, metasRun, run'⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨_, s22, infosRun, tail⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨bg, sc1, bn⟩ := cpi_budget_of_alloc (reserve := 1928) room hi (by decide) alloc
  obtain ⟨sc4, pay4⟩ := stage_liquidate_payload bg sc1 (by decide) w2 w3 w4
  obtain ⟨mReady22, iReady, sc22, pay22⟩ := vault_stage_base (budget := 1928) (infoBase := 440)
    (payOff := 1840) (maxTotal := 9) (k := 9)
    bg sc4 (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews]) (by decide)
    (by decide) (by decide) (by decide) (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact windows k hk)
    metasRun infosRun
  refine ⟨buf, s22, bound, bg, sc22, mReady22, iReady, (pay22 (buf + 1840) (Nat.le_refl _)).trans pay4, bn, ?_⟩
  simpa only [liquidateCpiTail, liquidateCpiFinish, u64_add_assoc, UInt64.reduceAdd] using tail
theorem takeover_liquidate_payload_wire_core
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧ SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧
      buf.toNat + 1928 = s.stackSp.toNat := by
  obtain ⟨buf, s22, _, bg, sc22, mReady22, iReady, payload22, bn, run⟩ := takeover_liquidate_prefix room hi windows run
  have lengthE : (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      9 + count.toNat := by
    simp only [List.length_append, List.length_map, takeoverBaseEntries, List.length_cons, List.length_nil, trailLength]
  have lengthV : (takeoverBaseViews s accs ++ trails).length = 9 + count.toNat := by
    simp only [List.length_append, takeoverBaseViews, List.length_map, List.length_cons, List.length_nil, trailLength]
  have castLength : UInt64.ofNat (9 + count.toNat) = 9 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  suffices ∃ (v : SvmState), CpiScratchFrame buf s.stackSp s v ∧
      MetasReady v (buf + 40) (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))) ∧
      InfosReady s v (buf + 440) (takeoverBaseViews s accs ++ trails) ∧
      v.mem (buf + 1840) = IxOp.liquidate ∧ liquidateCpiFinish perc buf vk count bump v = .ok () t by
    obtain ⟨v, scV, mf, ifinal, payV, run⟩ := this
    exact ⟨buf, vault_trail_finish_do (budget := 1928) (infoBase := 440) (payOff := 1840)
      (payLen := 10) (seedOff := 1856) (maxTotal := 25) bg scV mf ifinal (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by rw [lengthE, castLength])
      (by rw [lengthV, castLength]) payV bn run⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, payV⟩ := vault_trail_loop (budget := 1928) (infoBase := 440)
      (mOff := 184) (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
      bg sc22 mReady22 iReady (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews])
      (by decide) trailing (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength)
      rfl rfl (by decide) (by decide) (by decide) trailPath trailRun
    exact ⟨v, scV, mf, ifinal, (payV (buf + 1840) (Nat.le_refl _)).trans payload22, run⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    exact ⟨s22, sc22, by simpa only [empty, List.map_nil, List.append_nil] using mReady22,
      by simpa only [empty, List.append_nil] using iReady, payload22, run⟩
/-- Caller-owned vault ledger words survive both original-slot calls and the counter suffix. -/
theorem takeover_two_cpis_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr vault) = progId) (span : SpanValid (L.dataPtr vault) PvOff.size)
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (size : PvOff.size.toNat ≤ L.capacity vault) :
    t.readU32 (L.dataPtr vault + PvOff.magic) = s0.readU32 (L.dataPtr vault + PvOff.magic) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalShares) = s0.readU64 (L.dataPtr vault + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) = s0.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalPendingShares) =
      s0.readU64 (L.dataPtr vault + PvOff.totalPendingShares) := by
  have frame := takeover_two_cpis_owned_frame vault env1 env2 call1 call2 scratch before owner
  have dp := L.dataPtr_toNat vault
  have lp := L.lamportsPtr_toNat vault
  have h304 : PvOff.size.toNat = 304 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have data {off width : UInt64} (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
      {x : Ptr} (hit : inSpan (L.dataPtr vault + off) width x) : s3.mem x = s0.mem x := by
    have sub := span.inSpan_sub fit hit
    unfold inSpan OriginalSlotLayout.inWindow OriginalSlotLayout.capacity at *
    change 304 ≤ L.origLen vault + 10240 at size
    exact frame x (by omega) fun hL => by omega
  have read32 := readU32_eq_of_memEqRange (span.field_noWrap (by decide)).2.1
    (fun x hx => data (off := PvOff.magic) (width := 4) (by decide) hx)
  have read64 (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :
      s3.readU64 (L.dataPtr vault + off) = s0.readU64 (L.dataPtr vault + off) :=
    readU64_eq_of_memEqRange (span.field_noWrap fit).2.1 (fun x hx => data fit hx)
  obtain ⟨magic, total, delay, pending⟩ := takeover_counter_ledger_reads vault span counter
  exact ⟨magic.trans read32, total.trans (read64 _ (by decide)),
    delay.trans (read64 _ (by decide)), pending.trans (read64 _ (by decide))⟩
/-- The thirteen fixed views are retained with their original parse and cursor witnesses. -/
structure TakeoverEntry (input : Ptr) (s : SvmState)
    (vault pfl perc fee victim : AccountView) where
  count : UInt64
  slice : LeanSVM.ByteSlice
  program : Ptr
  (amm dex market mint dexVault token auth feed : AccountView)
  parsed : Input.parseIxOnly input s = .ok (count, vault, slice, program) s
  enough : 13 ≤ count ∧ 9 ≤ slice.len
  cursor0 : AccountView.nextCursor vault s = .ok amm s
  cursor1 : AccountView.nextCursor amm s = .ok dex s
  cursor2 : AccountView.nextCursor dex s = .ok market s
  cursor3 : AccountView.nextCursor market s = .ok victim s
  cursor4 : AccountView.nextCursor victim s = .ok fee s
  cursor5 : AccountView.nextCursor fee s = .ok mint s
  cursor6 : AccountView.nextCursor mint s = .ok dexVault s
  cursor7 : AccountView.nextCursor dexVault s = .ok token s
  cursor8 : AccountView.nextCursor token s = .ok pfl s
  cursor9 : AccountView.nextCursor pfl s = .ok auth s
  cursor10 : AccountView.nextCursor auth s = .ok perc s
  cursor11 : AccountView.nextCursor perc s = .ok feed s
  markers : ∀ a ∈ [vault, amm, dex, market, victim, fee, mint, dexVault, token, pfl, auth, perc, feed],
    s.readU8 a = ABI.nonDupMarker
  owner : readPubkey s vault.ownerPtr = readPubkey s program
  size : s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size
  magic : s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
/-- Exact stack preparation of the seven-account fee sweep. -/
def takeoverSweepAccounts (dex pfl auth fee mint dexVault token : AccountView) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 dex
  storeU64 accs 8 pfl
  storeU64 accs 16 auth
  storeU64 accs 24 fee
  storeU64 accs 32 mint
  storeU64 accs 40 dexVault
  storeU64 accs 48 token
  pure accs
end Percolator.Verify.AbstractShareLedgerVaultTakeover
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeover."

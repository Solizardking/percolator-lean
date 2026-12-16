import Percolator.Verify.AbstractShareLedgerInsDepositA
namespace Percolator.Verify.AbstractShareLedgerInsDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)
theorem deposit_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView} {accs amount : UInt64} {op : UInt8}
    (room : MathSpecs.StackRoom s 560) (nz : (560 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧ s.readU64 (accs + 48) = tokenProgram)
    (run : cpiDepositInsurance program accs amount op s = .ok () t) :
    let buf := s.stackSp - 560
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views 0 0
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 560 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst
    (by decide : 40 + 16 * 7 + 56 * 7 ≤ (560 : UInt64).toNat)
    (by
      change 7 ≤ 255
      decide) (by
      change 7 ≤ 255
      decide)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      program op amount bg fit mems rfl rfl rfl (by decide) (by
        change 40 + 16 * 7 ≤ 544
        decide) (by
        change 152 + 56 * 7 ≤ 544
        decide) (by decide)
  unfold cpiDepositInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      let rc ← sysInvokeSignedC buf (buf + 152) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have byte := (List.cons.inj payload).1
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg, byte, frame⟩
theorem deposit_slot_effects {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program data entries views) (signed : SignedCpiCallSpec call u t)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val) (programWindow : AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct) (facts : DepositCpiFrame b pool call s u t) :
    (TxCommitFrame.SlotReadback b t j ∧ AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
      ((b.acct j).owner ≠ progId ∧ ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  by_cases owned : (b.acct j).owner = progId
  · exact Or.inl (facts.1 j writable owned)
  by_cases foreign : accOwner s (b.slotPtr j.val) ≠ accKey s program
  · exact Or.inl (cpi_noncallee_readback b j wire frame hi writable headers mapped programWindow foreign direct)
  by_cases allowed : ∃ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos ∧
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) = true
  · obtain ⟨p, member, wr⟩ := allowed
    have mem : inAccMem (b.slotPtr j.val) 88 := (WireAuto.CpiBufAuto.inAccMem_slot writable.1).mono (by omega)
    have calleeOwned := wire.owned_of_accOwner hi (AccWindow.of_inAccMem mem)
      programWindow (Classical.not_not.mp foreign)
    exact Or.inr ⟨owned, facts.2 j _ writable.1 member wr calleeOwned rfl rfl rfl
      (b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.2.1 owned⟩
  · exact Or.inl (cpi_readonly_readback b j wire signed hi writable headers mapped
      (fun p member wr => allowed ⟨p, member, wr⟩))
theorem deposit_other_accounts {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) {s t : SvmState} (nd : ∀ i, b.nonDup i = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s) (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => ∃ i : Fin 10, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j → (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨ ((b.acct j).owner ≠ progId ∧
          ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))) : (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :=
  cpi_other_accounts (layout := insReceiptLayout) b 0 1 (by decide) nd headers before outside slots
private theorem deposit_zero_linked (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs :=
  zeroWords_linked base off count run
theorem deposit_nav_linked {kind : UInt8} {p : Ptr} {s t : SvmState} {nav : UInt64} (room : 8 ≤ s.stackSp.toNat)
    (run : depositNav kind p s = .ok nav t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold depositNav at run
  svm_symexec +split run
  all_goals try exact room
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl
  · subst t
    rfl
theorem deposit_price_linked {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (run : DepositPricingRun amount total nav minted newTotal s t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold DepositPricingRun at run
  svm_symexec +split run
  all_goals try exact room
  · subst t
    rfl
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl
private theorem deposit_copy_linked {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  cases run
  rfl
private theorem deposit_sysclock_linked {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysGetClock at run
  split at run
  · cases run
    rfl
  · split at run
    · cases run
    · cases run
      rfl
theorem deposit_init_linked {a : InsLiquidityAccounts} {s t : SvmState}
    (run : DepositInit a s t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold DepositInit at run
  split at run
  · svm_symexec run
    have zero := deposit_zero_linked _ _ _ (by assumption)
    have one := deposit_copy_linked hcopy
    have two := deposit_copy_linked hcopy_1
    have middle : s₂.linkedCalleeProgs = s₁.linkedCalleeProgs := by
      rw [hs₂]
      rfl
    exact two.trans (one.trans (middle.trans zero))
  · svm_symexec run
    subst t
    rfl
theorem deposit_writes_table {a : InsLiquidityAccounts} {s t : SvmState} {minted newTotal : UInt64} {accs : Ptr}
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size) (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (room : MathSpecs.StackRoom s 97) (run : DepositWrites a s t minted newTotal accs) :
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧ (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.market ∧
      t.readU64 (accs + 16) = a.owner ∧ t.readU64 (accs + 24) = a.token ∧
      t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.vault ∧ t.readU64 (accs + 48) = a.tokenProgram) ∧
      t.readU32 (a.pool.dataPtr + InsPoolOff.magic) = s.readU32 (a.pool.dataPtr + InsPoolOff.magic) := by
  obtain ⟨roomLo, roomHi⟩ := room
  unfold DepositWrites InsuranceModule.getClockSlot at run
  svm_symexec run using [sysGetClock]
  subst accs
  constructor
  · have clock := deposit_sysclock_linked hclock
    have linked : t.linkedCalleeProgs = s₂.linkedCalleeProgs := by
      rw [hs₁₆, hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
      rfl
    exact linked.trans (by simpa only [hs₁, SymExec.withStackSp] using clock)
  · exact ⟨⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩, by svm_pres_close⟩
theorem deposit_market_checked {input : Ptr} {s t : SvmState} {a : InsLiquidityAccounts} {kind : UInt8}
    (parsed : a.Parsed input s) (peek : peekPoolKind input s = .ok kind s)
    (run : InsuranceModule.handleDeposit input s = .ok () t) :
    MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) := by
  unfold InsuranceModule.handleDeposit at run
  obtain ⟨_, _, head, run⟩ := (bind_ok_iff ..).mp run
  rw [peek] at head
  cases head
  unfold InsuranceModule.handleDepositK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  have eq := (SvmStep.ok.inj (hparse.symm.trans parsed.1)).1
  have p : pool = a.pool := congrArg (fun r => r.2.1) eq
  obtain ⟨_, _, _, c0, c1, c2, c3, _⟩ := parsed
  rw [p] at hcursor
  have r : receipt = a.receipt := (SvmStep.ok.inj (hcursor.symm.trans c0)).1
  rw [r] at hcursor_1
  have o : owner = a.owner := (SvmStep.ok.inj (hcursor_1.symm.trans c1)).1
  rw [o] at hcursor_2
  have d : dex = a.dex := (SvmStep.ok.inj (hcursor_2.symm.trans c2)).1
  rw [d] at hcursor_3
  have market : mkt = a.market := (SvmStep.ok.inj (hcursor_3.symm.trans c3)).1
  rw [← market]
  split at run
  all_goals
    svm_symexec run using [requireMarketId]
    assumption
theorem deposit_old_fields {a : InsLiquidityAccounts} {s t : SvmState} (run : DepositInit a s t) :
    s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 ∨
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool) := by
  unfold DepositInit at run
  split at run
  · rename_i fresh
    exact Or.inl (by simpa only [beq_iff_eq] using fresh)
  · svm_symexec run
    exact Or.inr ⟨hreq, hreq_1⟩
theorem deposit_commit_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s t : SvmState} (mem : s.mem = t.mem) : commitTx c metas signers s = commitTx c metas signers t := by
  have read (key : Pubkey) (p : Ptr) (exec : Bool) :
      readChainAcctFromSlot s key p exec = readChainAcctFromSlot t key p exec := by
    cases s
    cases t
    dsimp only at mem
    cases mem
    rfl
  have go (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) :
      commitAcctsGo metas (txAccSpecs c metas signers) s idx ms ss acc =
        commitAcctsGo metas (txAccSpecs c metas signers) t idx ms ss acc := by
    induction ms generalizing idx ss acc with
    | nil => rfl
    | cons m ms ih =>
      cases ss with
      | nil => rfl
      | cons spec ss =>
        simp only [commitAcctsGo, read]
        exact ih _ _ _
  simp only [commitTx, go]
/-- Exact bootstrap history retains the NAV returned by the actual serialized handler execution.
Rollback, another pool's deposit and later top-ups retain the old dead amount. -/
def InsDepositDeadWitness (progId pool : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ ∃ (a : InsLiquidityAccounts) (kind : UInt8) (nav : UInt64) (navState : SvmState),
    let initial := serializeTxWithCpi c metas signers ix progId hCpi
    InsLiquidityAdmission a ACC_MEM_LO initial ∧
    peekPoolKind ACC_MEM_LO initial = .ok kind initial ∧
    depositNav kind a.market.dataPtr initial = .ok nav navState ∧
    accKey initial a.pool = pool ∧ insTotalShares c pool = 0 ∧ dead' = nav.toNat + DEAD_INS_SHARES.toNat
theorem bundle_acct_size_toNat {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
  UInt64.toNat_ofNat_of_lt' (by
    change (b.acct i).data.size < 2 ^ 64
    have := (b.slot_info nd).2.1
    omega)
theorem bundle_readU32 {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {initial : SvmState}
    (initialMem : initial.mem = (serializeTx c metas signers ix pid).mem)
    (i : Nat) (hi : i < n) (nd : b.nonDup ⟨i, hi⟩ = true) (off : UInt64)
    (fit : off.toNat + 4 ≤ (b.acct ⟨i, hi⟩).data.size) :
    initial.readU32 (b.dataPtr i + off) = byteArrayReadU32 (b.acct ⟨i, hi⟩).data off.toNat := by
  have v := AccMemUnchanged.readU32 (fun x _ => congrFun initialMem.symm x)
    (b.slot_spanValid nd).1 (off := off) (by rwa [bundle_acct_size_toNat b nd])
  apply v.symm.trans
  simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key,
    TxSlotBundle.accMeta] using serializeTx_slot_readU32 c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le hi b.hLen) (b.hNonDup ⟨i, hi⟩ nd) off.toNat fit
end Percolator.Verify.AbstractShareLedgerInsDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsDeposit."

import Percolator.Verify.AbstractShareLedgerInsWithdrawA
namespace Percolator.Verify.AbstractShareLedgerInsWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
private theorem withdraw_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (room : MathSpecs.StackRoom s 736) (nz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (mkMem : inAccMem mk 32) (cdMem : inAccMem cd 8) (dlMem : inAccMem dl 8)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧ s.readU64 (accs + 48) = tokenProgram)
    (run : cpiWithdrawInsurance program accs amount mk cd dl bump op tag s = .ok () t) :
    let buf := s.stackSp - 736
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 736 buf := CpiScratchBudget.of_room room nz
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metasR, infosR, hdrR, bytesR, _⟩ :=
    marshal_stage (percProg := program) (op := op) (amount := amount) bg mems
  obtain ⟨u, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h := bg.bNat
    change buf.toNat = s.stackSp.toNat - 736 at h
    have := room.1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  obtain ⟨scT, cfgS, fr, _⟩ := poolSeedGroup (bg.off_ne_zero (k := 560) (by decide)) hB mkMem cdMem
    ⟨by have := dlMem.1
        omega, dlMem.2⟩ hS
  have scratch : CpiScratchFrame buf s.stackSp s u := scT (by svm_frame_arith) (by svm_frame_arith) scX
  have disj (k : Ptr) (n : Nat) (hk : k.toNat + n ≤ 560) {x : Ptr}
      (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat (buf + 560) 176 x := by
    unfold inSpanNat at hx ⊢
    have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have := room.2
    have hbk : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hb5 : (buf + 560).toNat = buf.toNat + 560 := by svm_frame_arith
    omega
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have wire : CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratch
      (metasR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx => disj 40 (16 * 7) (by decide) hx))
      (infosR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx => disj 152 (56 * 7) (by decide) hx))
      (hdrR.preserve (W := inSpanNat (buf + 560) 176) fr (fun _ hx =>
        disj 0 40 (by decide) (by simpa only [L, metasFirstLayout, u64_add_0] using hx)))
  have bytes := bytesR.preserve (W := inSpanNat (buf + 560) 176) fr
    (fun _ hx => disj 544 9 (by decide) (by rwa [hlen] at hx))
  unfold cpiWithdrawInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [show stackAlloc 736 s = .ok buf { s with stackSp := buf } from rfl] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  change writeMetasList L.metasPtr L.entries s2 = .ok () sM at hM
  change writeInfosList L.infosPtr L.views sM = .ok () sI at hI
  change CPI.writeInstruction buf program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (buf + 544) 9 sI = .ok () sX at hX
  have grouped := peel_unit hOp grouped
  have grouped := peel_unit hM grouped
  have grouped := peel_unit hI grouped
  have grouped := peel_unit hX grouped
  have checked := peel_unit hS grouped
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  exact ⟨u, wire, signed, scratch, cfgS.trans cfgX, (List.cons.inj payload).1,
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩⟩
def WithdrawSuffix (a : InsLiquidityAccounts) (kind : UInt8) (payout : UInt64) : SolanaM Unit := do
  if payout > 0 then
    SolanaM.require (← AccountView.isWritable a.dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.market) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.token) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable a.vault) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr a.tokenProgram PErr.invalidTokenProg
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.pool
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    let bump ← loadU8 a.pool.dataPtr InsPoolOff.bump
    cpiWithdrawInsurance a.core accs payout a.market.keyPtr (a.pool.dataPtr + InsPoolOff.cooldownSlots)
      (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) bump (poolWithdrawOp kind) (poolTag kind)
theorem withdraw_suffix_effect {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 10)
    {a : InsLiquidityAccounts} {s t : SvmState} {kind : UInt8} {payout : UInt64} (nd : ∀ i, b.nonDup i = true)
    (epool : a.pool = b.slotPtr 0) (_erec : a.receipt = b.slotPtr 1)
    (edex : a.dex = b.slotPtr 3) (emarket : a.market = b.slotPtr 4)
    (etoken : a.token = b.slotPtr 5) (emint : a.mint = b.slotPtr 6)
    (evault : a.vault = b.slotPtr 7) (etokProg : a.tokenProgram = b.slotPtr 8) (ecore : a.core = b.slotPtr 9)
    (room : MathSpecs.StackRoom s 849) (env : CpiAgaveStrict progId s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s) (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1]))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (run : WithdrawSuffix a kind payout s = .ok () t) :
    DepositReadback b s t ∧ TxCommitFrame.SlotReadback b t 0 ∧ TxCommitFrame.SlotReadback b t 1 ∧
      AccMemUnchanged s t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧ (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
        (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
      (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  unfold WithdrawSuffix at run
  split at run
  · svm_symexec run using [@LeanSVM.Token2022.checkTokenOr2022ProgWithErr]
    have writtenRoom : MathSpecs.StackRoom s₈ 737 :=
      ⟨by have := room.1
          have := hstack.1
          omega, Nat.le_trans hstack.2 room.2⟩
    have tableFrame : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
    have tableClean {p len : Ptr} (span : SpanValid p len) : AccMemUnchanged s s₈ p len :=
      tableFrame.accMemUnchanged span (fun _ _ hit => hit)
    have header8 (i : Fin 10) (canon : b.nonDup i = true) :
        AccMemUnchanged b.sPre s₈ (b.slotPtr i.val) 88 :=
      (headers i canon).trans (tableClean ⟨Nat.le_trans (by decide) (b.slot_info canon).1, by
        have := (b.slot_info canon).2.1
        change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
        omega⟩)
    have mapped : ∀ v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram],
        ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
      intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, nd 3, edex⟩
      · exact ⟨4, nd 4, emarket⟩
      · exact ⟨0, nd 0, epool⟩
      · exact ⟨5, nd 5, etoken⟩
      · exact ⟨6, nd 6, emint⟩
      · exact ⟨7, nd 7, evault⟩
      · exact ⟨8, nd 8, etokProg⟩
    have mems v (member : v ∈ [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]) :
        inAccMem v 88 := by
      obtain ⟨i, canon, rfl⟩ := mapped v member
      exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
    have poolMem : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid
      (FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
        (Nat.le_trans poolSize (Nat.le_add_right _ _))) (nd 0)
    have recMem : SpanValid (b.dataPtr 1) InsRecOff.size := FrameAuto.slot_spanValid
      (FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
        (Nat.le_trans recSize (Nat.le_add_right _ _))) (nd 1)
    have table : s₈.readU64 (accs + 0) = a.dex ∧ s₈.readU64 (accs + 8) = a.market ∧
        s₈.readU64 (accs + 16) = a.pool ∧ s₈.readU64 (accs + 24) = a.token ∧
        s₈.readU64 (accs + 32) = a.mint ∧ s₈.readU64 (accs + 40) = a.vault ∧
        s₈.readU64 (accs + 48) = a.tokenProgram :=
      ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
        by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
    have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
    obtain ⟨u, wire, signed, _, cfg, op, frame⟩ := withdraw_cpi_decode
      (writtenRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr (by
        have := writtenRoom.1
        change 736 < s₈.stackSp.toNat
        omega)) mems (inAccMem_sub (off := ABI.accKeyOffset) (mems a.market (by simp)) (by decide))
      (inAccMem_sub (epoolData ▸ poolMem) (by decide : InsPoolOff.cooldownSlots.toNat + 8 ≤ InsPoolOff.size.toNat))
      (inAccMem_sub (epoolData ▸ poolMem) (by decide : InsPoolOff.withdrawDelaySlots.toNat + 8 ≤ InsPoolOff.size.toNat))
      table run
    let L := metasFirstLayout (s₈.stackSp - 736)
      (withdrawEntries a.dex a.market a.pool a.token a.mint a.vault a.tokenProgram)
      [a.dex, a.market, a.pool, a.token, a.mint, a.vault, a.tokenProgram]
      (s₈.stackSp - 736 + 560 + 80) 1
    have linked : s₈.linkedCalleeProgs = [] := by
      rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      exact unlinked
    have handler : s₈.cpiHandler = s.cpiHandler := by svm_pres_close
    have opcode : u.mem (L.call.inv u).dataPtr = 9 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
      rw [op]
      unfold poolWithdrawOp
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have direct : cpiModeOf u (L.call.inv u) = .direct := by
      simp only [cpiModeOf, cfg.2.2, linked, List.contains_nil, Bool.false_eq_true, ite_false]
    have programWindow : AccWindow a.core := ecore ▸ AccWindow.of_inAccMem
      ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
        change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
        omega))
    have envU : CpiAgaveStrict progId u.cpiHandler := wire.handler ▸ handler ▸ env
    obtain ⟨rb8, facts⟩ := ins_liquidity_post_cpi_readback b
      (ins_cpi_commit_frame_shared (pool := pool) b wire frame writtenRoom.2 header8 mapped
        programWindow direct envU signed (fun j _ nd header member writable owned
          ownerPtr lamportsPtr dataPtr dataLen foreign => by
          have external := withdraw_cpi_external envU signed.success wire.dataLen opcode
          apply ins_external_cpi_commit_not_receipt
          intro _ lookup assigned
          exact ins_external_cpi_commit_zero b j nd header envU signed.run external.1 external.2
            member writable owned ownerPtr lamportsPtr dataPtr dataLen foreign lookup assigned))
      wp wr poolOwner recOwner poolSize recSize
    obtain ⟨p, pf⟩ := facts.1 0 wp poolOwner
    have slotClean (j : Fin 10) :
        AccMemUnchanged s s₈ (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) :=
      tableClean (b.slot_spanValid (nd j)).1
    have totalFrame : MemStackOr b.sPre t
        (fun x => b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots (List.range 10) x) :=
      outside.trans (tableFrame.stack_then (wire.frameSlots signed b writtenRoom.2 (by
        intro v member _ _
        obtain ⟨i, canon, eq⟩ := mapped v member
        exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
          rw [eq]
          exact (b.slot_hdr_info_of_unchanged canon (header8 i canon)).2.2.1⟩)))
    have outsideCommit : AgaveAuto.AccountFrame c (commitTx c metas signers t)
        (fun k => ∃ i : Fin 10, k = b.key i) :=
      AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl totalFrame
        (AgaveAuto.SlotsAvoid.union
          (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩))
          (AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)))
    have others := deposit_other_accounts b nd headers before outsideCommit (fun j writable => by
      rcases deposit_slot_effects b j wire signed frame writtenRoom.2 writable header8 mapped
        programWindow direct facts with ⟨read, bytes⟩ | foreign
      · exact Or.inl ⟨read, (slotClean j).trans bytes⟩
      · exact Or.inr foreign)
    have pClean := tableClean poolMem
    have rClean := tableClean recMem
    refine ⟨⟨rb8.1.trans (congrArg UInt64.toNat (pClean.readU64 poolMem (by decide)).symm),
      rb8.2.1.trans (congrArg UInt64.toNat (rClean.readU64 recMem (by decide)).symm),
      rb8.2.2.1.trans (congrArg UInt64.toNat (rClean.readU64 recMem (by decide)).symm),
      rb8.2.2.2.1.trans (rClean.readU32 recMem (by decide)).symm,
      rb8.2.2.2.2.1.trans (rClean.readPubkey recMem (by decide)).symm,
      rb8.2.2.2.2.2.trans (congrArg UInt64.toNat (pClean.readU64 poolMem (by decide)).symm)⟩,
      p, (facts.1 1 wr recOwner).1, (slotClean 0).trans pf, others⟩
  · cases run
    have p := (TxCommitFrame.readback_of_header wp (headers 0 (nd 0))).1
    have r := (TxCommitFrame.readback_of_header wr (headers 1 (nd 1))).1
    exact ⟨ins_liquidity_commit_readback p r poolSize recSize (fun _ _ => rfl) (fun _ _ => rfl),
      p, r, (fun _ _ => rfl), deposit_other_accounts (pool := pool) b nd headers before
        (AgaveAuto.accountFrame_of_avoid b.hB (pid := progId) rfl outside
          (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (fun i _ => ⟨i, rfl⟩)))
        (fun j writable => Or.inl ⟨(TxCommitFrame.readback_of_header writable (headers j (nd j))).1,
          fun _ _ => rfl⟩)⟩
open MathSpecs
open LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)
def CfgEq (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
theorem withdraw_mulDiv_linked (a b d q : UInt64) (s t : SvmState)
    (run : Math.mulDiv64 a b d s = .ok q t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  rcases MathSpecs.mulDiv64_state_eq a b d q s t run with rfl | rfl
  all_goals rfl
theorem withdraw_getClock_linked {s t : SvmState} {slot : UInt64}
    (room : 41 ≤ s.stackSp.toNat) (run : LeanSVM.getClockSlot s = .ok slot t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  svm_symexec run using [sysGetClock]
  all_goals try exact Nat.le_trans (by decide) room
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    exact hs₁ ▸ rfl
  · split at hclock
    · cases hclock
    · cases hclock
      exact hs₁ ▸ rfl
theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h
end Percolator.Verify.AbstractShareLedgerInsWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsWithdraw."

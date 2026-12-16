import Percolator.Verify.AbstractSameSlotPoolInsCpi
import Percolator.Verify.AbstractShareLedgerInsDepositE

/-!
Pre-CPI field, slot, write-table, and market-check helpers for `InsuranceModule`
Op 1 (`Deposit`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsDepHelper

open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns AbstractShareLedgerOps AbstractShareLedgerIns TypedInsCpiForward
open Percolator.Verify.AbstractSameSlotPoolTypes AbstractSameSlotPoolInsRequest AbstractSameSlotPoolInsCpiHelper
open WireAuto.CpiBufAuto (inAccMem)

/-- Post-commit field readbacks for a successful `InsuranceModule.handleDeposit`. -/
structure InsDepReadback (p : Pool) (c post : Chain) where
  poolKey : Pubkey
  recKey : Pubkey
  recSize : (c.acctOrEmpty recKey).data.size = InsRecOff.size.toNat
  recOwner : (c.acctOrEmpty recKey).owner = p.program
  poolCool : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.cooldownSlots.toNat
  poolDelay : byteArrayReadU64 (post.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat =
    byteArrayReadU64 (c.acctOrEmpty poolKey).data InsPoolOff.withdrawDelaySlots.toNat
  poolKind : byteArrayRead (post.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat =
    byteArrayRead (c.acctOrEmpty poolKey).data InsPoolOff.poolKind.toNat
  poolMagic : byteArrayReadU32 (post.acctOrEmpty poolKey).data InsPoolOff.magic.toNat = MAGIC_INS_POOL
  recPostMagic : byteArrayReadU32 (post.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT
  recPostPool : byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey
  recPostLast : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.lastDepositSlot.toNat = c.slot
  recPostPending : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.pendingWithdrawShares.toNat
  recPostUnlock : byteArrayReadU64 (post.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat =
    if byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat == 0 then 0
    else byteArrayReadU64 (c.acctOrEmpty recKey).data InsRecOff.withdrawUnlockSlot.toNat
  recOwnerEq : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat ≠ 0 →
    byteArrayReadPubkey (post.acctOrEmpty recKey).data InsRecOff.owner.toNat =
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.owner.toNat
  recPre : byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = 0 ∨
    (byteArrayReadU32 (c.acctOrEmpty recKey).data InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
      byteArrayReadPubkey (c.acctOrEmpty recKey).data InsRecOff.pool.toNat = poolKey)
  otherRec : ∀ r, r ≠ poolKey → r ≠ recKey → receipt p post r = receipt p c r
  otherPool : p.key ≠ poolKey → p.key ≠ recKey → (c.acctOrEmpty p.key).owner = p.program →
    timing p post = timing p c ∧
      byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
        byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat

theorem ins_dep_nav_slot_linked {kind : UInt8} {p : Ptr} {s t : SvmState} {nav : UInt64}
    (room : 8 ≤ s.stackSp.toNat) (run : depositNav kind p s = .ok nav t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold depositNav at run
  svm_symexec +split run
  all_goals try exact room
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  · subst t
    exact ⟨rfl, rfl⟩

theorem ins_dep_price_slot_linked {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if total == 0 then do
        SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
        let nt ← checkedAdd64 nav amount
        pure (amount - DEAD_INS_SHARES, nt)
      else do
        SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
        let m ← Math.mulDiv64 amount total nav
        SolanaM.require (decide (m > 0)) PErr.invalidParams
        let nt ← checkedAdd64 total m
        pure (m, nt)) s = .ok (minted, newTotal) t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  svm_symexec +split run
  all_goals try exact room
  · subst t
    exact ⟨rfl, rfl⟩
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩

theorem ins_dep_init_extra {a : InsLiquidityAccounts} {s t : SvmState}
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (init : (if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
        CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
        storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
        pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
      else do
        SolanaM.require (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
        s = .ok () t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
        (if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot)) ∧
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) ≠ 0 → t = s) ∧
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 ∨
        (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
          readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool)) := by
  split at init
  · rename_i hfresh
    svm_symexec init
    have hz := zeroWords_slot_linked _ _ _ (by assumption)
    have hunlockZero := readU64_zero_of_span receiptSpan (off := InsRecOff.withdrawUnlockSlot) (by decide)
      (zeroWords_span receiptSpan (by decide) (by assumption)).1
    have hc1 : s₃.slot = s₂.slot ∧ s₃.linkedCalleeProgs = s₂.linkedCalleeProgs := by
      cases hcopy
      exact ⟨rfl, rfl⟩
    have hc2 : t.slot = s₃.slot ∧ t.linkedCalleeProgs = s₃.linkedCalleeProgs := by
      cases hcopy_1
      exact ⟨rfl, rfl⟩
    have hm : s₂.slot = s₁.slot ∧ s₂.linkedCalleeProgs = s₁.linkedCalleeProgs := hs₂ ▸ ⟨rfl, rfl⟩
    refine ⟨hc2.1.trans (hc1.1.trans (hm.1.trans hz.1)), hc2.2.trans (hc1.2.trans (hm.2.trans hz.2)), ?_,
      fun hne => False.elim (hne (beq_iff_eq.mp hfresh)), Or.inl (beq_iff_eq.mp hfresh)⟩
    simp only [hfresh, ite_true]
    rw [← hunlockZero]
    svm_pres_close
  · rename_i hexist
    svm_symexec init
    subst t
    refine ⟨rfl, rfl, ?_, fun _ => rfl, Or.inr ⟨hreq, hreq_1⟩⟩
    simp only [hexist, Bool.false_eq_true, ite_false]

theorem ins_dep_writes_spec {a : InsLiquidityAccounts} {initialized written : SvmState}
    {minted newTotal : UInt64} {accs : Ptr}
    (room : MathSpecs.StackRoom initialized 97)
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (writes : (do
        let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
        let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
        let newShares ← checkedAdd64 oldShares minted
        let slot ← InsuranceModule.getClockSlot
        storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
        storeU64 a.receipt.dataPtr InsRecOff.shares newShares
        storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
        storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
        storeU64 a.receipt.dataPtr InsRecOff.minShares
          (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
        let accs ← stackAlloc 56
        storeU64 accs 0 a.dex
        storeU64 accs 8 a.market
        storeU64 accs 16 a.owner
        storeU64 accs 24 a.token
        storeU64 accs 32 a.mint
        storeU64 accs 40 a.vault
        storeU64 accs 48 a.tokenProgram
        pure accs) initialized = .ok accs written) :
    (written.readU64 (a.receipt.dataPtr + InsRecOff.lastDepositSlot) = initialized.slot ∧
      written.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
        initialized.readU64 (a.receipt.dataPtr + InsRecOff.withdrawUnlockSlot) ∧
      written.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots) =
        initialized.readU64 (a.pool.dataPtr + InsPoolOff.cooldownSlots) ∧
      written.readU8 (a.pool.dataPtr + InsPoolOff.poolKind) =
        initialized.readU8 (a.pool.dataPtr + InsPoolOff.poolKind) ∧
      written.readU32 (a.pool.dataPtr + InsPoolOff.magic) =
        initialized.readU32 (a.pool.dataPtr + InsPoolOff.magic) ∧
      readPubkey written (a.receipt.dataPtr + InsRecOff.owner) =
        readPubkey initialized (a.receipt.dataPtr + InsRecOff.owner)) ∧
    written.linkedCalleeProgs = initialized.linkedCalleeProgs ∧
      (written.readU64 (accs + 0) = a.dex ∧ written.readU64 (accs + 8) = a.market ∧
        written.readU64 (accs + 16) = a.owner ∧ written.readU64 (accs + 24) = a.token ∧
        written.readU64 (accs + 32) = a.mint ∧ written.readU64 (accs + 40) = a.vault ∧
        written.readU64 (accs + 48) = a.tokenProgram) := by
  obtain ⟨roomLo, roomHi⟩ := room
  svm_symexec writes using [ins_clock_step]
  subst accs
  have hln : written.linkedCalleeProgs = initialized.linkedCalleeProgs := by
    rw [hinitialized₁₅, hinitialized₁₄, hinitialized₁₃, hinitialized₁₂, hinitialized₁₁,
      hinitialized₁₀, hinitialized₉, hinitialized₈, hinitialized₇, hinitialized₆, hinitialized₅,
      hinitialized₄, hinitialized₃, hinitialized₂]
    exact hgetClockSlot_1
  exact ⟨⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close⟩, hln,
    ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩⟩

theorem ins_dep_market_checked {input : Ptr} {s t : SvmState} {a : InsLiquidityAccounts} {kind : UInt8}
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

theorem ins_dep_cpi_decode {s t : SvmState}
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
      SignedCpiCallSpec L.call u t ∧ CpiStaging.CfgKept s u ∧ u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 560 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ (560 : UInt64).toNat)
    (show 7 ≤ 255 from by decide) (show 7 ≤ 255 from by decide)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) program op amount bg fit mems
      rfl rfl rfl (by decide) (show 40 + 16 * 7 ≤ 544 from by decide)
      (show 152 + 56 * 7 ≤ 544 from by decide) (by decide)
  unfold cpiDepositInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, table.1, table.2.1, table.2.2.1, table.2.2.2.1,
    table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  cases alloc.symm.trans allocRun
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
  cases hOp.symm.trans before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  cases hM.symm.trans before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  cases hI.symm.trans before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  cases hX.symm.trans before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  exact ⟨u, wire, signed, cfg, (List.cons.inj payload).1,
    ins_cpi_step_frame (Nat.le_trans (Nat.le_of_eq bg.bNat) (Nat.sub_le _ _)) wire signed scratch⟩

end Percolator.Verify.AbstractSameSlotPoolInsDepHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsDepHelper."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsDepHelper.ins_dep_init_extra
#print axioms Percolator.Verify.AbstractSameSlotPoolInsDepHelper.ins_dep_writes_spec
#print axioms Percolator.Verify.AbstractSameSlotPoolInsDepHelper.ins_dep_cpi_decode

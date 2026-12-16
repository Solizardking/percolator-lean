import Percolator.Verify.AbstractShareLedgerInsB
namespace Percolator.Verify.AbstractShareLedgerIns
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
theorem deposit_slots_avoid_of {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    (dirty : Pubkey → Prop) (h0 : dirty (b.key 0)) (h1 : dirty (b.key 1)) : AgaveAuto.SlotsAvoid c metas signers dirty
      (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
        inSpan (b.dataPtr 1) InsRecOff.size x) := by
  refine (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [0, 1]) fun i m => ?_).mono
    fun x hit => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with h | h
    · exact (Fin.ext h : i = 0) ▸ h0
    · exact (Fin.ext h : i = 1) ▸ h1
  · rcases hit with h | h
    · exact ⟨0, by simp, poolCanonical, h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by omega) _)⟩
    · exact ⟨1, by simp, receiptCanonical, h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by omega) _)⟩
/-- NAV computation may spill a quotient to the stack but leaves account bytes and the callback intact. -/
theorem ins_deposit_nav_frame {kind : UInt8} {base : Ptr} {s t : SvmState} {nav : UInt64}
    (room : LeanSVM.Verify.MathSpecs.StackRoom s 8) (run : depositNav kind base s = .ok nav t) :
    LeanSVM.Verify.MathSpecs.StackStep s t 8 ∧ SymExec.SymFrame (fun _ => False) s t ∧ t.cpiHandler = s.cpiHandler := by
  unfold depositNav at run
  svm_symexec +split run
  · have spec := LeanSVM.Verify.MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (LeanSVM.Verify.MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2⟩
  · subst t
    exact ⟨.refl _ _, .refl _ _, rfl⟩
/-- Successful share pricing supplies the natural-number equations used by the ledger algebra. -/
theorem ins_deposit_pricing {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : LeanSVM.Verify.MathSpecs.StackRoom s 8)
    (run : (if total == 0 then do
        SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
        let next ← checkedAdd64 nav amount
        pure (amount - DEAD_INS_SHARES, next)
      else do
        SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
        let minted ← Math.mulDiv64 amount total nav
        SolanaM.require (decide (minted > 0)) PErr.invalidParams
        let next ← checkedAdd64 total minted
        pure (minted, next)) s = .ok (minted, newTotal) t) :
    LeanSVM.Verify.MathSpecs.StackStep s t 8 ∧
      SymExec.SymFrame (fun _ => False) s t ∧
      t.cpiHandler = s.cpiHandler ∧ ((total.toNat = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧
          minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧ newTotal.toNat = nav.toNat + amount.toNat) ∨
        (0 < total.toNat ∧ newTotal.toNat = total.toNat + minted.toNat)) := by
  svm_symexec +split run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    subst t
    have positive := UInt64.lt_iff_toNat_lt.mp hreq
    exact ⟨.refl _ _, .refl _ _, rfl, Or.inl ⟨congrArg UInt64.toNat hc, positive,
      u64_sub_toNat_noWrap (Nat.le_of_lt positive), u64_add_toNat_noWrap hadd⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    have spec := LeanSVM.Verify.MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (LeanSVM.Verify.MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
      Or.inr ⟨Nat.pos_of_ne_zero (fun zero => hc (UInt64.toNat_inj.mp zero)), u64_add_toNat_noWrap hadd⟩⟩
private theorem cursor_step {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix progId n) {i : Nat} (hi : i < n) {p q : AccountView} (hp : p = b.slotPtr i)
    (step : AccountView.nextCursor p (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok q (serializeTxWithCpi c metas signers ix progId hCpi)) :
    q = b.slotPtr (i + 1) := by
  subst p
  exact (SvmStep.ok.inj ((b.nextCursor_at_cpi hCpi (Nat.lt_of_lt_of_le hi b.hLen)).symm.trans step)).1.symm
open Percolator.Verify.TypedModuleMathAndIns in
/-- The admitted ten-account cursor prefix determines a bundle, even with an unparsed suffix. -/
theorem deposit_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : InsLiquidityAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (admission : InsLiquidityAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, (∀ i, b.nonDup i = true) ∧ a.pool = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧ a.dex = b.slotPtr 3 ∧ a.market = b.slotPtr 4 ∧
      a.token = b.slotPtr 5 ∧ a.mint = b.slotPtr 6 ∧ a.vault = b.slotPtr 7 ∧ a.tokenProgram = b.slotPtr 8 ∧
      a.core = b.slotPtr 9 ∧
      a.program = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed.1)).1
  have count : 10 ≤ metas.length := by
    have lower := admission.parsed.2.1
    have countEq := congrArg Prod.fst parsedEq
    dsimp only at countEq
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at lower
    simpa only [txAccSpecs_length] using lower
  let b : TxSlotBundle c metas signers ix progId 10 := mkCanonBundle bounds count
  have e0 : a.pool = b.slotPtr 0 := (congrArg (·.2.1) parsedEq).symm
  have ep : a.program = b.progIdPtr := (congrArg (·.2.2.2) parsedEq).symm
  obtain ⟨_, _, _, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := admission.parsed
  have e1 := cursor_step b (by omega) e0 c0
  have e2 := cursor_step b (by omega) e1 c1
  have e3 := cursor_step b (by omega) e2 c2
  have e4 := cursor_step b (by omega) e3 c3
  have e5 := cursor_step b (by omega) e4 c4
  have e6 := cursor_step b (by omega) e5 c5
  have e7 := cursor_step b (by omega) e6 c6
  have e8 := cursor_step b (by omega) e7 c7
  have e9 := cursor_step b (by omega) e8 c8
  refine ⟨b, fun i => ?_, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩
  have member : b.slotPtr i.val ∈ [a.pool, a.receipt, a.owner, a.dex, a.market,
      a.token, a.mint, a.vault, a.tokenProgram, a.core] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp
  have nd := nonDup_of_marker_on_validInput valid
    (txAccSpecs_length (c := c) (metas := metas) (signers := signers) ▸ Nat.lt_of_lt_of_le i.isLt count)
    ((AccountView.requireNonDup_ok_iff ..).mp (admission.canonical _ member)).1
  simpa only [b, mkCanonBundle, Bool.not_eq_true'] using nd
/-- Whole-account frames retain the ledger fields, including receipt authentication and the queue. -/
theorem ins_liquidity_field_frame {s t : SvmState} {p r : Ptr}
    (poolSpan : SpanValid p InsPoolOff.size) (receiptSpan : SpanValid r InsRecOff.size)
    (poolFrame : AccMemUnchanged s t p InsPoolOff.size) (receiptFrame : AccMemUnchanged s t r InsRecOff.size) :
    t.readU64 (p + InsPoolOff.totalShares) = s.readU64 (p + InsPoolOff.totalShares) ∧
      t.readU64 (r + InsRecOff.shares) = s.readU64 (r + InsRecOff.shares) ∧
      t.readU64 (r + InsRecOff.pendingWithdrawShares) = s.readU64 (r + InsRecOff.pendingWithdrawShares) ∧
      t.readU32 (r + InsRecOff.magic) = s.readU32 (r + InsRecOff.magic) ∧
      readPubkey t (r + InsRecOff.pool) = readPubkey s (r + InsRecOff.pool) ∧
      t.readU64 (p + InsPoolOff.withdrawDelaySlots) = s.readU64 (p + InsPoolOff.withdrawDelaySlots) := by
  exact ⟨(poolFrame.readU64 poolSpan (by decide)).symm,
    (receiptFrame.readU64 receiptSpan (by decide)).symm,
    (receiptFrame.readU64 receiptSpan (by decide)).symm,
    (receiptFrame.readU32 receiptSpan (by decide)).symm,
    (receiptFrame.readPubkey receiptSpan (by decide)).symm,
    (poolFrame.readU64 poolSpan (by decide)).symm⟩
/-- Commit readback retains all five liquidity fields and the withdrawal delay after a framed suffix. -/
theorem ins_liquidity_commit_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas signers ix progId n} {pi ri : Fin n} {s t : SvmState}
    (poolRead : TxCommitFrame.SlotReadback b t pi) (receiptRead : TxCommitFrame.SlotReadback b t ri)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct pi).data.size)
    (receiptSize : InsRecOff.size.toNat ≤ (b.acct ri).data.size)
    (poolFrame : AccMemUnchanged s t (b.dataPtr pi.val) InsPoolOff.size)
    (receiptFrame : AccMemUnchanged s t (b.dataPtr ri.val) InsRecOff.size) :
    let post := commitTx c metas signers t
    insTotalShares post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.totalShares)).toNat ∧
      insSharesOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.shares)).toNat ∧
      insPendingOf post (b.key ri) = (s.readU64 (b.dataPtr ri.val + InsRecOff.pendingWithdrawShares)).toNat ∧
      byteArrayReadU32 (post.acctOrEmpty (b.key ri)).data InsRecOff.magic.toNat =
        s.readU32 (b.dataPtr ri.val + InsRecOff.magic) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key ri)).data InsRecOff.pool.toNat =
        readPubkey s (b.dataPtr ri.val + InsRecOff.pool) ∧
      insDelayOf post (b.key pi) = (s.readU64 (b.dataPtr pi.val + InsPoolOff.withdrawDelaySlots)).toNat := by
  have mkSpan {i : Fin n} {sz : UInt64} (rd : TxCommitFrame.SlotReadback b t i)
      (fit : sz.toNat ≤ (b.acct i).data.size) : SpanValid (b.dataPtr i.val) sz :=
    ⟨rd.span_valid.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left fit _) rd.span_valid.2⟩
  obtain ⟨total, shares, pending, magic, binding, delay⟩ :=
    ins_liquidity_field_frame (mkSpan poolRead poolSize) (mkSpan receiptRead receiptSize) poolFrame receiptFrame
  exact ⟨congrArg UInt64.toNat
      ((TxForward.commitSlot_readU64 poolRead (Nat.le_trans (by decide) poolSize)).trans total), congrArg UInt64.toNat
      ((TxForward.commitSlot_readU64 receiptRead (Nat.le_trans (by decide) receiptSize)).trans shares),
    congrArg UInt64.toNat
      ((TxForward.commitSlot_readU64 receiptRead (Nat.le_trans (by decide) receiptSize)).trans pending),
    (TxForward.commitSlot_readU32 receiptRead (Nat.le_trans (by decide) receiptSize)).trans magic,
    (TxForward.commitSlot_readPubkey receiptRead (Nat.le_trans (by decide) receiptSize)).trans binding,
    congrArg UInt64.toNat ((TxForward.commitSlot_readU64 poolRead (Nat.le_trans (by decide) poolSize)).trans delay)⟩
/-- Core liquidity opcodes cannot execute as SPL instructions against a non-82B market account. -/
theorem ins_liquidity_spl_rejects {mem : UInt64 → UInt8} {call : CpiInvocation}
    (token : isSplTokenV1Inv mem call) (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨ mem call.dataPtr = 24 ∨ mem call.dataPtr = 25)
    (mintNot82 : ∀ src mnt rest', resolveDefaultCpiInfos mem call = some (src :: mnt :: rest') → mnt.dataLen ≠ 82) :
    defaultCpiHandler mem call = (1, mem) := by
  obtain ⟨w0, w1, w2, w3⟩ := token
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem call with
  | none => rfl
  | some resolved =>
    rcases opcode with opcode | opcode | opcode | opcode
    · simp [w0, w1, w2, w3, length, opcode, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
      match resolved with
      | [] | [_] | [_, _] => rfl
      | src :: mnt :: _ :: _ =>
        have hNe : mnt.dataLen ≠ 82 := mintNot82 src mnt _ hRes
        simp [hNe]
    · simp [w0, w1, w2, w3, length, opcode, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
    · simp [w0, w1, w2, w3, length, opcode, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
    · simp [w0, w1, w2, w3, length, opcode, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3]
/-- A nine-byte Core liquidity call cannot be interpreted as System transfer, allocate, or assign. -/
theorem ins_liquidity_system_rejects {mem : UInt64 → UInt8} {call : CpiInvocation}
    (system : isSystemProgInv mem call) (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨ mem call.dataPtr = 24 ∨ mem call.dataPtr = 25) :
    defaultCpiHandler mem call = (1, mem) := by
  have notByte (v : UInt32) (hv : v.toUInt8 ≠ 8 ∧ v.toUInt8 ≠ 9 ∧ v.toUInt8 ≠ 24 ∧ v.toUInt8 ≠ 25) :
      (memReadU32 mem call.dataPtr == v) = false := beq_false_of_ne fun eq => by
    have small := (congrArg UInt32.toUInt8 eq).symm.trans (u32_byte0 ..)
    rcases opcode with op | op | op | op
    all_goals rw [op] at small
    all_goals first | exact hv.1 small | exact hv.2.1 small | exact hv.2.2.1 small | exact hv.2.2.2 small
  change ((memReadU64 mem call.progKeyPtr ||| memReadU64 mem (call.progKeyPtr + 8) |||
    memReadU64 mem (call.progKeyPtr + 16) ||| memReadU64 mem (call.progKeyPtr + 24)) == 0) = true at system
  unfold defaultCpiHandler
  cases resolveDefaultCpiInfos mem call with
  | none => rfl
  | some resolved =>
    simp [system, length, notByte 1 (by decide), notByte 2 (by decide)]
/-- Successful Core liquidity callbacks target neither canonical System nor SPL Token v1. -/
theorem ins_liquidity_cpi_external {progId : Pubkey} {h : VerifyCpiHandler}
    {mem proposed : UInt64 → UInt8} {call : CpiInvocation}
    (env : CpiAgaveStrict progId h) (run : h mem call = (0, proposed)) (length : call.dataLen = 9)
    (opcode : mem call.dataPtr = 8 ∨ mem call.dataPtr = 9 ∨ mem call.dataPtr = 24 ∨ mem call.dataPtr = 25)
    (mintNot82 : ∀ src mnt rest', resolveDefaultCpiInfos mem call = some (src :: mnt :: rest') → mnt.dataLen ≠ 82) :
    ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call := by
  constructor
  · intro token
    rw [env.policy.1 mem call (Or.inl token), ins_liquidity_spl_rejects token length opcode mintNot82] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  · intro system
    rw [env.policy.1 mem call (Or.inr system), ins_liquidity_system_rejects system length opcode] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
/-- Every opcode except deposit and withdrawal already preserves a complete ledger. -/
theorem ins_compiled_nonliquidity_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (opcode : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 1 ∧ byteArrayRead ix 0 ≠ 2))
    (inv : InsShareLedgerInv progId pool keys dead c) : ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · exact ⟨keys, (ins_compiled_invalid_eq bounds (Or.inl short)).symm ▸ inv⟩
  have nonempty : 0 < ix.size := by omega
  have excluded := opcode.resolve_left short
  by_cases init : byteArrayRead ix 0 = 0
  · exact ⟨keys, ins_compiled_init_preserves bounds env.policy nonempty init inv⟩
  by_cases close : byteArrayRead ix 0 = 3
  · exact let ⟨keys', _, l⟩ := ins_compiled_close_preserves bounds nonempty close inv
      ⟨keys', l⟩
  by_cases request : byteArrayRead ix 0 = 4
  · exact ⟨keys, ins_compiled_request_preserves bounds nonempty request inv⟩
  by_cases cancel : byteArrayRead ix 0 = 5
  · exact ⟨keys, ins_compiled_cancel_preserves bounds nonempty cancel inv⟩
  have hne (k : UInt8) (n : Nat) (hk : k.toNat = n) (h : byteArrayRead ix 0 ≠ k) :
      (byteArrayRead ix 0).toNat ≠ n := fun eq => h (UInt8.toNat_inj.mp (eq.trans hk.symm))
  have unsupported : 6 ≤ (byteArrayRead ix 0).toNat := by
    have := hne 0 0 rfl init
    have := hne 1 1 rfl excluded.1
    have := hne 2 2 rfl excluded.2
    have := hne 3 3 rfl close
    have := hne 4 4 rfl request
    have := hne 5 5 rfl cancel
    omega
  exact ⟨keys, (ins_compiled_invalid_eq bounds (Or.inr unsupported)).symm ▸ inv⟩
/-- Step assembly isolates precisely the two outstanding compiled liquidity refinements. -/
theorem ins_compiled_step_preserves_of_liquidity {progId pool : Pubkey}
    (liquidity : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
      {ix : ByteArray} {hCpi : VerifyCpiHandler} {keys : List Pubkey} {dead : Nat},
      AgaveTxBounds c metas signers ix → CpiAgaveStrict progId hCpi → progId ≠ splTokenProgId →
      0 < ix.size → (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2) → InsShareLedgerInv progId pool keys dead c →
      ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧ (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (step : InsCompiledStepNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  cases step with
  | execute metas signers ix hCpi bounds env tokenDistinct =>
    by_cases short : ix.size = 0
    · exact ⟨keys, dead, (ins_compiled_invalid_eq bounds (Or.inl short)).symm ▸ inv, Or.inr rfl⟩
    by_cases deposit : byteArrayRead ix 0 = 1
    · exact liquidity bounds env tokenDistinct (by omega) (Or.inl deposit) inv
    by_cases withdraw : byteArrayRead ix 0 = 2
    · exact liquidity bounds env tokenDistinct (by omega) (Or.inr withdraw) inv
    exact let ⟨keys', l⟩ :=
      ins_compiled_nonliquidity_preserves bounds env (Or.inr ⟨deposit, withdraw⟩) inv
      ⟨keys', dead, l, Or.inr rfl⟩
  | external _ different _ _ _ run => exact ⟨keys, dead, ins_external_preserves different run inv, Or.inr rfl⟩
  | frame accounts => exact ⟨keys, dead, ins_frame_preserves accounts inv, Or.inr rfl⟩
/-- Trace induction propagates the exact dead-share amount after the virgin phase. -/
theorem ins_compiled_trace_preserves_of_step {progId pool : Pubkey}
    (preserves : ∀ {c c' : Chain} {keys : List Pubkey} {dead : Nat},
      InsCompiledStepNoSelf progId c c' → InsShareLedgerInv progId pool keys dead c →
      ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | snoc _ step ih =>
    obtain ⟨middleKeys, middleDead, middle, fixed⟩ := ih
    obtain ⟨finalKeys, finalDead, final, nextFixed⟩ := preserves step middle
    exact ⟨finalKeys, finalDead, final, fixed.elim Or.inl (fun eq => eq ▸ nextFixed)⟩
end Percolator.Verify.AbstractShareLedgerIns
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerIns."

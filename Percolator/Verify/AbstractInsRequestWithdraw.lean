import Percolator.Verify.AbstractInsRequestClose
import Percolator.Verify.AbstractInsWithdrawExists
import Percolator.Verify.AbstractReduceOnlySeq
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.DispatchFrameTactic

namespace Percolator.Verify.AbstractInsRequestCloseExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.DispatchFrameTactic
open Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractReduceOnlySeq (seq seq_pure)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- The runtime's full live-market test, including protection against market-key reuse. -/
def reqLive (s : SvmState) (pool mkt : AccountView) : Bool :=
  decide (readPubkey s mkt.ownerPtr = readPubkey s (pool.dataPtr + InsPoolOff.percolatorProg)) &&
    (s.readU64 (mkt + ABI.accDataLenOffset) >= MktOff.size) &&
    (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET) &&
    (s.readU64 (mkt.dataPtr + MktOff.marketId) ==
      s.readU64 (pool.dataPtr + InsPoolOff.marketId))

/-- Live insurance NAV includes fronted insurance, while buffer NAV uses the buffer word.
    Any failed live-market test prices the queued exit at zero. -/
def reqNav (s : SvmState) (kind : UInt8) (pool mkt : AccountView) : UInt64 :=
  if reqLive s pool mkt then
    if kind == 0 then
      s.readU64 (mkt.dataPtr + MktOff.insurance) + s.readU64 (mkt.dataPtr + MktOff.insFronted)
    else s.readU64 (mkt.dataPtr + MktOff.buffer)
  else 0

/-- The exact proportional cap, before any later withdrawal-time losses. -/
def reqCap (s : SvmState) (kind : UInt8) (pool mkt : AccountView)
    (ix : LeanSVM.ByteSlice) : UInt64 :=
  UInt64.ofNat ((s.readU64 (ix.ptr + 1)).toNat * (reqNav s kind pool mkt).toNat /
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)

/-- Every failed live-market guard yields an exact zero proportional cap. -/
theorem reqCap_fallback {s : SvmState} {kind : UInt8} {pool mkt : AccountView}
    {ix : LeanSVM.ByteSlice} (h : reqLive s pool mkt = false) :
    reqCap s kind pool mkt ix = 0 := by
  simp [reqCap, reqNav, h]

/-- Correct ownership, size, magic, and market ID select insurance plus fronted NAV. -/
theorem reqNav_insurance {s : SvmState} {pool mkt : AccountView}
    (h : reqLive s pool mkt = true) :
    reqNav s 0 pool mkt =
      s.readU64 (mkt.dataPtr + MktOff.insurance) + s.readU64 (mkt.dataPtr + MktOff.insFronted) := by
  simp [reqNav, h]

/-- Buffer pools select the buffer word under the same live-market guards. -/
theorem reqNav_buffer {s : SvmState} {pool mkt : AccountView}
    (h : reqLive s pool mkt = true) :
    reqNav s 1 pool mkt = s.readU64 (mkt.dataPtr + MktOff.buffer) := by
  simp [reqNav, h]

/-- Hypotheses for `handleRequestWithdrawK_exists`: parsed input, handler guards,
    checked NAV/cap/unlock arithmetic, stack room, and the receipt/pool layout. -/
structure ReqHyps (s : SvmState) (kind : UInt8) (input : Ptr)
    (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict4 input PErr.aliasedAccounts s =
    .ok (pool, receipt, owner, mkt, ix, progId) s
  ixLen : (ix.len >= 9) = true
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownPool : decide (readPubkey s pool.ownerPtr = readPubkey s progId) = true
  lenPool : (s.readU64 (pool + ABI.accDataLenOffset) >= InsPoolOff.size) = true
  magPool : (s.readU32 (pool.dataPtr + InsPoolOff.magic) == MAGIC_INS_POOL) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magRec : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  poolKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.pool) =
    readPubkey s pool.keyPtr) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  reqPos : (s.readU64 (ix.ptr + 1) > 0) = true
  delayPos : (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0) = true
  mktKey : decide (readPubkey s mkt.keyPtr =
    readPubkey s (pool.dataPtr + InsPoolOff.market)) = true
  totPos : (s.readU64 (pool.dataPtr + InsPoolOff.totalShares) > 0) = true
  reqLe : (s.readU64 (ix.ptr + 1) <=
    s.readU64 (receipt.dataPtr + InsRecOff.shares)) = true
  pend0 : (s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) == 0) = true
  fitNav : reqLive s pool mkt = true → kind = 0 →
    (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
      (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat < 2 ^ 64
  fitCap : (s.readU64 (ix.ptr + 1)).toNat * (reqNav s kind pool mkt).toNat /
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat < 2 ^ 64
  fitUnlock : s.slot.toNat +
    (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64
  room : StackRoom s 49
  align : s.stackSp.toNat % 8 = 0
  layRec : inAccMem receipt.dataPtr 136
  layTot : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8
  disjTot : (pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (pool.dataPtr + InsPoolOff.totalShares).toNat

/-- Post-state of `handleRequestWithdraw`: the queued exit fields are set, the pool
    total and the receipt share balance are unchanged. -/
def ReqPost (s s1 : SvmState) (kind : UInt8) (pool receipt mkt : AccountView)
    (ix : LeanSVM.ByteSlice) : Prop :=
  MemStackOr s s1 (inSpan receipt.dataPtr InsRecOff.size) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
    s.readU64 (ix.ptr + 1) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot) = s.slot ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
    s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = reqCap s kind pool mkt ix ∧
  s1.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.shares) =
    s.readU64 (receipt.dataPtr + InsRecOff.shares)

private theorem readOtherWord {st : SvmState} {b k j v : UInt64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ n) (hj : j.toNat + 8 ≤ n) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  have : (8 : UInt64).toNat = 8 := rfl
  omega

theorem handleRequestWithdrawK_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : ReqHyps s kind input pool receipt owner mkt ix progId) :
    ∃ s1, handleRequestWithdrawK kind input s = .ok () s1 ∧
      ReqPost s s1 kind pool receipt mkt ix := by
  obtain ⟨hp, hix, hwR, hsO, hoP, hlP, hmP, hoR, hlR, hmR, hpK, hoK, hreq, hdel, hmK,
    htot, hle, hpend, hnavFit, hbound, hfit, hroom, halign, hlayR, hlayT, hdT⟩ := H
  unfold handleRequestWithdrawK
  show ∃ u, _ ∧ _
  repeat svm_fwd_step using [fwd_of_eq hp]
  have distribute {α β : Type} (c : Bool) (a b : SolanaM α) (f : α → SolanaM β) :
      (if c then a >>= f else b >>= f) = ((if c then a else b) >>= f) := by
    cases c
    all_goals rfl
  rw [distribute]
  change ∃ u, ((if reqLive s pool mkt then requestNav kind mkt.dataPtr else pure 0) >>= _) s =
    .ok () u ∧ _
  have navRun : (if reqLive s pool mkt then requestNav kind mkt.dataPtr else pure 0) s =
      .ok (reqNav s kind pool mkt) s := by
    cases hn : reqLive s pool mkt
    · simp [hn, reqNav, pure, SolanaM.pure]
    · simp only [reqNav, hn, ↓reduceIte]
      unfold requestNav
      by_cases hk : kind = 0
      · subst kind
        simp only [BEq.rfl, ↓reduceIte]
        exact bind_step (fwd_loadU64 _ _ s).run
          (bind_step (fwd_loadU64 _ _ s).run
            (fwd_checkedAdd64 _ _ s (hnavFit hn rfl)).run)
      · simp only [show (kind == 0) = false from by simp [hk]]
        exact (fwd_loadU64 _ _ s).run
  rw [bind_same navRun]
  have h2 := hlayR.2
  have hT := hlayT.2
  have htotN : s.readU64 (pool.dataPtr + InsPoolOff.totalShares) ≠ 0 := fun hz => by
    simp [hz] at htot
  obtain ⟨r, t, cert, valMul, hspMul⟩ :=
    fwd_mulDiv64 (s.readU64 (ix.ptr + 1)) (reqNav s kind pool mkt)
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)) s htotN hbound (hroom.mono (by omega))
  obtain rfl : r = reqCap s kind pool mkt ix :=
    UInt64.toNat_inj.mp (valMul.trans (UInt64.toNat_ofNat_of_lt hbound).symm)
  have hroomT : StackRoom t 41 ∧ t.stackSp.toNat % 8 = 0 := by
    unfold StackRoom
    have h41 := hroom.1
    have htop := hroom.2
    have hsub8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
      rw [show (8 : UInt64).toNat = 8 from rfl]
      omega)
    rcases hspMul with h | h
    · rw [h]
      exact ⟨⟨by omega, htop⟩, halign⟩
    · rw [h, hsub8]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  obtain ⟨cur, t2, runClock, _, memC, _, hcur, _⟩ := Run.clock hroomT.1 hroomT.2
  obtain rfl : cur = s.slot := hcur.trans cert.slotEq
  have memST2 : MemStackOr s t2 (fun _ => False) := cert.mem.trans_same memC
  let t3 := (((t2.writeU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) (s.readU64 (ix.ptr + 1))).writeU64
    (receipt.dataPtr + InsRecOff.withdrawRequestSlot) s.slot).writeU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
    (s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots))).writeU64
    (receipt.dataPtr + InsRecOff.exitCapPayout) (reqCap s kind pool mkt ix)
  obtain ⟨u3, hlog, hmem3, _⟩ := log_run EVT_INS_REQ_WITHDRAW (s.readU64 (ix.ptr + 1))
    (s.slot + s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (reqCap s kind pool mkt ix) s.slot t3
  have hRd64 : ∀ pp : Ptr, u3.readU64 pp = t3.readU64 pp :=
    fun pp => congrArg (fun m => memReadU64 m pp) hmem3
  have hTotT2 := rd64 memST2 (p := pool.dataPtr + InsPoolOff.totalShares) ⟨hlayT, fun _ _ h => h⟩
  have hSharesT2 := rd64 memST2 ⟨inAcc_sub hlayR InsRecOff.shares 8 (by decide), fun _ _ h => h⟩
  have hwSpan : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 136 →
      MemStackOr st (st.writeU64 (receipt.dataPtr + off) v)
        (inSpan receipt.dataPtr InsRecOff.size) := fun st off v ho =>
    have ha := addn hlayR off (by omega)
    (WireAuto.CpiBufAuto.memStackOr_writeU64 v (by omega)).weaken fun x hx => sub136 hlayR ho hx
  have hdisj := fun (st : SvmState) (k j v : UInt64) =>
    readOtherWord (st := st) (b := receipt.dataPtr) (k := k) (j := j) (v := v) (n := 136) (Nat.le_of_lt h2)
  have hTotW : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 136 →
      (st.writeU64 (receipt.dataPtr + off) v).readU64 (pool.dataPtr + InsPoolOff.totalShares) =
        st.readU64 (pool.dataPtr + InsPoolOff.totalShares) := fun st off v ho => by
    have eb := addn hlayR off (by omega)
    exact rdW (by omega) (by omega) (by omega)
  refine ⟨u3, bind_step cert.run (bind_step runClock (bind_step (fwd_checkedAdd64 _ _ t2 hfit).run
    (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl hlog)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hmem3]
    exact ((((memST2.weaken fun _ h => h.elim).trans_same
      (hwSpan t2 InsRecOff.pendingWithdrawShares _ (by decide))).trans_same
      (hwSpan _ InsRecOff.withdrawRequestSlot _ (by decide))).trans_same
      (hwSpan _ InsRecOff.withdrawUnlockSlot _ (by decide))).trans_same
      (hwSpan _ InsRecOff.exitCapPayout _ (by decide)) x hx
  all_goals simp (disch := decide) only [hRd64, t3, hdisj, hTotW, SvmState.readU64_writeU64_same, hTotT2, hSharesT2]

/-- Constructive existence of the public `handleRequestWithdraw` wrapper (the
    `peekPoolKind` byte selects the kind, then the `K` handler runs). -/
theorem handleRequestWithdraw_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hpeek : peekPoolKind input s = .ok kind s)
    (H : ReqHyps s kind input pool receipt owner mkt ix progId) :
    ∃ s1, handleRequestWithdraw input s = .ok () s1 ∧ ReqPost s s1 kind pool receipt mkt ix := by
  obtain ⟨s1, hK, hpost⟩ := handleRequestWithdrawK_exists H
  exact ⟨s1, bind_step hpeek hK, hpost⟩

private theorem dispatch_op_run {s : SvmState} {input : Ptr} {acc : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {n : UInt64} {op : UInt8}
    (hIx : Input.parseIxOnly input s = .ok (n, acc, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = op)
    {body : SolanaM Unit}
    (hbody : (if op == 0 then handleInitPool input
      else if op == 1 then handleDeposit input
      else if op == 2 then handleWithdraw input
      else if op == 3 then handleCloseReceipt input
      else if op == 4 then handleRequestWithdraw input
      else if op == 5 then handleCancelWithdraw input
      else SolanaM.fail PErr.invalidInstruction) = body)
    {s1 : SvmState} (hrun : body s = .ok () s1) :
    InsuranceModule.dispatch input s = .ok () s1 := by
  unfold dispatch
  rw [bind_same hIx]
  dsimp only
  rw [bind_same (AbstractInsWithdrawExists.guard hLen),
    bind_same ((fwd_loadU8 ix.ptr 0 s).run), hop, hbody]
  exact hrun

/-- Constructive existence of `dispatch` on op `3` (`CloseReceipt`). -/
theorem ins_closeReceipt_dispatch_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {n : UInt64}
    (H : CloseHyps s input receipt owner ix progId)
    (hIx : Input.parseIxOnly input s = .ok (n, receipt, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 3) :
    ∃ s1, InsuranceModule.dispatch input s = .ok () s1 ∧
      ClosePost s s1 receipt owner := by
  obtain ⟨s1, hrun, hpost⟩ := handleCloseReceipt_exists H
  exact ⟨s1, dispatch_op_run hIx hLen hop rfl hrun, hpost⟩

/-- Constructive existence of `dispatch` on op `4` (`RequestWithdraw`). -/
theorem ins_requestWithdraw_dispatch_exists {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {n : UInt64}
    (H : ReqHyps s kind input pool receipt owner mkt ix progId)
    (hpeek : peekPoolKind input s = .ok kind s)
    (hIx : Input.parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hLen : decide (ix.len ≥ 1) = true)
    (hop : s.readU8 (ix.ptr + 0) = 4) :
    ∃ s1, InsuranceModule.dispatch input s = .ok () s1 ∧
      ReqPost s s1 kind pool receipt mkt ix := by
  obtain ⟨s1, hrun, hpost⟩ := handleRequestWithdraw_exists hpeek H
  exact ⟨s1, dispatch_op_run hIx hLen hop rfl hrun, hpost⟩

end Percolator.Verify.AbstractInsRequestCloseExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsRequestCloseExists."

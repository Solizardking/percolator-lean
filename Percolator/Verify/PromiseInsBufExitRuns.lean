/-
  Percolator.Verify.PromiseInsBufExitRuns
  Forward (constructive) runs of compiled `InsuranceModule.dispatch` for `CancelWithdraw` and `RequestWithdraw`
  from any serialized state `s` (`ValidSerializedInput`), for both pool kinds. Receipt and pool bytes are read
  through the typed views `InsReceipt`/`InsPool`, and each postcondition is one record equation on the receipt.
-/
import Percolator.Verify.TypedCertifiedInsuranceModule

namespace Percolator.Verify.PromiseInsBufExitRuns

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame TxForward
open LeanSVM.Compiler.SourceSimulation (stepState)
open Percolator.InsuranceModule
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)
open Percolator.Verify.TypedCertifiedElfBridge (OpcodeInput)

/-- Typed view of the 136-byte `InsReceipt` account (`InsRecOff`). -/
svm_struct InsReceipt where
  | magic : u32 @ 0
  | bucket : u32 @ 4
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

/-- Typed view of the `InsPool` fields the exit handlers read (`InsPoolOff`, 168 bytes). -/
svm_struct InsPool where
  | magic : u32 @ 0
  | kind : u8 @ 5
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | market : pubkey @ 88
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- The pool-kind byte as a field of the typed view (stated once on an abstract state). -/
theorem pool_kind (s : SvmState) (p : Ptr) : s.readU8 (p + InsPoolOff.poolKind) = (InsPool.read s p).kind := rfl

/-- The module's own clock read as an exact certificate on its `stepState`, with the stack pointer it leaves. -/
theorem fwd_clock (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxExecState (fun _ => False) InsuranceModule.getClockSlot s s.slot (stepState (InsuranceModule.getClockSlot s)) ∧
      (stepState (InsuranceModule.getClockSlot s)).stackSp = s.stackSp - 40 := by
  obtain ⟨_, t, st, rfl, sp⟩ := fwd_getClockSlot s room align
  have run := st.run
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  have ok : InsuranceModule.getClockSlot s = .ok s.slot t := by
    unfold InsuranceModule.getClockSlot
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using run
  have e : stepState (InsuranceModule.getClockSlot s) = t := by
    rw [ok]
    rfl
  exact e ▸ ⟨{ st with run := ok }, sp⟩

/-- `mulDiv64` as an exact certificate: the floor quotient, and a post-state that still has aligned clock room. -/
theorem fwd_md (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 49) (align : s.stackSp.toNat % 8 = 0) :
    TxExecState (fun _ => False) (Math.mulDiv64 a b d) s (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat))
        (stepState (Math.mulDiv64 a b d s)) ∧
      (stepState (Math.mulDiv64 a b d s)).slot = s.slot ∧
      StackRoom (stepState (Math.mulDiv64 a b d s)) 41 ∧ (stepState (Math.mulDiv64 a b d s)).stackSp.toNat % 8 = 0 := by
  obtain ⟨q, t, st, val, sp⟩ := fwd_mulDiv64 a b d s hd hq (room.mono (by decide))
  have e : stepState (Math.mulDiv64 a b d s) = t := by
    rw [st.run]
    rfl
  have hq' : q = UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat) := by
    rw [← val, UInt64.ofNat_toNat]
  have lo := room.1
  have hi := room.2
  have sub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  refine e ▸ hq' ▸ ⟨st, st.slotEq, ?_⟩
  rcases sp with sp | sp
  all_goals
    rw [StackRoom, sp]
    omega

/-- Cash NAV a queued exit is priced at, by pool kind: `I + F` for insurance (`0`), `B` for a buffer pool. -/
def navRec (k : UInt8) (m : Market) : UInt64 := if k == 0 then m.insurance + m.insFronted else m.buffer

/-- `navRec` of the market bytes at `m`. -/
def navOf (k : UInt8) (s : SvmState) (m : Ptr) : UInt64 := navRec k (Market.read s m)

theorem fwd_nav (k : UInt8) (m : Ptr) (s : SvmState)
    (fit : k = 0 → (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat < 2 ^ 64) :
    TxExecState (fun _ => False) (requestNav k m) s (navOf k s m) s := by
  unfold requestNav navOf navRec
  by_cases h : k = 0
  · have fits := fit h
    subst h
    svm_fwd
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
    exact fwd_loadU64 m MktOff.buffer s

/-- The raw `storeU64` post-state of a generated field setter satisfies the setter's record equation. -/
theorem of_setter {p off v : UInt64} {s : SvmState} {R X : SvmState → Prop}
    (h : ∃ t, storeU64 p off v s = .ok () t ∧ R t ∧ X t) : R (s.writeU64 (p + off) v) := by
  obtain ⟨_, run, post, -⟩ := h
  cases run
  exact post

/-- Record equation of one raw receipt-word write, keyed by the handler's own `InsRecOff` offset. -/
local macro "rec_write " n:ident off:ident fld:ident setter:ident : command =>
  `(theorem $n {s : SvmState} {p v : UInt64} (span : SpanValid p InsReceipt.size) :
      InsReceipt.read (s.writeU64 (p + $off) v) p = { InsReceipt.read s p with $fld:ident := v } :=
    of_setter ($setter p v s span))

rec_write wr_pending InsRecOff.pendingWithdrawShares pending InsReceipt.set_pending_succeeds
rec_write wr_unlock InsRecOff.withdrawUnlockSlot unlock InsReceipt.set_unlock_succeeds
rec_write wr_start InsRecOff.startSlot startSlot InsReceipt.set_startSlot_succeeds
rec_write wr_request InsRecOff.withdrawRequestSlot requestSlot InsReceipt.set_requestSlot_succeeds
rec_write wr_cap InsRecOff.exitCapPayout exitCap InsReceipt.set_exitCap_succeeds

section Runs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {b : TxSlotBundle c ms sg ix pid n} {s : SvmState}

local notation "Valid" => ValidSerializedInput s ACC_MEM_LO (TxSlotBundle.specs b) (UInt64.ofNat ix.size)
local notation:max "dp" i:max => AccountView.dataPtr (TxSlotBundle.slotPtr b i)
local notation "ixp" => ByteSlice.ptr (TxBuilderAuto.ixSlice b)

theorem strict2 (hv : Valid) (h2 : 2 ≤ b.specs.length)
    (nd : ∀ k (hk : k < 2), (b.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false) (err : UInt64) :
    TxExecState (fun _ => False) (Input.parseStrict2 ACC_MEM_LO err) s
      (b.slotPtr 0, b.slotPtr 1, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
  apply fwd_of_eq
  simp only [Input.parseStrict2, Bind.bind, SolanaM.bind, hv.parse2_valid h2,
    hv.requireNonDup_at (k := 0) (by omega) (nd 0 (by decide)) err,
    hv.requireNonDup_at (k := 1) (by omega) (nd 1 (by decide)) err]
  rfl

/-- A handler run is a dispatcher run once the instruction's opcode byte selects that handler. -/
theorem exec_dispatch {m : SolanaM Unit} {W : Ptr → Prop} {Q : Unit → SvmState → Prop} {op : UInt8} (hv : Valid)
    (len : 1 ≤ (TxBuilderAuto.ixSlice b).len.toNat) (tag : s.readU8 (TxBuilderAuto.ixSlice b).ptr = op)
    (route : OpcodeInput op ACC_MEM_LO s → InsuranceModule.dispatch ACC_MEM_LO s = m s)
    (h : TxExecution W m s Q) : TxExecution W (InsuranceModule.dispatch ACC_MEM_LO) s Q :=
  let ⟨r, t, st, q⟩ := h
  ⟨r, t, { st with run := (route ⟨_, _, _, _, hv.parseIxOnly_valid, len, tag⟩).trans st.run }, q⟩

theorem strict4 (hv : Valid) (h4 : 4 ≤ b.specs.length)
    (nd : ∀ k (hk : k < 4), (b.specs[k]'(Nat.lt_of_lt_of_le hk h4)).isDup = false) (err : UInt64) :
    TxExecState (fun _ => False) (Input.parseStrict4 ACC_MEM_LO err) s
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
  apply fwd_of_eq
  simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, hv.parse4_valid h4,
    hv.requireNonDup_at (k := 0) (by omega) (nd 0 (by decide)) err,
    hv.requireNonDup_at (k := 1) (by omega) (nd 1 (by decide)) err,
    hv.requireNonDup_at (k := 2) (by omega) (nd 2 (by decide)) err,
    hv.requireNonDup_at (k := 3) (by omega) (nd 3 (by decide)) err]
  rfl

/-- A kind-indexed handler behind `peekPoolKind` runs at the kind byte of the (at least 168-byte) pool. -/
theorem exec_kinded {g : UInt8 → Ptr → SolanaM Unit} {W : Ptr → Prop} {Q : Unit → SvmState → Prop} (hv : Valid)
    (h1 : 1 ≤ b.specs.length)
    (plen : decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size) = true)
    (h : TxExecution W (g (s.readU8 (dp 0 + InsPoolOff.poolKind)) ACC_MEM_LO) s Q) :
    TxExecution W (peekPoolKind ACC_MEM_LO >>= fun k => g k ACC_MEM_LO) s Q := by
  have peek : (decide (UInt64.ofNat b.specs.length ≥ 1) &&
      decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨UInt64.le_iff_toNat_le.mpr ?_, UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true plen)))⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    exact h1
  have run : peekPoolKind ACC_MEM_LO s =
      .ok (s.readU8 (dp 0 + InsPoolOff.poolKind)) s := by
    unfold peekPoolKind
    svm_fwd using [fwd_of_eq hv.parseIxOnly_valid]
  obtain ⟨r, t, st, q⟩ := h
  exact ⟨r, t, { st with run := (TypedCertifiedElfBridge.bind_ok run).trans st.run }, q⟩

/-- `CancelWithdraw` runs for the receipt owner and clears the queued request, restarting the risk clock. -/
theorem cancel_exec {h0 : 0 < n} (hv : Valid) (h2 : 2 ≤ b.specs.length)
    (len : 1 ≤ (TxBuilderAuto.ixSlice b).len.toNat) (tag : s.readU8 (TxBuilderAuto.ixSlice b).ptr = 5)
    (nd : ∀ k (hk : k < 2), (b.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false)
    (ws : ∀ i ∈ [(⟨0, h0⟩ : Fin n)], WritableSlot b i) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0)
    (wr : (s.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true)
    (sn : (s.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) != 0) = true)
    (ow : readPubkey s (AccountView.ownerPtr (b.slotPtr 0)) = readPubkey s b.progIdPtr)
    (dl : (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) == InsRecOff.size) = true)
    (mg : (s.readU32 (dp 0 + InsRecOff.magic) == MAGIC_INS_RECPT) = true)
    (ro : readPubkey s (dp 0 + InsRecOff.owner) = readPubkey s (AccountView.keyPtr (b.slotPtr 1)))
    (span : SpanValid dp 0 InsReceipt.size) :
    TxExecution (dirtyData b [⟨0, h0⟩]) (InsuranceModule.dispatch ACC_MEM_LO) s fun _ t =>
      InsReceipt.read t dp 0 = { InsReceipt.read s dp 0 with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := s.slot } := by
  refine exec_dispatch hv len tag (fun h => (dispatch_eq_of_opcode h).trans rfl) ?_
  unfold handleCancelWithdraw
  svm_fwd using [strict2 hv h2 nd PErr.aliasedAccounts, fwd_clock s room align]
  refine (InsReceipt.read_eq_of_memStackOr span (fwd_log64 ..).mem fun _ _ h => h).trans ?_
  simp only [wr_pending span, wr_request span, wr_unlock span, wr_cap span, wr_start span,
    InsReceipt.read_eq_of_memStackOr span (fwd_clock s room align).1.mem fun _ _ h => h]

/-- The market is the live Core instance the pool was bound to (owner, size, magic, `marketId`). -/
def liveMkt (s : SvmState) (mkt : AccountView) (core idp : Ptr) : Bool :=
  decide (readPubkey s (AccountView.ownerPtr mkt) = readPubkey s core) &&
    decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
    (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET) &&
    (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) == s.readU64 idp)

theorem request_exec {h1 : 1 < n} {k : UInt8} (hv : Valid) (h4 : 4 ≤ b.specs.length)
    (len : decide ((TxBuilderAuto.ixSlice b).len ≥ 9) = true) (tag : s.readU8 ixp = 4)
    (kind : s.readU8 (dp 0 + InsPoolOff.poolKind) = k)
    (nd : ∀ k (hk : k < 4), (b.specs[k]'(Nat.lt_of_lt_of_le hk h4)).isDup = false)
    (ws : ∀ i ∈ [(⟨1, h1⟩ : Fin n)], WritableSlot b i) (room : StackRoom s 49) (align : s.stackSp.toNat % 8 = 0)
    (pown : readPubkey s (AccountView.ownerPtr (b.slotPtr 0)) = readPubkey s b.progIdPtr)
    (plen : decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size) = true)
    (pmg : (s.readU32 (dp 0 + InsPoolOff.magic) == MAGIC_INS_POOL) = true)
    (wr : (s.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) != 0) = true)
    (sn : (s.readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) != 0) = true)
    (ow : readPubkey s (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey s b.progIdPtr)
    (dl : (s.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) == InsRecOff.size) = true)
    (mg : (s.readU32 (dp 1 + InsRecOff.magic) == MAGIC_INS_RECPT) = true)
    (rpool : readPubkey s (dp 1 + InsRecOff.pool) = readPubkey s (AccountView.keyPtr (b.slotPtr 0)))
    (ro : readPubkey s (dp 1 + InsRecOff.owner) = readPubkey s (AccountView.keyPtr (b.slotPtr 2)))
    (pos : decide (s.readU64 (ixp + 1) > 0) = true)
    (dly : decide (s.readU64 (dp 0 + InsPoolOff.withdrawDelaySlots) > 0) = true)
    (pm : readPubkey s (AccountView.keyPtr (b.slotPtr 3)) = readPubkey s (dp 0 + InsPoolOff.market))
    (tot : decide (s.readU64 (dp 0 + InsPoolOff.totalShares) > 0) = true)
    (le : decide (s.readU64 (ixp + 1) ≤ s.readU64 (dp 1 + InsRecOff.shares)) = true)
    (idle : (s.readU64 (dp 1 + InsRecOff.pendingWithdrawShares) == 0) = true)
    (navFit : k = 0 →
      (s.readU64 (dp 3 + MktOff.insurance)).toNat + (s.readU64 (dp 3 + MktOff.insFronted)).toNat < 2 ^ 64)
    (live : liveMkt s (b.slotPtr 3) (dp 0 + InsPoolOff.percolatorProg) (dp 0 + InsPoolOff.marketId) = true)
    (capFit : floorMulDiv (s.readU64 (ixp + 1)).toNat (navOf k s (dp 3)).toNat
      (s.readU64 (dp 0 + InsPoolOff.totalShares)).toNat < 2 ^ 64)
    (slotFit : s.slot.toNat + (s.readU64 (dp 0 + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64)
    (span : SpanValid dp 1 InsReceipt.size) :
    TxExecution (dirtyData b [⟨1, h1⟩]) (InsuranceModule.dispatch ACC_MEM_LO) s fun _ t =>
      InsReceipt.read t dp 1 = { InsReceipt.read s dp 1 with
        pending := s.readU64 (ixp + 1), requestSlot := s.slot,
        unlock := s.slot + s.readU64 (dp 0 + InsPoolOff.withdrawDelaySlots),
        exitCap := UInt64.ofNat (floorMulDiv (s.readU64 (ixp + 1)).toNat (navOf k s (dp 3)).toNat
          (s.readU64 (dp 0 + InsPoolOff.totalShares)).toNat) } := by
  have md := fwd_md (s.readU64 (ixp + 1)) (navOf k s (dp 3)) (s.readU64 (dp 0 + InsPoolOff.totalShares)) s
    (fun h => absurd (h ▸ tot) (by decide)) capFit room align
  unfold liveMkt at live
  refine exec_dispatch hv (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true len))) tag
    (fun h => (dispatch_eq_of_opcode h).trans rfl)
    (exec_kinded hv (Nat.le_trans (by decide) h4) plen (g := handleRequestWithdrawK) ?_)
  rw [kind]
  refine ⟨(), ?t, ?c, ?q⟩
  case c =>
    unfold handleRequestWithdrawK
    svm_fwd using [strict4 hv h4 nd PErr.aliasedAccounts, fwd_nav k (dp 3) s navFit, md.1,
      fwd_clock _ md.2.2.1 md.2.2.2]
  case q =>
    refine (InsReceipt.read_eq_of_memStackOr span (fwd_log64 ..).mem fun _ _ h => h).trans ?_
    simp only [wr_cap span, wr_unlock span, wr_request span, wr_pending span, md.2.1,
      InsReceipt.read_eq_of_memStackOr span (fwd_clock _ md.2.2.1 md.2.2.2).1.mem fun _ _ h => h,
      InsReceipt.read_eq_of_memStackOr span md.1.mem fun _ _ h => h]

end Runs

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufExitRuns.")

end Percolator.Verify.PromiseInsBufExitRuns

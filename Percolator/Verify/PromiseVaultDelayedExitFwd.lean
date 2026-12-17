/-
  Percolator.Verify.PromiseVaultDelayedExitFwd (#200 G3, #203)
  Compiled forward liveness of the `PercolatorVault` exit queue over any chain and `LocalTxSetup`, as committed
  `ConstructiveExitAuto.ExitStep`s of `PercolatorVault.dispatch`, built on `PromiseDelayedExitFwdKit`. Account bytes
  are read through the typed views `PvVault` / `PvRec` / `PortfolioHeader` and the handlers' own `PvOff` / `PvRecOff` /
  `PflOff` accessors, and each postcondition is one record equation on the receipt and one on the vault:
    1. `vault_request_withdraw_exists`: `RequestWithdrawVault` on an OPEN vault portfolio (any legs, any `totalIm`, any
       trailing markets) queues the request and snapshots the exit cap `floor(req * (capital + totalLockedMm) /
       totalShares)`, the most the delayed withdrawal can pay for those shares.
    2. `vault_request_matures_after_delay`: that step, then a wait of the delay, opens `WithdrawVault`'s timer gate.
    3. `vault_cancel_withdraw_exists` (`S99`) and `vault_cancel_and_rerequest_exists`: cancel, then a fresh request.
  Scope. The open-portfolio premise is `Fresh`: the handler's own leg scan (`scanPvPflPosPnlLoop`) passes on this
  chain at this slot. It is a premise at that helper's boundary, not a proof of the per-leg margin checks, and
  `fresh_of_idle` discharges it for a portfolio without active legs. The delayed `WithdrawVault` itself is not
  proved here: a positive payout goes through a Core `WithdrawCollateral` CPI, which `ExitStep`'s
  `defaultCpiHandler` rejects (`PromiseCompBackwardSafety.handleWithdrawVault_payout_le_spot_equity` bounds what any
  successful run pays).
-/
import Percolator.PercolatorVault
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault Percolator.Verify.PromiseDelayedExitFwdKit

/-- Typed view of the `PercolatorVault` fields the exit queue reads (`PvOff`). -/
svm_struct PvVault where
  | magic : u32 @ 0
  | percProg : pubkey @ 8
  | portfolio : pubkey @ 72
  | totalShares : u64 @ 152
  | delay : u64 @ 264
  | totalPending : u64 @ 296

/-- Typed view of the `VaultReceipt` account (`PvRecOff`). -/
svm_struct PvRec where
  | magic : u32 @ 0
  | vault : pubkey @ 8
  | owner : pubkey @ 40
  | shares : u64 @ 72
  | lastDeposit : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128
  | cum : u64 @ 136
  | lastAccrual : u64 @ 144

view_write wr_total PvVault.read PvVault.size PvOff.totalPendingShares totalPending PvVault.set_totalPending_succeeds
view_write wr_pending PvRec.read PvRec.size PvRecOff.pendingWithdrawShares pending PvRec.set_pending_succeeds
view_write wr_unlock PvRec.read PvRec.size PvRecOff.withdrawUnlockSlot unlock PvRec.set_unlock_succeeds
view_write wr_start PvRec.read PvRec.size PvRecOff.startSlot startSlot PvRec.set_startSlot_succeeds
view_write wr_request PvRec.read PvRec.size PvRecOff.withdrawRequestSlot requestSlot PvRec.set_requestSlot_succeeds
view_write wr_cap PvRec.read PvRec.size PvRecOff.exitCapPayout exitCap PvRec.set_exitCap_succeeds
view_write wr_cum PvRec.read PvRec.size PvRecOff.cumShareSlots cum PvRec.set_cum_succeeds
view_write wr_last PvRec.read PvRec.size PvRecOff.lastAccrualSlot lastAccrual PvRec.set_lastAccrual_succeeds

variable {P : AgavePolicy} {pid vault receipt owner pfl perc : Pubkey} {ow : Bool} {tail mkts ms : List TxAccMeta}
  {c : Chain} {ix : ByteArray} {sg : List Pubkey}

/-- Exit-queue accounts: `vault (W)`, `receipt (W)`, `owner (S, writable iff `ow`)`, then the handler's tail. -/
def exitMetas (vault receipt owner : Pubkey) (ow : Bool) (tail : List TxAccMeta) : List TxAccMeta :=
  ⟨vault, true⟩ :: ⟨receipt, true⟩ :: ⟨owner, ow⟩ :: tail

local macro "slot!" : term => `(by simp [exitMetas])
local notation "σ" S:max => TxSlotBundle.sPre (LocalTxSetup.slots S)
local notation "sp" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
local notation "pd" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
local notation "vd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "rd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)
/-- `RequestWithdrawVault` accounts: the exit-queue head, the vault portfolio, Core, then the legs' markets. -/
local notation "RM" => exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)

/-- The slots an exit-queue transaction writes: vault and receipt. -/
abbrev exitD {vault receipt owner : Pubkey} {ow : Bool} {tail : List TxAccMeta} :
    List (Fin (exitMetas vault receipt owner ow tail).length) := [⟨0, slot!⟩, ⟨1, slot!⟩]

/-- The decoded vault, receipt and portfolio header of an account. -/
abbrev vaultOf (c : Chain) (k : Pubkey) : PvVault := PvVault.readBytes (c.acctOrEmpty k).data
abbrev recOf (c : Chain) (k : Pubkey) : PvRec := PvRec.readBytes (c.acctOrEmpty k).data
abbrev pflOf (c : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (c.acctOrEmpty k).data

/-- An initialized vault and a live receipt of `owner` on it, both owned by the vault program. -/
structure Bound (pid vault receipt owner : Pubkey) (c : Chain) : Prop where
  vOwner : (c.acctOrEmpty vault).owner = pid
  vSize : (c.acctOrEmpty vault).data.size = PvVault.size.toNat
  vMagic : (vaultOf c vault).magic = MAGIC_PVAULT
  rOwner : (c.acctOrEmpty receipt).owner = pid
  rSize : (c.acctOrEmpty receipt).data.size = PvRec.size.toNat
  rMagic : (recOf c receipt).magic = MAGIC_PVREC
  rVault : (recOf c receipt).vault = vault
  rMine : (recOf c receipt).owner = owner

/-- The vault's pinned portfolio on chain data: owned by the Core program `perc` the vault names, initialized, with a
    realized equity that fits. Its legs, `totalIm` and unclaimed PnL are unconstrained: the portfolio may be open. -/
structure Pinned (vault pfl perc : Pubkey) (c : Chain) : Prop where
  percKey : (vaultOf c vault).percProg = perc
  pflKey : (vaultOf c vault).portfolio = pfl
  owner : (c.acctOrEmpty pfl).owner = perc
  size : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat
  magic : (pflOf c pfl).magic = MAGIC_PORTFOLIO
  fits : (pflOf c pfl).capital.toNat + (pflOf c pfl).totalLockedMm.toNat < 2 ^ 64

/-- Realized equity a queued exit is priced at: free `capital` plus the legs' `totalLockedMm`. -/
def equity (h : PortfolioHeader) : UInt64 := h.capital + h.totalLockedMm

/-- The receipt after `accruePvReceipt` at `slot`: active share-slots accrued and the accrual slot stamped. -/
def accrued (r : PvRec) (slot : UInt64) : PvRec :=
  { r with
    cum := PercolatorVault.satAdd64 r.cum (PercolatorVault.satMul64
      (if r.shares ≥ r.pending then r.shares - r.pending else 0)
      (if slot > r.lastAccrual then slot - r.lastAccrual else 0)),
    lastAccrual := slot }

/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, vault and portfolio equity. -/
def requested (c : Chain) (vault pfl : Pubkey) (ix : ByteArray) (r : PvRec) : PvRec :=
  { accrued r c.slot with
    pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (vaultOf c vault).delay,
    exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat (equity (pflOf c pfl)).toNat
      (vaultOf c vault).totalShares.toNat) }

/-- The receipt after a cancel at `slot`: the request cleared and the risk clock restarted. -/
def cancelled (r : PvRec) (slot : UInt64) : PvRec :=
  { accrued r slot with pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot }

/-- The account cursor steps from slot `i` to slot `j` at state `s`. -/
abbrev Cur (S : LocalTxSetup c ms sg ix pid) (s : SvmState) (i j : Nat) :=
  TxForward.TxExecState (fun _ => False) (AccountView.nextCursor (sp S i)) s (sp S j) s

/-- The serialized header of a slot is a valid span. -/
theorem hdrSpan {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n} (f : SlotFacts b k hk) :
    SpanValid (b.slotPtr k) ABI.accDataOffset := by
  have hf := f.fits
  have ha := f.above
  change _ ≤ _ ∧ _ + 88 < _
  omega

/-- The trailing-market cursor `RequestWithdrawVault` takes after its clock read: the slot after `percProg` when
    markets follow (`k > 0`), else `0`. -/
theorem fwd_mktStart (S : LocalTxSetup c ms sg ix pid) {i : Nat} (hi : i < ms.length) {w : SvmState}
    (acc : MemStackOr (σ S) w (fun _ => False)) (k : UInt64) :
    TxForward.TxExecState (fun _ => False) (if k > 0 then AccountView.nextCursor (sp S i) else pure 0) w
      (if k > 0 then sp S (i + 1) else 0) w := by
  have f := S.facts i hi
  have run := S.slots.nextCursor_at hi
  have e1 := acc.readU8_outside (hdrSpan f) (off := 0) (by decide) (fun h => h)
  have e2 := acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
  rw [u64_add_0] at e1
  split
  · apply TxForward.fwd_of_eq
    unfold AccountView.nextCursor at run ⊢
    by_cases hm : ((σ S).readU8 (sp S i) == ABI.nonDupMarker) = true
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm, ↓reduceIte, rawLoadU64, e2] at run ⊢
      injection run with h1
      rw [← h1]
      rfl
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm] at run ⊢
      injection run with h1
      rw [← h1]
      rfl
  · exact TxForward.fwd_pure w 0

variable (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)

/-- Serialized-state facts every exit-queue handler checks on `vault`, `receipt` and `owner`, with both typed
    views. `svm_fwd_step` reads them from the context: `i0`/`i1` are never named, yet its dirty-span search times
    out without them. -/
structure Entry : Prop where
  rW : ((σ S).readU8 (sp S 1 + ABI.accIsWritableOffset) != 0) = true
  vW : ((σ S).readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true
  oS : ((σ S).readU8 (sp S 2 + ABI.accIsSignerOffset) != 0) = true
  vO : readPubkey (σ S) (AccountView.ownerPtr (sp S 0)) = readPubkey (σ S) S.slots.progIdPtr
  rO : readPubkey (σ S) (AccountView.ownerPtr (sp S 1)) = readPubkey (σ S) S.slots.progIdPtr
  vL : ((σ S).readU64 (sp S 0 + ABI.accDataLenOffset) == PvOff.size) = true
  rL : ((σ S).readU64 (sp S 1 + ABI.accDataLenOffset) == PvRecOff.size) = true
  vM : ((σ S).readU32 (vd S + PvOff.magic) == MAGIC_PVAULT) = true
  rM : ((σ S).readU32 (rd S + PvRecOff.magic) == MAGIC_PVREC) = true
  rV : decide (readPubkey (σ S) (rd S + PvRecOff.vault) = readPubkey (σ S) (AccountView.keyPtr (sp S 0))) = true
  rK : decide (readPubkey (σ S) (rd S + PvRecOff.owner) = readPubkey (σ S) (AccountView.keyPtr (sp S 2))) = true
  vSpan : SpanValid (vd S) PvVault.size
  rSpan : SpanValid (rd S) PvRec.size
  i0 : 0 < (exitMetas vault receipt owner ow tail).length
  i1 : 1 < (exitMetas vault receipt owner ow tail).length
  room : StackRoom (σ S) 41
  align : (σ S).stackSp.toNat % 8 = 0
  cross : ∀ x, inSpan (rd S) PvRec.size x → ¬ inSpan (vd S) PvVault.size x
  pad : ∀ off : UInt64, off.toNat + 8 ≤ PvRec.size.toNat → ∀ x, inSpan (rd S + off) 8 x → dirtyData S.slots exitD x
  eV : PvVault.read (σ S) (vd S) = vaultOf c vault
  eR : PvRec.read (σ S) (rd S) = recOf c receipt

/-- The guard facts hold on any bound receipt. -/
theorem entry (R : Bound pid vault receipt owner c) : Entry S := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have fo := S.facts 2 slot!
  have vfit : PvVault.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size := Nat.le_of_eq R.vSize.symm
  have rfit : PvRec.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size := Nat.le_of_eq R.rSize.symm
  have eV : PvVault.read (σ S) (vd S) = vaultOf c vault := pre_view S ⟨0, slot!⟩ vault (svm_codec PvVault) vfit
  have eR : PvRec.read (σ S) (rd S) = recOf c receipt := pre_view S ⟨1, slot!⟩ receipt (svm_codec PvRec) rfit
  have cross : ∀ x, inSpan (rd S) PvRec.size x → ¬ inSpan (vd S) PvVault.size x := by
    intro x hr hv
    have d : spansDisjoint (rd S + 0) PvRec.size (vd S + 0) PvVault.size :=
      S.dataDisjoint (i := ⟨1, slot!⟩) (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne Nat.one_ne_zero)
        (Nat.le_trans rfit (Nat.le_add_right _ _)) (Nat.le_trans vfit (Nat.le_add_right _ _))
    rw [u64_add_0, u64_add_0] at d
    unfold spansDisjoint at d
    unfold inSpan at hv hr
    omega
  exact ⟨bne_iff_ne.mpr (fr.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)),
    bne_iff_ne.mpr (fv.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)),
    bne_iff_ne.mpr (fo.signer_ne (List.mem_singleton_self _)), fv.owned R.vOwner, fr.owned R.rOwner,
    beq_iff_eq.mpr (fv.dataLen.trans (congrArg UInt64.ofNat R.vSize)),
    beq_iff_eq.mpr (fr.dataLen.trans (congrArg UInt64.ofNat R.rSize)),
    beq_iff_eq.mpr ((congrArg PvVault.magic eV).trans R.vMagic),
    beq_iff_eq.mpr ((congrArg PvRec.magic eR).trans R.rMagic),
    decide_eq_true (((congrArg PvRec.vault eR).trans R.rVault).trans fv.key.symm),
    decide_eq_true (((congrArg PvRec.owner eR).trans R.rMine).trans fo.key.symm),
    fv.spanValid vfit, fr.spanValid rfit, slot!, slot!, S.room (by decide), stack_aligned S, cross,
    fun off h _ => WireAuto.in_dirtyData_padded (i := ⟨1, slot!⟩) (by simp) rfl
      (Nat.le_trans h (Nat.le_trans rfit (Nat.le_add_right _ _))), eV, eR⟩

variable {S}

/-- A write inside the vault's data keeps the receipt view. -/
theorem rec_keep (E : Entry S) (s : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ PvVault.size.toNat) :
    PvRec.read (s.writeU64 (vd S + off) v) (rd S) = PvRec.read s (rd S) :=
  have f := E.vSpan.field_noWrap (off := off) (w := 8) h
  PvRec.read_eq_of_memStackOr E.rSpan (TxForward.fwd_storeU64 (vd S) off v s f.2.1).mem fun x hr hv =>
    E.cross x hr (by
      have a := f.1
      have w8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hv ⊢
      omega)

/-- A write inside the receipt's data keeps the vault view. -/
theorem vault_keep (E : Entry S) (s : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ PvRec.size.toNat) :
    PvVault.read (s.writeU64 (rd S + off) v) (vd S) = PvVault.read s (vd S) :=
  have f := E.rSpan.field_noWrap (off := off) (w := 8) h
  PvVault.read_eq_of_memStackOr E.vSpan (TxForward.fwd_storeU64 (rd S) off v s f.2.1).mem fun x hv hr =>
    E.cross x (by
      have a := f.1
      have w8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hr ⊢
      omega) hv

variable (S)

/-- `dispatch` on a serialized transaction runs the queue handler its opcode byte selects. -/
theorem dispatch_sel {ms : List TxAccMeta} (S : LocalTxSetup c ms sg ix pid) (packet : 0 < ix.size) :
    (byteArrayRead ix 0 = 5 → PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      handleRequestWithdrawVault ACC_MEM_LO (σ S)) ∧
    (byteArrayRead ix 0 = 6 → PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      handleCancelWithdrawVault ACC_MEM_LO (σ S)) := by
  have len : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ packet))
  have byte : (σ S).readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = byteArrayRead ix 0 := S.ixByte 0 packet
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, TxBuilderAuto.parseIxOnly_ok S.slots, SolanaM.require, len, loadU8, rawLoadU8,
    ↓reduceIte, SolanaM.pure, byte]
  refine ⟨fun tag => ?_, fun tag => ?_⟩
  all_goals
    rw [tag]
    rfl

/-- Commit a handler run over the vault and receipt data as an `ExitStep` of `dispatch`. -/
theorem commitStep {h : Ptr → SolanaM Unit} {Q : SvmState → Prop} (signed : P.Signed [owner])
    (sel : PercolatorVault.dispatch ACC_MEM_LO (σ S) = h ACC_MEM_LO (σ S))
    (exec : TxForward.TxExecution (dirtyData S.slots exitD) (h ACC_MEM_LO) (σ S) fun _ t => Q t) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧ Q t := by
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run := sel.trans cert.run
  exact ⟨t, ⟨constructive_local_step S signed run cert.mem (by svm_slots_writable), run⟩, post⟩

/-- The handlers' 24-byte stack market context `[mktStart, percProg key pointer, nMkts]`, at state `t`. -/
def CtxAt (t : SvmState) (m start key k : UInt64) : Prop :=
  t.readU64 (m + 0) = start ∧ t.readU64 (m + 8) = key ∧ t.readU64 (m + 16) = k

/-- **Fresh legs**, the open-portfolio premise: at this chain state and slot, the handler's own leg scan of the
    portfolio in slot `ip` (freshness `mode`, market context `[start, key, k]` at the stack top) passes from every
    state that differs from the serialized one on the stack only, returns the unclaimed PnL `pnl`, and leaves the
    stack word the payout division needs. `fresh_of_idle` discharges it when no leg is active. -/
def Fresh (S : LocalTxSetup c ms sg ix pid) (ip : Nat) (mode : UInt8) (start key k pnl : UInt64) : Prop :=
  ∀ (t : SvmState) (m : Ptr), MemStackOr (σ S) t (fun _ => False) → t.stackSp = m → CtxAt t m start key k →
    StackRoom t 200 → TxForward.TxExecution (fun _ => False) (scanPvPflPosPnlLoop (pd S ip) m c.slot 0 0 mode) t
      fun r u => r = pnl ∧ StackRoom u 8

/-- The `active` byte of leg `i` of a portfolio account (`PflOff`, `LegOff`). -/
def legActive (i : Nat) : UInt64 := PflOff.headerSize + UInt64.ofNat i * PflOff.legStride + LegOff.active

/-- A portfolio with no active leg scans to its accumulator, at any state. -/
theorem scan_idle {f m slot : UInt64} {mode : UInt8} {t : SvmState}
    (idle : ∀ i : UInt64, i < MAX_LEGS →
      t.readU8 (f + PflOff.headerSize + i * PflOff.legStride + LegOff.active) = 0) :
    ∀ (k : Nat) (i acc : UInt64), i.toNat + k = 8 → scanPvPflPosPnlLoop f m slot i acc mode t = .ok acc t := by
  intro k
  induction k with
  | zero =>
    intro i acc h
    have ge : ¬ i < MAX_LEGS := fun lt => absurd (UInt64.lt_iff_toNat_lt.mp lt) (by
      change ¬ i.toNat < 8
      omega)
    rw [scanPvPflPosPnlLoop, dite_eq_right ge]
    rfl
  | succ k ih =>
    intro i acc h
    have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 8
      omega)
    have next : (i + 1).toNat + k = 8 := by
      rw [u64_add_toNat_noWrap (by
        change i.toNat + 1 < 2 ^ 64
        omega)]
      change i.toNat + 1 + k = 8
      omega
    rw [scanPvPflPosPnlLoop, dite_eq_left lt]
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, idle i lt]
    exact ih (i + 1) acc next

/-- **A leg-free portfolio is fresh**, in every mode and under any market context, with no unclaimed PnL. -/
theorem fresh_of_idle (S : LocalTxSetup c ms sg ix pid) {ip : Nat} (hp : ip < ms.length)
    (size : (S.slots.acct ⟨ip, hp⟩).data.size = PflOff.size.toNat)
    (idle : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (S.slots.acct ⟨ip, hp⟩).data (legActive i).toNat = 0)
    (mode : UInt8) (start key k : UInt64) : Fresh S ip mode start key k 0 := by
  intro t m acc _ _ room
  have fp := S.facts ip hp
  have span := fp.spanValid (w := PflOff.size) (Nat.le_of_eq size.symm)
  have fit : ∀ i : Fin MAX_LEGS.toNat, (legActive i).toNat + 1 ≤ PflOff.size.toNat := by decide
  refine ⟨0, t, TxForward.fwd_of_eq (scan_idle (fun i lt => ?_) 8 0 0 rfl), rfl, room.mono (by decide)⟩
  have e := idle ⟨i.toNat, UInt64.lt_iff_toNat_lt.mp lt⟩
  have b := fit ⟨i.toNat, UInt64.lt_iff_toNat_lt.mp lt⟩
  simp only [legActive, UInt64.ofNat_toNat] at e b
  rw [show pd S ip + PflOff.headerSize + i * PflOff.legStride + LegOff.active =
    pd S ip + (PflOff.headerSize + i * PflOff.legStride + LegOff.active) by simp only [UInt64.add_assoc],
    acc.readU8_outside span b (fun h => h), fp.readU8 _ (size ▸ b)]
  exact e

/-- **Fresh NAV**: where the vault still pins the portfolio and its legs are `Fresh`, `loadFreshPvNav` returns the
    realized equity `capital + totalLockedMm` (and the NAV with the unclaimed PnL), touching only the stack. -/
theorem fwd_nav {ms : List TxAccMeta} (S : LocalTxSetup c ms sg ix pid) {iv ip iq : Nat} (hv : iv < ms.length)
    (hp : ip < ms.length) (hq : iq < ms.length) (kv : S.slots.key ⟨iv, hv⟩ = vault)
    (kp : S.slots.key ⟨ip, hp⟩ = pfl) (kq : S.slots.key ⟨iq, hq⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {mode : UInt8} {start key k pnl : UInt64}
    (F : Fresh S ip mode start key k pnl) (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    {t : SvmState} {m : Ptr} (acc : MemStackOr (σ S) t (fun _ => False)) (top : t.stackSp = m)
    (ctx : CtxAt t m start key k) (room : StackRoom t 200) :
    TxForward.TxExecution (fun _ => False) (loadFreshPvNav (pd S iv) (sp S ip) (sp S iq) m c.slot mode) t
      fun r u => r = (equity (pflOf c pfl), equity (pflOf c pfl) + pnl) ∧ StackRoom u 8 := by
  subst kv kp kq
  have fv := S.facts iv hv
  have fp := S.facts ip hp
  have fq := S.facts iq hq
  have pfit : PortfolioHeader.size.toNat ≤ (S.slots.acct ⟨ip, hp⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq N.size.symm)
  have eV : PvVault.read (σ S) (pd S iv) = vaultOf c _ := pre_view S ⟨iv, hv⟩ _ (svm_codec PvVault) vfit
  have eP : PortfolioHeader.read (σ S) (pd S ip) = pflOf c _ :=
    pre_view S ⟨ip, hp⟩ _ (svm_codec PortfolioHeader) pfit
  have pSpan := fp.spanValid pfit
  have keyT : decide (readPubkey t (AccountView.keyPtr (sp S ip)) =
      readPubkey t (pd S iv + PvOff.vaultPortfolio)) = true := decide_eq_true
    (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans
      fp.key).trans (((acc.readPubkey_outside (fv.spanValid vfit) (off := PvOff.vaultPortfolio) (by decide)
        (fun _ _ h => h)).trans ((congrArg PvVault.portfolio eV).trans N.pflKey)).symm))
  have ownT : decide (readPubkey t (AccountView.ownerPtr (sp S ip)) =
      readPubkey t (AccountView.keyPtr (sp S iq))) = true := decide_eq_true
    (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accOwnerOffset) (by decide) (fun _ _ h => h)).trans
      (fp.owner.trans N.owner)).trans ((acc.readPubkey_outside (hdrSpan fq) (off := ABI.accKeyOffset) (by decide)
        (fun _ _ h => h)).trans fq.key).symm)
  have lenT : (t.readU64 (sp S ip + ABI.accDataLenOffset) == PflOff.size) = true := beq_iff_eq.mpr
    ((acc.readU64_outside (hdrSpan fp) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)).trans
      (fp.dataLen.trans (congrArg UInt64.ofNat N.size)))
  have magT : (t.readU32 (pd S ip + PflOff.magic) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr
    ((acc.readU32_outside pSpan (off := PflOff.magic) (by decide) (fun _ _ h => h)).trans
      ((congrArg PortfolioHeader.magic eP).trans N.magic))
  have scan : TxForward.TxExecution (fun _ => False) (scanPvPflPosPnlLoop (pd S ip) m c.slot 0 0 mode) t
      (fun r u => r = pnl ∧ StackRoom u 8) := F t m acc top ctx room
  unfold loadFreshPvNav
  show TxForward.TxExecution _ _ _ _
  repeat svm_fwd_step
  svm_fwd_step using [scan]
  rename_i pnl' u _ _ hr room8 fS
  subst hr
  have accU := acc.trans_same fS
  have capU := (accU.readU64_outside pSpan (off := PflOff.capital) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.capital eP)
  have lockU := (accU.readU64_outside pSpan (off := PflOff.totalLockedMm) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.totalLockedMm eP)
  have sum : (u.readU64 (pd S ip + PflOff.capital)).toNat + (u.readU64 (pd S ip + PflOff.totalLockedMm)).toNat <
      2 ^ 64 := by
    rw [capU, lockU]
    exact N.fits
  have nav : (u.readU64 (pd S ip + PflOff.capital) + u.readU64 (pd S ip + PflOff.totalLockedMm)).toNat +
      pnl'.toNat < 2 ^ 64 := by
    rw [capU, lockU]
    exact navFit
  show TxForward.TxExecution _ _ _ _
  iterate 4 svm_fwd_step
  exact ⟨_, u, TxForward.fwd_pure u _, by rw [capU, lockU, equity], room8⟩

/-- `Fresh` as `RequestWithdrawVault` runs the scan: portfolio in slot 3, active-market-strict mode, and the
    market context of the accounts trailing Core (slot 4). -/
abbrev ReqFresh (S : LocalTxSetup c ms sg ix pid) (pnl : UInt64) : Prop :=
  Fresh S 3 2 (if UInt64.ofNat ms.length - 5 > 0 then sp S 5 else 0) (AccountView.keyPtr (sp S 4))
    (UInt64.ofNat ms.length - 5) pnl

/-- A store below `STACK_MEM_HI` has an empty account footprint. -/
theorem fwd_stackStore (p off v : UInt64) (s : SvmState) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    TxForward.TxExecState (fun _ => False) (storeU64 p off v) s () (s.writeU64 (p + off) v) :=
  let c := TxForward.fwd_storeU64 p off v s (Nat.le_trans h (by decide))
  { c with mem := WireAuto.MemStackOr.weaken_stack (fun _ hx => .inl (Nat.lt_of_lt_of_le hx.2 h)) c.mem }

/-- **Market context**: after the clock read (`w.stackSp = s₀.stackSp - 40`), the 24-byte allocation and its three
    stores touch no account memory, and leave the context at the stack top with room for the leg scan. -/
theorem fwd_ctx {α : Type} {W : Ptr → Prop} {Q : α → SvmState → Prop} {k : Ptr → SolanaM α} {s₀ w : SvmState}
    {x y z : UInt64} (room : StackRoom s₀ 264) (ha : w.stackSp = s₀.stackSp - 40)
    (next : ∀ m t, MemStackOr w t (fun _ => False) → t.stackSp = m → CtxAt t m x y z → StackRoom t 200 →
      TxForward.TxExecution W (k m) t Q) :
    TxForward.TxExecution W (stackAlloc 24 >>= fun m => storeU64 m 0 x >>= fun _ => storeU64 m 8 y >>= fun _ =>
      storeU64 m 16 z >>= fun _ => k m) w Q := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have lo := room.1
  have hi := room.2
  have aN : w.stackSp.toNat = s₀.stackSp.toNat - 40 := by
    rw [ha]
    exact u64_sub_toNat_noWrap (Nat.le_trans (by decide) lo)
  have mN : (w.stackSp - (24 + 7 &&& 18446744073709551608)).toNat = s₀.stackSp.toNat - 64 := by
    rw [u64_sub_toNat_noWrap (by
      rw [aN]
      change 24 ≤ _
      omega), aN]
    change _ - 40 - 24 = _
    omega
  have roomW : StackRoom w (24 + 7 &&& 18446744073709551608 : UInt64).toNat := by
    change 24 ≤ _ ∧ _
    omega
  have kn : ∀ k : UInt64, k.toNat ≤ 16 → (w.stackSp - (24 + 7 &&& 18446744073709551608) + k).toNat =
      s₀.stackSp.toNat - 64 + k.toNat := fun k hk => by rw [u64_add_toNat_noWrap (by omega), mN]
  have n0 := kn 0 (by decide)
  have n8 := kn 8 (by decide)
  have n16 := kn 16 (by decide)
  have dj : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat → spansDisjoint b 8 a 8 := fun _ _ h => .inr h
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step
  rename_i fA
  generalize w.stackSp - (24 + 7 &&& 18446744073709551608) = m at *
  change _ = _ - 64 + 0 at n0
  change _ = _ - 64 + 8 at n8
  change _ = _ - 64 + 16 at n16
  have k0 : (m + 0).toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  have k8 : (m + 8).toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  have k16 : (m + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step using [fwd_stackStore]
  rename_i fS0
  svm_fwd_step using [fwd_stackStore]
  rename_i fS1
  svm_fwd_step using [fwd_stackStore]
  rename_i fS2
  refine next m _ (((fA.trans_same fS0).trans_same fS1).trans_same fS2) rfl ⟨?_, ?_, ?_⟩ ?_
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj _ _ (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj _ _ (by omega)),
      SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj _ _ (by omega)),
      SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
  · rw [StackRoom]
    change _ ≤ m.toNat ∧ m.toNat ≤ _
    omega

/-- `t` is `s` after one word write. An opaque head, so that later `wstep`s do not re-generalize old writes. -/
abbrev Wr (s : SvmState) (a v : UInt64) (t : SvmState) : Prop := s.writeU64 a v = t

/-- Run one store and name its post-state `s`, keeping the write as `h : Wr _ _ _ s`. -/
local macro "wstep " h:ident s:ident : tactic => `(tactic| (
  svm_fwd_step
  generalize $h:ident : SvmState.writeU64 _ _ _ = $s at *
  replace $h:ident : Wr _ _ _ $s := $h
  show TxForward.TxExecution _ _ _ _))

/-- **`RequestWithdrawVault` exists on an open portfolio**: for the receipt owner with `0 < req ≤ shares ≤
    totalShares`, no pending request and `Fresh` legs, compiled `dispatch` commits. The receipt queues `req` with its
    request slot, unlock slot `c.slot + withdrawDelaySlots` and the exit cap `floor(req * (capital + totalLockedMm) /
    totalShares)` (`requested`), and the vault's pending total grows by `req`. -/
theorem vault_request_withdraw_exists (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64} (F : ReqFresh S pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c RM [owner] t) receipt = requested c vault pfl ix (recOf c receipt) ∧
      vaultOf (commitTx c RM [owner] t) vault =
        { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } := by
  have E := entry S R
  have vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size := Nat.le_of_eq R.vSize.symm
  have rfit : PvRec.size.toNat ≤ (c.acctOrEmpty receipt).data.size := Nat.le_of_eq R.rSize.symm
  obtain ⟨t, p, q, qv⟩ := commitStep (P := P) S (Q := fun t =>
      PvRec.read t (rd S) = requested c vault pfl ix (recOf c receipt) ∧ PvVault.read t (vd S) =
        { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix }) signed
      ((dispatch_sel S (Nat.lt_of_lt_of_le (by decide) len)).1 tag) (by
    have ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, _, pad, eV, eR⟩ := E
    have fv := S.facts 0 slot!
    have fq := S.facts 4 slot!
    have hp := TxForward.fwd_parseIxOnly S.slots
    have c1 : Cur S (σ S) 0 1 := TxForward.fwd_nextCursor S.slots (i := 0) slot!
    have c2 : Cur S (σ S) 1 2 := TxForward.fwd_nextCursor S.slots (i := 1) slot!
    have c3 : Cur S (σ S) 2 3 := TxForward.fwd_nextCursor S.slots (i := 2) slot!
    have c4 : Cur S (σ S) 3 4 := TxForward.fwd_nextCursor S.slots (i := 3) slot!
    have nN : (UInt64.ofNat (RM).length).toNat = (RM).length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.count (by decide))]
    have g0 : (decide (UInt64.ofNat (RM).length ≥ 5) && decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
        rw [nN]
        exact (slot! : 4 < (RM).length))), decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len))⟩
    have m0 : ((σ S).readU8 (sp S 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fv.marker
    have m1 : ((σ S).readU8 (sp S 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 1 slot!).marker
    have m2 : ((σ S).readU8 (sp S 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 2 slot!).marker
    have m3 : ((σ S).readU8 (sp S 3) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 3 slot!).marker
    have m4 : ((σ S).readU8 (sp S 4) == ABI.nonDupMarker) = true := beq_iff_eq.mpr fq.marker
    have pkey : decide (readPubkey (σ S) (AccountView.keyPtr (sp S 4)) =
        readPubkey (σ S) (vd S + PvOff.percProg)) = true :=
      decide_eq_true (fq.key.trans ((congrArg PvVault.percProg eV).trans N.percKey).symm)
    have xw : (σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) = ixReq ix := S.ixWord ixShares len
    have ra : (σ S).readU64 (rd S + PvRecOff.shares) = (recOf c receipt).shares := congrArg PvRec.shares eR
    have rb : (σ S).readU64 (vd S + PvOff.totalShares) = (vaultOf c vault).totalShares :=
      congrArg PvVault.totalShares eV
    have rpend : (σ S).readU64 (vd S + PvOff.totalPendingShares) = (vaultOf c vault).totalPending :=
      congrArg PvVault.totalPending eV
    have rdl : (σ S).readU64 (vd S + PvOff.withdrawDelaySlots) = (vaultOf c vault).delay :=
      congrArg PvVault.delay eV
    have hle : (ixReq ix).toNat ≤ (vaultOf c vault).totalShares.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)
    have hd : (σ S).readU64 (vd S + PvOff.totalShares) ≠ 0 := by
      rw [rb]
      intro h
      rw [h] at hle
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) hle)
    have hq : floorMulDiv ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares)).toNat
        (equity (pflOf c pfl)).toNat ((σ S).readU64 (vd S + PvOff.totalShares)).toNat < 2 ^ 64 := by
      rw [xw, rb]
      exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hle)) (UInt64.toNat_lt _)
    have guard : (decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) > 0) &&
        decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) ≤
          (σ S).readU64 (rd S + PvRecOff.shares)) &&
        decide ((σ S).readU64 (rd S + PvRecOff.shares) ≤ (σ S).readU64 (vd S + PvOff.totalShares)) &&
        decide ((σ S).readU64 (vd S + PvOff.totalShares) -
          (σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) ≥ DEAD_PV_SHARES)) = true := by
      rw [xw, ra, rb]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
    have noPend : ((σ S).readU64 (rd S + PvRecOff.pendingWithdrawShares) == 0) = true :=
      beq_iff_eq.mpr ((congrArg PvRec.pending eR).trans idle)
    have room64 : StackRoom (σ S) 264 := S.room (by decide)
    have ck : TxForward.TxExecState (fun _ => False) PercolatorVault.getClockSlot (σ S) c.slot
        (Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot (σ S))) ∧ _ :=
      (fwd_clock_of PercolatorVault.getClockSlot) (σ S) room align
    have mkS := fun (w : SvmState) (acc : MemStackOr (σ S) w (fun _ => False)) =>
      fwd_mktStart S (i := 4) slot! acc (UInt64.ofNat (RM).length - 5)
    have nav := fun (t : SvmState) (m : Ptr) (acc : MemStackOr (σ S) t (fun _ => False)) (top : t.stackSp = m)
        (ctx : CtxAt t m _ _ _) (room : StackRoom t 200) =>
      fwd_nav S (iv := 0) (ip := 3) (iq := 4) slot! slot! slot! rfl rfl rfl N vfit F navFit acc top ctx room
    unfold Cur at *
    unfold handleRequestWithdrawVault PercolatorVault.requireNonDup checkPvVault accruePvReceipt
    generalize TxSlotBundle.sPre S.slots = sPre at *
    generalize TxBuilderAuto.ixSlice S.slots = ixs at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    svm_fwd_step
    svm_fwd_step using [c1]
    svm_fwd_step using [c2]
    svm_fwd_step using [c3]
    svm_fwd_step using [c4]
    iterate 28 svm_fwd_step
    svm_fwd_step using [ck.1]
    generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot sPre) = w at *
    obtain ⟨ckc, hsp⟩ := ck
    have hmem := ckc.mem
    have dW := (hmem.readU64_outside vSpan (off := PvOff.withdrawDelaySlots) (by decide) (fun _ _ h => h)).trans rdl
    have dueW : c.slot.toNat + (w.readU64 (vd S + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64 := by
      rw [dW]
      exact due
    show TxForward.TxExecution _ _ _ _
    iterate 2 svm_fwd_step
    simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [mkS w hmem]
    refine fwd_ctx room64 hsp fun m s5 fS top ctx room5 => ?_
    have acc5 := hmem.trans_same fS
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [nav s5 m acc5 top ctx room5]
    rename_i r u _ _ hr room8 fN
    subst hr
    dsimp only
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_payout _ _ _ u hd hq room8]
    rename_i payout mS _ _ hpay _ _ fM
    subst hpay
    have accM := (acc5.trans_same fN).trans_same fM
    have vwM : (mS.readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true := by
      rw [accM.readU8_outside (hdrSpan fv) (off := ABI.accIsWritableOffset) (by decide) (fun h => h)]
      exact vW
    have pM := (accM.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide) (fun _ _ h => h)).trans rpend
    have addM : (mS.readU64 (vd S + PvOff.totalPendingShares)).toNat + (sPre.readU64 (ixs.ptr + ixShares)).toNat <
        2 ^ 64 := by
      rw [pM, xw]
      exact fitPend
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    wstep h1 s1
    have e1 : PvRec.read s1 (rd S) = recOf c receipt := by
      rw [Eq.symm h1, rec_keep E mS _ _ (by decide), PvRec.read_eq_of_memStackOr rSpan accM fun _ _ h => h, eR]
    simp only [bind_assoc]
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    wstep h2 s2
    wstep h3 s3
    wstep h4 s4
    wstep h5 s5
    wstep h6 s6
    refine ⟨(), _, (TxForward.fwd_storeU64 (rd S) PvRecOff.exitCapPayout _ s6 (rSpan.field_noWrap
      (off := PvRecOff.exitCapPayout) (w := 8) (by decide)).2.1).weaken (pad _ (by decide)), ?_, ?_⟩
    · rw [wr_cap rSpan, Eq.symm h6, wr_unlock rSpan, Eq.symm h5, wr_request rSpan, Eq.symm h4, wr_pending rSpan,
        Eq.symm h3, wr_last rSpan, Eq.symm h2, wr_cum rSpan, e1,
        show s1.readU64 (rd S + PvRecOff.shares) = _ from congrArg PvRec.shares e1,
        show s1.readU64 (rd S + PvRecOff.pendingWithdrawShares) = _ from congrArg PvRec.pending e1,
        show s1.readU64 (rd S + PvRecOff.lastAccrualSlot) = _ from congrArg PvRec.lastAccrual e1,
        show s1.readU64 (rd S + PvRecOff.cumShareSlots) = _ from congrArg PvRec.cum e1, dW, xw, rb]
      rfl
    · rw [vault_keep E _ PvRecOff.exitCapPayout _ (by decide), Eq.symm h6,
        vault_keep E _ PvRecOff.withdrawUnlockSlot _ (by decide), Eq.symm h5,
        vault_keep E _ PvRecOff.withdrawRequestSlot _ (by decide), Eq.symm h4,
        vault_keep E _ PvRecOff.pendingWithdrawShares _ (by decide), Eq.symm h3,
        vault_keep E _ PvRecOff.lastAccrualSlot _ (by decide), Eq.symm h2,
        vault_keep E _ PvRecOff.cumShareSlots _ (by decide), Eq.symm h1, wr_total vSpan,
        PvVault.read_eq_of_memStackOr vSpan accM (fun _ _ h => h), eV, pM, xw])
  exact ⟨t, p, (post_view p ⟨1, slot!⟩ receipt (svm_codec PvRec) rfit).trans q,
    (post_view p ⟨0, slot!⟩ vault (svm_codec PvVault) vfit).trans qv⟩

/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`WithdrawVault`'s timer gate),
    priced at the exit cap `requested` snapshots. -/
theorem vault_request_matures_after_delay (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64} (F : ReqFresh S pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t c', ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      c' = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ c'.slot.toNat ∧ recOf c' receipt = requested c vault pfl ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot := by
  obtain ⟨t, p, q, -⟩ := vault_request_withdraw_exists (P := P) S signed R N F navFit tag len pos le tot dead idle due
    fitPend
  have q' : recOf (advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay)) receipt =
      requested c vault pfl ix (recOf c receipt) := q
  exact ⟨t, _, p, rfl, wait_of_delay due, q', q' ▸ pos, q' ▸ UInt64.le_refl _⟩

/-- **`CancelWithdrawVault` exists** (`S99`): for the receipt owner, compiled `dispatch` commits on any chain whose
    vault pending total covers the receipt's request, whatever the portfolio holds. It clears the request, restarts
    the risk clock (`cancelled`) and subtracts the receipt's pending shares from `totalPending`. -/
theorem vault_cancel_withdraw_exists (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) receipt =
        cancelled (recOf c receipt) c.slot ∧
      vaultOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) vault = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending } := by
  have E := entry S R
  obtain ⟨t, p, q, qv⟩ := commitStep (P := P) S (Q := fun t =>
      PvRec.read t (rd S) = cancelled (recOf c receipt) c.slot ∧ PvVault.read t (vd S) = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending }) signed
      ((dispatch_sel S packet).2 tag) (by
    have ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, _, pad, eV, eR⟩ := E
    have fv := S.facts 0 slot!
    have hp := TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts slot! (fun j _ => S.nonDup j)
    have rp : (σ S).readU64 (rd S + PvRecOff.pendingWithdrawShares) = (recOf c receipt).pending :=
      congrArg PvRec.pending eR
    have vp : (σ S).readU64 (vd S + PvOff.totalPendingShares) = (vaultOf c vault).totalPending :=
      congrArg PvVault.totalPending eV
    have ck : TxForward.TxExecState (fun _ => False) PercolatorVault.getClockSlot (σ S) c.slot
        (Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot (σ S))) ∧ _ :=
      (fwd_clock_of PercolatorVault.getClockSlot) (σ S) room align
    unfold handleCancelWithdrawVault checkPvVault accruePvReceipt
    generalize TxSlotBundle.sPre S.slots = sPre at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    iterate 15 svm_fwd_step
    svm_fwd_step using [ck.1]
    generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot sPre) = w at *
    have hmem := ck.1.mem
    have rpW := (hmem.readU64_outside rSpan (off := PvRecOff.pendingWithdrawShares) (by decide)
      (fun _ _ h => h)).trans rp
    have vpW := (hmem.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide) (fun _ _ h => h)).trans vp
    have sub : (w.readU64 (rd S + PvRecOff.pendingWithdrawShares)).toNat ≤
        (w.readU64 (vd S + PvOff.totalPendingShares)).toNat := by
      rw [rpW, vpW]
      exact UInt64.le_iff_toNat_le.mp pend
    have vwM : (w.readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true := by
      rw [hmem.readU8_outside (hdrSpan fv) (off := ABI.accIsWritableOffset) (by decide) (fun h => h)]
      exact vW
    show TxForward.TxExecution _ _ _ _
    iterate 5 svm_fwd_step
    wstep h1 s1
    have e1 : PvRec.read s1 (rd S) = recOf c receipt := by
      rw [Eq.symm h1, rec_keep E w _ _ (by decide), PvRec.read_eq_of_memStackOr rSpan hmem fun _ _ h => h, eR]
    simp only [bind_assoc]
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    wstep h2 s2
    wstep h3 s3
    wstep h4 s4
    wstep h5 s5
    wstep h6 s6
    wstep h7 s7
    refine ⟨(), _, (TxForward.fwd_storeU64 (rd S) PvRecOff.startSlot _ s7 (rSpan.field_noWrap
      (off := PvRecOff.startSlot) (w := 8) (by decide)).2.1).weaken (pad _ (by decide)), ?_, ?_⟩
    · rw [wr_start rSpan, Eq.symm h7, wr_cap rSpan, Eq.symm h6, wr_unlock rSpan, Eq.symm h5, wr_request rSpan,
        Eq.symm h4, wr_pending rSpan, Eq.symm h3, wr_last rSpan, Eq.symm h2, wr_cum rSpan, e1,
        show s1.readU64 (rd S + PvRecOff.shares) = _ from congrArg PvRec.shares e1,
        show s1.readU64 (rd S + PvRecOff.pendingWithdrawShares) = _ from congrArg PvRec.pending e1,
        show s1.readU64 (rd S + PvRecOff.lastAccrualSlot) = _ from congrArg PvRec.lastAccrual e1,
        show s1.readU64 (rd S + PvRecOff.cumShareSlots) = _ from congrArg PvRec.cum e1]
      rfl
    · rw [vault_keep E _ PvRecOff.startSlot _ (by decide), Eq.symm h7,
        vault_keep E _ PvRecOff.exitCapPayout _ (by decide), Eq.symm h6,
        vault_keep E _ PvRecOff.withdrawUnlockSlot _ (by decide), Eq.symm h5,
        vault_keep E _ PvRecOff.withdrawRequestSlot _ (by decide), Eq.symm h4,
        vault_keep E _ PvRecOff.pendingWithdrawShares _ (by decide), Eq.symm h3,
        vault_keep E _ PvRecOff.lastAccrualSlot _ (by decide), Eq.symm h2,
        vault_keep E _ PvRecOff.cumShareSlots _ (by decide), Eq.symm h1, wr_total vSpan,
        PvVault.read_eq_of_memStackOr vSpan hmem (fun _ _ h => h), eV, vpW, rpW])
  exact ⟨t, p, (post_view p ⟨1, slot!⟩ receipt (svm_codec PvRec) (Nat.le_of_eq R.rSize.symm)).trans q,
    (post_view p ⟨0, slot!⟩ vault (svm_codec PvVault) (Nat.le_of_eq R.vSize.symm)).trans qv⟩

/-- **Cancel, then re-request on an open portfolio** (`S99`): the owner's cancel commits (`ExitStep` at `S₁`), and
    a fresh `RequestWithdrawVault` commits from the cancelled chain in the same slot (`ExitStep` at the transported
    setup). `F` is `Fresh` on every chain that differs from `c` in the vault and receipt only, which the scan never
    reads. The receipt ends queuing exactly the new request at its new exit cap. -/
theorem vault_cancel_and_rerequest_exists {ix₂ : ByteArray}
    (S₁ : LocalTxSetup c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : LocalTxSetup c RM [owner] ix₂ pid) (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c)
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : ∀ {c' : Chain} (S' : LocalTxSetup c' RM [owner] ix₂ pid), c'.slot = c.slot →
      (∀ k ∉ [vault, receipt], c'.acctOrEmpty k = c.acctOrEmpty k) → ReqFresh S' pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag₁ : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    ∃ t₁ t₂, ExitStep P pid PercolatorVault.dispatch S₁ exitD t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] ix₂ pid,
        ExitStep P pid PercolatorVault.dispatch S₂' exitD t₂ ∧
        recOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) receipt =
          requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
        vaultOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) vault =
          { vaultOf c vault with
            totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ } := by
  obtain ⟨t₁, p₁, q₁, v₁⟩ := vault_cancel_withdraw_exists (P := P) S₁ signed R tag₁ packet pend
  have nv : pfl ≠ vault := S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 0 by decide))
  have nr : pfl ≠ receipt := S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))
  have hp := p₁.view pfl (show pfl ∉ [vault, receipt] by simp [nv, nr])
  have hP : pflOf (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) pfl = pflOf c pfl :=
    congrArg (fun a : ChainAcct => PortfolioHeader.readBytes a.data) hp
  have R₁ : Bound pid vault receipt owner (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) :=
    ⟨(p₁.shape vault).owner.trans R.vOwner, (p₁.shape vault).size.trans R.vSize, v₁ ▸ R.vMagic,
      (p₁.shape receipt).owner.trans R.rOwner, (p₁.shape receipt).size.trans R.rSize, q₁ ▸ R.rMagic, q₁ ▸ R.rVault,
      q₁ ▸ R.rMine⟩
  have N₁ : Pinned vault pfl perc (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) :=
    ⟨v₁ ▸ N.percKey, v₁ ▸ N.pflKey, hp ▸ N.owner, hp ▸ N.size, hP ▸ N.magic, hP ▸ N.fits⟩
  obtain ⟨t₂, p₂, q₂, v₂⟩ := vault_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed R₁ N₁
    (F _ rfl fun k hk => p₁.view k hk) (hP ▸ navFit) tag₂ len pos (q₁ ▸ le) (q₁ ▸ v₁ ▸ tot) (v₁ ▸ dead) (q₁ ▸ rfl)
    (v₁ ▸ due) (v₁ ▸ fitPend)
  refine ⟨t₁, t₂, p₁, _, p₂, q₂.trans ?_, v₂.trans ?_⟩
  · unfold requested
    rw [q₁, v₁, hP]
    rfl
  · rw [v₁]

/-- **Payout of a matured request** (`WithdrawVault`'s queue gate): with a delay set, a pending request covering
    `burn` and the unlock slot reached, `pvQueuedPayout` returns exactly `min(live, floor(burn * exitCap /
    pending))`, the live pro-rata share capped by the request-time snapshot (`exitCap` itself when `burn = pending`).
    The handler sends this amount through Core's `WithdrawCollateral` CPI, a step this file does not prove. -/
theorem fwd_queuedPayout {rData : Ptr} {s : SvmState} {delay burn live slot : UInt64} (hd : 0 < delay)
    (pos : 0 < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (le : burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (due : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ slot) (room : StackRoom s 8) :
    TxForward.TxExecution (fun _ => False) (pvQueuedPayout rData delay burn live slot) s fun r _ =>
      r = min live (UInt64.ofNat (floorMulDiv burn.toNat (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)) := by
  have md := fwd_md burn (s.readU64 (rData + PvRecOff.exitCapPayout))
    (s.readU64 (rData + PvRecOff.pendingWithdrawShares)) s (fun h => UInt64.lt_irrefl 0 (h ▸ pos))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le)))
      (UInt64.toNat_lt _)) room
  have g1 : decide (s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0) = true := decide_eq_true pos
  have g2 : decide (burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares)) = true := decide_eq_true le
  have g3 : decide (slot ≥ s.readU64 (rData + PvRecOff.withdrawUnlockSlot)) = true := decide_eq_true due
  unfold pvQueuedPayout pvExitCapLimit
  rw [ite_eq_left hd]
  show TxForward.TxExecution _ _ _ _
  iterate 6 svm_fwd_step
  svm_fwd_step using [md.1]
  exact ⟨_, _, TxForward.fwd_pure _ _, rfl⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd.")

end Percolator.Verify.PromiseVaultDelayedExitFwd

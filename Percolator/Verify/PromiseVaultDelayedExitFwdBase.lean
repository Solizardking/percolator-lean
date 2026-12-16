import Percolator.PercolatorVault
import LeanSVM.Verify.ConstructiveExitAuto

/-!
# PercolatorVault exit queue, forward (#200 G3, part 1): the shared frame

Compiled `PercolatorVault.dispatch` as `ConstructiveExitAuto.ExitStep`s over an arbitrary chain and `LocalTxSetup`.
This leaf has what every exit-queue transaction shares: the account lists (`exitMetas`, `M5`, `M11`, `exitD`), the
`Receipt` binding, the write footprint `exitWrites`, the `Kept` frame, `dispatch_sel`, `commit`, the serialized guard
facts `entry` and the payout step `fwd_payout`.
`ExitStep` runs under `serializeTx`, so every CPI goes to `defaultCpiHandler` (System and SPL Token only).
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault

variable {P : AgavePolicy} {pid vault receipt owner : Pubkey} {ow : Bool} {tail : List TxAccMeta} {c : Chain}
  {ix : ByteArray}

/-- Exit-queue accounts: `vault (W)`, `receipt (W)`, `owner (S, writable iff `ow`)`, then the handler's tail. -/
def exitMetas (vault receipt owner : Pubkey) (ow : Bool) (tail : List TxAccMeta) : List TxAccMeta :=
  ⟨vault, true⟩ :: ⟨receipt, true⟩ :: ⟨owner, ow⟩ :: tail

scoped macro "slot!" : term => `(by simp [exitMetas])
scoped notation "vd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
scoped notation "rd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)
scoped notation "u64" a:max off:max => byteArrayReadU64 (ChainAcct.data a) off
scoped notation "pk" a:max off:max => byteArrayReadPubkey (ChainAcct.data a) off

/-- The slots an exit-queue transaction writes: vault and receipt. -/
abbrev exitD {vault receipt owner : Pubkey} {ow : Bool} {tail : List TxAccMeta} :
    List (Fin (exitMetas vault receipt owner ow tail).length) := [⟨0, slot!⟩, ⟨1, slot!⟩]

/-- `RequestWithdrawVault` accounts. Proofs unfold it before stepping: `svm_fwd_step` matches facts syntactically. -/
abbrev M5 (vault receipt owner pfl perc : Pubkey) : List TxAccMeta :=
  exitMetas vault receipt owner false [⟨pfl, false⟩, ⟨perc, false⟩]

/-- `WithdrawVault` accounts. -/
abbrev M11 (vault receipt owner destTok dex pfl auth mint dexVault tokProg perc : Pubkey) : List TxAccMeta :=
  exitMetas vault receipt owner true [⟨destTok, true⟩, ⟨dex, true⟩, ⟨pfl, true⟩, ⟨auth, false⟩, ⟨mint, false⟩,
    ⟨dexVault, true⟩, ⟨tokProg, false⟩, ⟨perc, false⟩]

/-- The account cursor steps from slot `i` to slot `j` at state `s`. -/
abbrev Cur {ms : List TxAccMeta} {sg : List Pubkey} (S : LocalTxSetup c ms sg ix pid) (s : SvmState) (i j : Nat) :=
  TxForward.TxExecState (fun _ => False) (AccountView.nextCursor (S.slots.slotPtr i)) s (S.slots.slotPtr j) s

variable (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)

/-- An initialized vault and a live receipt of `owner` on it, both owned by the vault program. -/
structure Receipt (pid vault receipt owner : Pubkey) (c : Chain) : Prop where
  vOwner : (c.acctOrEmpty vault).owner = pid
  vSize : (c.acctOrEmpty vault).data.size = 304
  vMagic : byteArrayReadU32 (c.acctOrEmpty vault).data 0 = MAGIC_PVAULT
  rOwner : (c.acctOrEmpty receipt).owner = pid
  rSize : (c.acctOrEmpty receipt).data.size = 152
  rMagic : byteArrayReadU32 (c.acctOrEmpty receipt).data 0 = MAGIC_PVREC
  rVault : pk (c.acctOrEmpty receipt) 8 = vault
  rOwnerKey : pk (c.acctOrEmpty receipt) 40 = owner

/-- The only account bytes an exit-queue transaction writes: receipt `[88, 152)` and vault `totalPendingShares`. -/
def exitWrites (rData vData x : Ptr) : Prop := inSpan (rData + 88) 64 x ∨ inSpan (vData + 296) 8 x

/-- What an exit-queue transaction keeps: the receipt binding, its shares and deposit slot, and the vault's
    pinned programs, lockup, share supply and withdraw delay. -/
structure Kept (pid vault receipt owner : Pubkey) (c c' : Chain) : Prop where
  bound : Receipt pid vault receipt owner c'
  shares : u64 (c'.acctOrEmpty receipt) 72 = u64 (c.acctOrEmpty receipt) 72
  lastDeposit : u64 (c'.acctOrEmpty receipt) 80 = u64 (c.acctOrEmpty receipt) 80
  perc : pk (c'.acctOrEmpty vault) 8 = pk (c.acctOrEmpty vault) 8
  dex : pk (c'.acctOrEmpty vault) 40 = pk (c.acctOrEmpty vault) 40
  pfl : pk (c'.acctOrEmpty vault) 72 = pk (c.acctOrEmpty vault) 72
  lockup : u64 (c'.acctOrEmpty vault) 136 = u64 (c.acctOrEmpty vault) 136
  totalShares : u64 (c'.acctOrEmpty vault) 152 = u64 (c.acctOrEmpty vault) 152
  delay : u64 (c'.acctOrEmpty vault) 264 = u64 (c.acctOrEmpty vault) 264

/-- A field inside `[lo, lo + n)` of a valid span lies in that sub-span. -/
theorem span_mono {base sz off w lo n x : UInt64} (hv : SpanValid base sz) (h1 : lo.toNat ≤ off.toNat)
    (h2 : off.toNat + w.toNat ≤ lo.toNat + n.toNat) (h3 : lo.toNat + n.toNat ≤ sz.toNat)
    (h : inSpan (base + off) w x) : inSpan (base + lo) n x := by
  have a := (hv.field_noWrap (off := off) (w := w.toNat) (by omega)).1
  have b := (hv.field_noWrap (off := lo) (w := n.toNat) h3).1
  unfold inSpan at h ⊢
  omega

/-- A field entirely below or above `[lo, lo + n)` misses that sub-span. -/
theorem span_disj {base sz off w lo n x : UInt64} (hv : SpanValid base sz)
    (h1 : off.toNat + w.toNat ≤ lo.toNat ∨ lo.toNat + n.toNat ≤ off.toNat) (h2 : off.toNat + w.toNat ≤ sz.toNat)
    (h3 : lo.toNat + n.toNat ≤ sz.toNat) (h : inSpan (base + off) w x) : ¬ inSpan (base + lo) n x := by
  have a := (hv.field_noWrap (off := off) (w := w.toNat) h2).1
  have b := (hv.field_noWrap (off := lo) (w := n.toNat) h3).1
  unfold inSpan at h ⊢
  omega

/-- Widen the frame of one 8-byte field write to a sub-span containing it. -/
theorem frame_up {base sz : UInt64} {a b : SvmState} (hv : SpanValid base sz) (lo n off : UInt64)
    (h1 : lo.toNat ≤ off.toNat) (h2 : off.toNat + (8 : UInt64).toNat ≤ lo.toNat + n.toNat)
    (h3 : lo.toNat + n.toNat ≤ sz.toNat) (f : MemStackOr a b (inSpan (base + off) 8)) :
    MemStackOr a b (inSpan (base + lo) n) := f.weaken fun _ => span_mono hv h1 h2 h3

/-- The vault's clock read is the SDK's: same run, hence the same forward certificate. -/
theorem fwd_pvClock (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxForward.TxExecution (fun _ => False) PercolatorVault.getClockSlot s
      (fun r t => r = s.slot ∧ t.stackSp = s.stackSp - 40) := by
  obtain ⟨r, t, cert, post⟩ := TxForward.fwd_getClockSlot s room align
  refine ⟨r, t, { cert with run := ?_ }, post⟩
  have run := cert.run
  unfold PercolatorVault.getClockSlot
  unfold LeanSVM.getClockSlot LeanSVM.getClock at run
  unfold loadU64
  simpa only [bind_ok_iff, require_ok_iff, u64_add_0] using run

/-- `dispatch` on a serialized transaction runs the handler its opcode byte selects. -/
theorem dispatch_sel {ms : List TxAccMeta} {sg : List Pubkey} (S : LocalTxSetup c ms sg ix pid) (packet : 0 < ix.size) :
    (byteArrayRead ix 0 = 3 → PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      handleWithdrawVault ACC_MEM_LO S.slots.sPre) ∧
    (byteArrayRead ix 0 = 5 → PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre) ∧
    (byteArrayRead ix 0 = 6 → PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      handleCancelWithdrawVault ACC_MEM_LO S.slots.sPre) := by
  have len : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ packet))
  have byte : S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = byteArrayRead ix 0 := S.ixByte 0 packet
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, TxBuilderAuto.parseIxOnly_ok S.slots, SolanaM.require, len, loadU8, rawLoadU8,
    ↓reduceIte, SolanaM.pure, byte]
  refine ⟨fun tag => ?_, fun tag => ?_, fun tag => ?_⟩
  all_goals
    rw [tag]
    rfl

/-- Serialized-state facts every exit-queue handler checks on `vault`, `receipt` and `owner`. `svm_fwd_step` reads
    them from the context: `i0`/`i1` are never named, yet its dirty-span search times out without them. -/
structure Entry : Prop where
  rW : (S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) != 0) = true
  vW : (S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true
  oS : (S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsSignerOffset) != 0) = true
  vO : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) = readPubkey S.slots.sPre S.slots.progIdPtr
  rO : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 1)) = readPubkey S.slots.sPre S.slots.progIdPtr
  vL : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PvOff.size) = true
  rL : (S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) == PvRecOff.size) = true
  vM : (S.slots.sPre.readU32 ((vd S) + PvOff.magic) == MAGIC_PVAULT) = true
  rM : (S.slots.sPre.readU32 ((rd S) + PvRecOff.magic) == MAGIC_PVREC) = true
  rV : decide (readPubkey S.slots.sPre ((rd S) + PvRecOff.vault) =
    readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0))) = true
  rK : decide (readPubkey S.slots.sPre ((rd S) + PvRecOff.owner) =
    readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2))) = true
  vSpan : SpanValid (vd S) 304
  rSpan : SpanValid (rd S) 152
  i0 : 0 < (exitMetas vault receipt owner ow tail).length
  i1 : 1 < (exitMetas vault receipt owner ow tail).length
  room : StackRoom S.slots.sPre 41
  align : S.slots.sPre.stackSp.toNat % 8 = 0
  cross : ∀ o w p n : UInt64, o.toNat + w.toNat ≤ 152 → p.toNat + n.toNat ≤ 304 →
    ∀ x, inSpan ((rd S) + o) w x → ¬ inSpan ((vd S) + p) n x
  pad : ∀ off : UInt64, off.toNat + 8 ≤ 152 → ∀ x, inSpan ((rd S) + off) 8 x → dirtyData S.slots exitD x

/-- The guard facts hold on any bound receipt. -/
theorem entry (R : Receipt pid vault receipt owner c) : Entry S := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have fo := S.facts 2 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  have cross : ∀ o w p n : UInt64, o.toNat + w.toNat ≤ 152 → p.toNat + n.toNat ≤ 304 →
      ∀ x, inSpan ((rd S) + o) w x → ¬ inSpan ((vd S) + p) n x := by
    intro o w p n ho hp x hr hv
    have d : spansDisjoint ((rd S) + o) w ((vd S) + p) n := S.dataDisjoint (i := ⟨1, slot!⟩) (j := ⟨0, slot!⟩)
      (Fin.ne_of_val_ne Nat.one_ne_zero) (Nat.le_trans (rfit _ ho) (Nat.le_add_right _ _))
      (Nat.le_trans (vfit _ hp) (Nat.le_add_right _ _))
    unfold spansDisjoint at d
    unfold inSpan at hv hr
    omega
  exact ⟨bne_iff_ne.mpr (fr.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)),
    bne_iff_ne.mpr (fv.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)),
    bne_iff_ne.mpr (fo.signer_ne (List.mem_singleton_self _)), fv.owned R.vOwner, fr.owned R.rOwner,
    beq_iff_eq.mpr (fv.dataLen.trans (congrArg UInt64.ofNat R.vSize)),
    beq_iff_eq.mpr (fr.dataLen.trans (congrArg UInt64.ofNat R.rSize)),
    beq_iff_eq.mpr ((fv.readU32 0 (vfit _ (by decide))).trans R.vMagic),
    beq_iff_eq.mpr ((fr.readU32 0 (rfit _ (by decide))).trans R.rMagic),
    decide_eq_true ((fr.readPubkey 8 (rfit _ (by decide))).trans (R.rVault.trans fv.key.symm)),
    decide_eq_true ((fr.readPubkey 40 (rfit _ (by decide))).trans (R.rOwnerKey.trans fo.key.symm)),
    fv.spanValid (vfit _ (by decide)), fr.spanValid (rfit _ (by decide)), slot!, slot!, S.room (by decide),
    stack_aligned S, cross, fun off h _ => WireAuto.in_dirtyData_padded (i := ⟨1, slot!⟩) (by simp) rfl
      (Nat.le_trans h (Nat.le_trans (rfit _ (Nat.le_refl _)) (Nat.le_add_right _ _)))⟩

/-- A committed run whose account writes lie in `exitWrites` keeps every field of `Kept`. -/
theorem kept {prog : SvmProgram} {t : SvmState} (R : Receipt pid vault receipt owner c)
    (p : ExitStep P pid prog S exitD t) (frame : MemStackOr S.slots.sPre t (exitWrites (rd S) (vd S))) :
    Kept pid vault receipt owner c (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  have E := entry S R
  have rOut : ∀ off w : UInt64, off.toNat + w.toNat ≤ 88 → ∀ x, inSpan ((rd S) + off) w x →
      ¬ exitWrites (rd S) (vd S) x := fun off w h x hx hw =>
    hw.elim (span_disj E.rSpan (.inl h) (Nat.le_trans h (by decide)) (by decide) hx)
      (E.cross off w 296 8 (Nat.le_trans h (by decide)) (by decide) x hx)
  have vOut : ∀ off w : UInt64, off.toNat + w.toNat ≤ 296 → ∀ x, inSpan ((vd S) + off) w x →
      ¬ exitWrites (rd S) (vd S) x := fun off w h x hx hw =>
    hw.elim (fun hr => E.cross 88 64 off w (by decide) (Nat.le_trans h (by decide)) x hr hx)
      (span_disj E.vSpan (.inl h) (Nat.le_trans h (by decide)) (by decide) hx)
  have wv := p.readback (S.metaWritable ⟨0, slot!⟩ rfl)
  have wr := p.readback (S.metaWritable ⟨1, slot!⟩ rfl)
  have r64 := fun (off : UInt64) (h : off.toNat + 8 ≤ 88) =>
    ((TxForward.commitSlot_readU64 wr (rfit _ (Nat.le_trans h (by decide)))).trans
      (frame.readU64_outside E.rSpan (Nat.le_trans h (by decide)) (rOut off 8 h))).trans
      (fr.readU64 off (rfit _ (Nat.le_trans h (by decide))))
  have v64 := fun (off : UInt64) (h : off.toNat + 8 ≤ 296) =>
    ((TxForward.commitSlot_readU64 wv (vfit _ (Nat.le_trans h (by decide)))).trans
      (frame.readU64_outside E.vSpan (Nat.le_trans h (by decide)) (vOut off 8 h))).trans
      (fv.readU64 off (vfit _ (Nat.le_trans h (by decide))))
  have rKey := fun (off : UInt64) (h : off.toNat + 32 ≤ 88) =>
    ((TxForward.commitSlot_readPubkey wr (rfit _ (Nat.le_trans h (by decide)))).trans
      (frame.readPubkey_outside E.rSpan (Nat.le_trans h (by decide)) (rOut off 32 h))).trans
      (fr.readPubkey off (rfit _ (Nat.le_trans h (by decide))))
  have vKey := fun (off : UInt64) (h : off.toNat + 32 ≤ 296) =>
    ((TxForward.commitSlot_readPubkey wv (vfit _ (Nat.le_trans h (by decide)))).trans
      (frame.readPubkey_outside E.vSpan (Nat.le_trans h (by decide)) (vOut off 32 h))).trans
      (fv.readPubkey off (vfit _ (Nat.le_trans h (by decide))))
  have rMagic := ((TxForward.commitSlot_readU32 wr (rfit _ (by decide))).trans
    (frame.readU32_outside E.rSpan (by decide) (rOut 0 4 (by decide)))).trans (fr.readU32 0 (rfit _ (by decide)))
  have vMagic := ((TxForward.commitSlot_readU32 wv (vfit _ (by decide))).trans
    (frame.readU32_outside E.vSpan (by decide) (vOut 0 4 (by decide)))).trans (fv.readU32 0 (vfit _ (by decide)))
  exact ⟨⟨(p.shape vault).owner.trans R.vOwner, (p.shape vault).size.trans R.vSize, vMagic.trans R.vMagic,
    (p.shape receipt).owner.trans R.rOwner, (p.shape receipt).size.trans R.rSize, rMagic.trans R.rMagic,
    (rKey 8 (by decide)).trans R.rVault, (rKey 40 (by decide)).trans R.rOwnerKey⟩, r64 72 (by decide),
    r64 80 (by decide), vKey 8 (by decide), vKey 40 (by decide), vKey 72 (by decide), v64 136 (by decide),
    v64 152 (by decide), v64 264 (by decide)⟩

/-- Commit a handler run over the vault and receipt data as an `ExitStep` of `dispatch`. -/
theorem commitStep {h : Ptr → SolanaM Unit} {Q : SvmState → Prop} (signed : P.Signed [owner])
    (sel : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = h ACC_MEM_LO S.slots.sPre)
    (exec : TxForward.TxExecution (dirtyData S.slots exitD) (h ACC_MEM_LO) S.slots.sPre fun _ t => Q t) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧ Q t := by
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run := sel.trans cert.run
  exact ⟨t, ⟨constructive_local_step S signed run cert.mem (by svm_slots_writable), run⟩, post⟩

/-- `commitStep` for a run whose account writes lie in `exitWrites`, with its `Kept` frame. -/
theorem commit {h : Ptr → SolanaM Unit} {Q : SvmState → Prop}
    (signed : P.Signed [owner]) (R : Receipt pid vault receipt owner c)
    (sel : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = h ACC_MEM_LO S.slots.sPre)
    (exec : TxForward.TxExecution (dirtyData S.slots exitD) (h ACC_MEM_LO) S.slots.sPre fun _ t =>
      MemStackOr S.slots.sPre t (exitWrites (rd S) (vd S)) ∧ Q t) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧ Q t ∧
      Kept pid vault receipt owner c (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) :=
  let ⟨t, p, frame, post⟩ := commitStep S signed sel exec
  ⟨t, p, post, kept S R p frame⟩

/-- A join point after an `if` is a bind after the `if`. -/
theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (a b : SolanaM α) (k : α → SolanaM β) :
    (if p then a >>= k else b >>= k) = ((if p then a else b) >>= k) := by
  split
  · rfl
  · rfl

/-- The pro-rata payout `floor(a * b / d)`, with the `b = 0` shortcut the handlers take. -/
theorem fwd_payout (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (hr : StackRoom s 8) :
    TxForward.TxExecution (fun _ => False) (if b == 0 then pure 0 else Math.mulDiv64 a b d) s (fun q t =>
      q.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
        s.stackSp.toNat ≤ t.stackSp.toNat + 8) := by
  by_cases h : (b == 0) = true
  · rw [ite_eq_left h]
    refine ⟨0, s, TxForward.fwd_pure s 0, ?_, Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [beq_iff_eq.mp h]
    simp [floorMulDiv]
  · rw [ite_eq_right h]
    obtain ⟨q, t, cert, val, sp⟩ := TxForward.fwd_mulDiv64 a b d s hd hq hr
    have lo := hr.1
    refine ⟨q, t, cert, val, ?_⟩
    rcases sp with sp | sp
    · rw [sp]
      omega
    · rw [sp, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) lo]
      change _ - 8 ≤ _ ∧ _ ≤ _ - 8 + 8
      omega

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."

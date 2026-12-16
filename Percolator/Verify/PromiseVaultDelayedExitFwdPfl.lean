import Percolator.Verify.PromiseVaultDelayedExitFwdBase

/-!
# PercolatorVault exit queue, forward (#200 G3): the flat vault portfolio

`FlatNav` is a vault portfolio with no active leg and no initial margin, on chain data. `pflAt` carries what the
handlers read from it to any state whose account writes stay inside the vault and receipt data.
Shared handler steps: `fwd_ctx` (market context), `fwd_accrue` and `queue_frame` (receipt tail), `wstep` (one store).
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.PercolatorVault

variable {pid vault receipt owner pfl perc : Pubkey} {ow : Bool} {tail : List TxAccMeta} {c : Chain} {ix : ByteArray}
  (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)

local notation "pd" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)

/-- A flat vault portfolio pinned by the vault: what the exit handlers check about it, on chain data. -/
structure FlatNav (vault pfl perc : Pubkey) (c : Chain) : Prop where
  percKey : pk (c.acctOrEmpty vault) 8 = perc
  pflKey : pk (c.acctOrEmpty vault) 72 = pfl
  owner : (c.acctOrEmpty pfl).owner = perc
  size : (c.acctOrEmpty pfl).data.size = 976
  magic : byteArrayReadU32 (c.acctOrEmpty pfl).data 0 = MAGIC_PORTFOLIO
  idle : ∀ i < 8, byteArrayRead (c.acctOrEmpty pfl).data (144 + i * 104) = 0
  flat : u64 (c.acctOrEmpty pfl) 104 = 0
  fits : (u64 (c.acctOrEmpty pfl) 88).toNat + (u64 (c.acctOrEmpty pfl) 16).toNat < 2 ^ 64

/-- The vault and receipt data regions: every account byte an exit handler can write. -/
def dataW (rData vData x : Ptr) : Prop := inSpan (vData + 0) 304 x ∨ inSpan (rData + 0) 152 x

/-- The 88-byte header of a serialized slot is a valid span. -/
theorem hdrSpan {ms : List TxAccMeta} {sg : List Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n} {k : Nat}
    {hk : k < n} (f : SlotFacts b k hk) : SpanValid (b.slotPtr k) 88 := by
  have hf := f.fits
  have ha := f.above
  change _ ≤ _ ∧ _ + 88 < _
  omega

/-- A span inside any other slot misses the vault and receipt data. -/
theorem outside (R : Receipt pid vault receipt owner c)
    {k : Fin (exitMetas vault receipt owner ow tail).length} (k0 : k.val ≠ 0) (k1 : k.val ≠ 1) {p w x : UInt64}
    (hw : WithinSlot S.slots k p w)
    (hx : inSpan p w x) : ¬ dataW (rd S) (vd S) x := by
  have dv : spansDisjoint p w ((vd S) + 0) 304 := slots_disjoint hw (slot_data_subspan (i := ⟨0, slot!⟩) (off := 0)
    (w := 304) (S.nonDup _) (Nat.le_trans (Nat.le_of_eq R.vSize.symm) (Nat.le_add_right _ _)))
    (fun h => k0 (congrArg Fin.val h)) (S.nonDup _) (S.nonDup _)
  have dr : spansDisjoint p w ((rd S) + 0) 152 := slots_disjoint hw (slot_data_subspan (i := ⟨1, slot!⟩) (off := 0)
    (w := 152) (S.nonDup _) (Nat.le_trans (Nat.le_of_eq R.rSize.symm) (Nat.le_add_right _ _)))
    (fun h => k1 (congrArg Fin.val h)) (S.nonDup _) (S.nonDup _)
  unfold spansDisjoint at dv dr
  unfold dataW
  unfold inSpan at hx ⊢
  rintro (h | h)
  all_goals omega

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

/-- What the handlers read from the vault portfolio (slot `ip`, Core program in slot `iq`) at state `t`. -/
structure PflAt (ip iq : Nat) (pfl : Pubkey) (t : SvmState) : Prop where
  pkey : readPubkey t (AccountView.keyPtr (S.slots.slotPtr ip)) = pfl
  own : decide (readPubkey t (AccountView.ownerPtr (S.slots.slotPtr ip)) =
    readPubkey t (AccountView.keyPtr (S.slots.slotPtr iq))) = true
  len : (t.readU64 (S.slots.slotPtr ip + ABI.accDataLenOffset) == PflOff.size) = true
  mag : (t.readU32 ((pd S ip) + PflOff.magic) == MAGIC_PORTFOLIO) = true
  idle : ∀ i : UInt64, i < MAX_LEGS →
    t.readU8 ((pd S ip) + PflOff.headerSize + i * PflOff.legStride + LegOff.active) = 0
  cap : t.readU64 ((pd S ip) + PflOff.capital) = u64 (c.acctOrEmpty pfl) 88
  lock : t.readU64 ((pd S ip) + PflOff.totalLockedMm) = u64 (c.acctOrEmpty pfl) 16
  im : t.readU64 ((pd S ip) + PflOff.totalIm) = 0

/-- The portfolio facts hold at every state whose account writes stay inside the vault and receipt data. -/
theorem pflAt (R : Receipt pid vault receipt owner c)
    (N : FlatNav vault pfl perc c) {ip iq : Nat} (hp : ip < (exitMetas vault receipt owner ow tail).length)
    (hq : iq < (exitMetas vault receipt owner ow tail).length)
    (kp : S.slots.key ⟨ip, hp⟩ = pfl) (kq : S.slots.key ⟨iq, hq⟩ = perc) (p0 : ip ≠ 0) (p1 : ip ≠ 1) (q0 : iq ≠ 0)
    (q1 : iq ≠ 1) {t : SvmState} {W : Ptr → Prop} (acc : MemStackOr S.slots.sPre t W)
    (hW : ∀ x, W x → dataW (rd S) (vd S) x) : PflAt S ip iq pfl t := by
  have fp := S.facts ip hp
  have fq := S.facts iq hq
  have ae := S.acct_eq ⟨ip, hp⟩ pfl kp
  have sz : (S.slots.acct ⟨ip, hp⟩).data.size = 976 := ae ▸ N.size
  have pfit := fun (n : Nat) (h : n ≤ 976) => sz ▸ h
  have pSpan := fp.spanValid (w := 976) (pfit _ (by decide))
  have outP : ∀ off w : UInt64, off.toNat + w.toNat ≤ 976 → ∀ x, inSpan ((pd S ip) + off) w x → ¬ W x :=
    fun off w h x hx hw => outside S R (k := ⟨ip, hp⟩) p0 p1 (slot_data_subspan (S.nonDup _)
      (Nat.le_trans (pfit _ h) (Nat.le_add_right _ _))) hx (hW x hw)
  have outH : ∀ (k : Nat) (_ : k < (exitMetas vault receipt owner ow tail).length), k ≠ 0 → k ≠ 1 →
      ∀ off w : UInt64, off.toNat + w.toNat ≤ 88 →
      ∀ x, inSpan (S.slots.slotPtr k + off) w x → ¬ W x :=
    fun k hk k0 k1 off w h x hx hw => outside S R (k := ⟨k, hk⟩) k0 k1 (slot_subspan (S.nonDup _)
      (Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hx (hW x hw)
  refine ⟨(acc.readPubkey_outside (hdrSpan fp) (off := ABI.accKeyOffset) (by decide)
      (outH ip hp p0 p1 _ _ (by decide))).trans (fp.key.trans kp), decide_eq_true ?_, beq_iff_eq.mpr ?_,
    beq_iff_eq.mpr ?_, ?_, ?_, ?_, ?_⟩
  · exact ((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accOwnerOffset) (by decide)
      (outH ip hp p0 p1 _ _ (by decide))).trans (fp.owner.trans (ae ▸ N.owner))).trans
      ((acc.readPubkey_outside (hdrSpan fq) (off := ABI.accKeyOffset) (by decide)
        (outH iq hq q0 q1 _ _ (by decide))).trans (fq.key.trans kq)).symm
  · exact (acc.readU64_outside (hdrSpan fp) (off := ABI.accDataLenOffset) (by decide)
      (outH ip hp p0 p1 _ _ (by decide))).trans (fp.dataLen.trans (congrArg UInt64.ofNat sz))
  · exact (acc.readU32_outside pSpan (off := PflOff.magic) (by decide) (outP _ _ (by decide))).trans
      ((fp.readU32 0 (pfit _ (by decide))).trans (ae ▸ N.magic))
  · intro i lt
    have lt' : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
    have e976 : (976 : UInt64).toNat = 976 := rfl
    have ho : (PflOff.headerSize + i * PflOff.legStride + LegOff.active).toNat = 144 + i.toNat * 104 := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul]
      change ((144 + i.toNat * 104 % 2 ^ 64) % 2 ^ 64 + 0) % 2 ^ 64 = _
      omega
    have ea : (pd S ip) + PflOff.headerSize + i * PflOff.legStride + LegOff.active =
        (pd S ip) + (PflOff.headerSize + i * PflOff.legStride + LegOff.active) := by simp only [UInt64.add_assoc]
    rw [ea, acc.readU8_outside pSpan (by omega) (outP _ 1 (by
      change _ + 1 ≤ 976
      omega) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), fp.readU8 _ (pfit _ (by omega)), ho, ae]
    exact N.idle i.toNat lt'
  · exact (acc.readU64_outside pSpan (by decide) (outP _ _ (by decide))).trans
      ((fp.readU64 88 (pfit _ (by decide))).trans (ae ▸ rfl))
  · exact (acc.readU64_outside pSpan (by decide) (outP _ _ (by decide))).trans
      ((fp.readU64 16 (pfit _ (by decide))).trans (ae ▸ rfl))
  · exact (acc.readU64_outside pSpan (by decide) (outP _ _ (by decide))).trans
      ((fp.readU64 104 (pfit _ (by decide))).trans (ae ▸ N.flat))

/-- **NAV of a flat portfolio**: where the portfolio facts hold and the vault still pins it, `loadFreshPvNav`
    returns the realized capital `capital + totalLockedMm` twice (no unclaimed PnL) and changes nothing. -/
theorem fwd_nav {ip iq : Nat} (N : FlatNav vault pfl perc c) {t : SvmState}
    (A : PflAt S ip iq pfl t) (vkey : readPubkey t ((vd S) + PvOff.vaultPortfolio) = pfl) (mCtx slot : UInt64)
    (mode : UInt8) :
    TxForward.TxExecState (fun _ => False)
      (loadFreshPvNav (vd S) (S.slots.slotPtr ip) (S.slots.slotPtr iq) mCtx slot mode) t
      (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16,
        u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16) t := by
  obtain ⟨pkey, own, len, mag, idle, cap, lock, _⟩ := A
  have key : decide (readPubkey t (AccountView.keyPtr (S.slots.slotPtr ip)) =
      readPubkey t ((vd S) + PvOff.vaultPortfolio)) = true := decide_eq_true (pkey.trans vkey.symm)
  have scan : TxForward.TxExecState (fun _ => False) (scanPvPflPosPnlLoop (pd S ip) mCtx slot 0 0 mode) t 0 t :=
    TxForward.fwd_of_eq (scan_idle idle 8 0 0 rfl)
  have sum : (t.readU64 ((pd S ip) + PflOff.capital)).toNat + (t.readU64 ((pd S ip) + PflOff.totalLockedMm)).toNat <
      2 ^ 64 := by
    rw [cap, lock]
    exact N.fits
  have zero : (t.readU64 ((pd S ip) + PflOff.capital) + t.readU64 ((pd S ip) + PflOff.totalLockedMm)).toNat +
      (0 : UInt64).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have run : loadFreshPvNav (vd S) (S.slots.slotPtr ip) (S.slots.slotPtr iq) mCtx slot mode t =
      .ok (t.readU64 ((pd S ip) + PflOff.capital) + t.readU64 ((pd S ip) + PflOff.totalLockedMm),
        t.readU64 ((pd S ip) + PflOff.capital) + t.readU64 ((pd S ip) + PflOff.totalLockedMm) + 0) t := by
    clear cap lock N
    unfold loadFreshPvNav
    svm_fwd using [scan]
  rw [cap, lock, UInt64.add_zero] at run
  exact TxForward.fwd_of_eq run

/-- A store below `STACK_MEM_HI` has an empty account footprint. -/
theorem fwd_stackStore (p off v : UInt64) (s : SvmState) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    TxForward.TxExecState (fun _ => False) (storeU64 p off v) s () (s.writeU64 (p + off) v) :=
  let c := TxForward.fwd_storeU64 p off v s (Nat.le_trans h (by decide))
  { c with mem := WireAuto.MemStackOr.weaken_stack (fun _ hx => .inl (Nat.lt_of_lt_of_le hx.2 h)) c.mem }

/-- **Market context** (request and withdraw): after the clock read (`w.stackSp = s₀.stackSp - 40`), the 24-byte
    allocation and its three stores touch no account memory and leave stack room for the payout `mulDiv64`. -/
theorem fwd_ctx {α : Type} {W : Ptr → Prop} {Q : α → SvmState → Prop} {k : Ptr → SolanaM α} {s₀ w : SvmState}
    {x y z : UInt64} (room : StackRoom s₀ 128) (ha : w.stackSp = s₀.stackSp - 40)
    (next : ∀ m t, MemStackOr w t (fun _ => False) → StackRoom t 8 → t.stackSp.toNat = s₀.stackSp.toNat - 64 →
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
  have kb : ∀ k : UInt64, k.toNat ≤ 16 →
      (w.stackSp - (24 + 7 &&& 18446744073709551608) + k).toNat + 8 ≤ STACK_MEM_HI.toNat := fun k hk => by
    rw [u64_add_toNat_noWrap (by omega), mN]
    omega
  have k0 := kb 0 (by decide)
  have k8 := kb 8 (by decide)
  have k16 := kb 16 (by decide)
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step
  rename_i fA
  generalize w.stackSp - (24 + 7 &&& 18446744073709551608) = m at *
  svm_fwd_step using [fwd_stackStore]
  rename_i fS0
  svm_fwd_step using [fwd_stackStore]
  rename_i fS1
  svm_fwd_step using [fwd_stackStore]
  rename_i fS2
  refine next m _ (((fA.trans_same fS0).trans_same fS1).trans_same fS2) ?_ mN
  rw [StackRoom]
  change _ ≤ m.toNat ∧ m.toNat ≤ _
  omega

/-- A store reads back, and keeps the stack pointer. -/
theorem stored {s t : SvmState} {p v : UInt64} (h : s.writeU64 p v = t) : t.readU64 p = v ∧ t.stackSp = s.stackSp :=
  h ▸ ⟨SvmState.readU64_writeU64_same s p v, rfl⟩

/-- Run one store: name its frame `f` and post-state `s`, and match its readback (`stored`) against `e`. -/
scoped macro "wstep " f:ident e:rcasesPat s:ident : tactic => `(tactic| (
  svm_fwd_step
  rename_i $f:ident
  generalize h : SvmState.writeU64 _ _ _ = $s at *
  obtain $e:rcasesPat := stored h
  clear h
  show TxForward.TxExecution _ _ _ _))

/-- **Accrual**: `accruePvReceipt` succeeds on a valid receipt span and writes only receipt `[128, 152)`. -/
theorem fwd_accrue {rData : Ptr} (rSpan : SpanValid rData 152) (cur : UInt64) (s : SvmState) :
    TxForward.TxExecution (inSpan (rData + 128) 24) (accruePvReceipt rData cur) s fun _ _ => True := by
  have b6 := (rSpan.field_noWrap (off := PvRecOff.cumShareSlots) (w := 8) (by decide)).2.1
  have b7 := (rSpan.field_noWrap (off := PvRecOff.lastAccrualSlot) (w := 8) (by decide)).2.1
  unfold accruePvReceipt
  show TxForward.TxExecution _ _ _ _
  iterate 4 svm_fwd_step
  exact ⟨(), _, (TxForward.fwd_bind (TxForward.fwd_storeU64 _ _ _ _ b6) (TxForward.fwd_storeU64 _ _ _ _ b7)).weaken
    fun _ h => h.elim (span_mono rSpan (by decide) (by decide) (by decide))
      (span_mono rSpan (by decide) (by decide) (by decide)), trivial⟩

/-- **Queue stores**: the four request-field stores every exit-queue handler runs write only receipt `[88, 152)`,
    and pending shares (88), request slot (112) and unlock slot (96) survive the later stores. -/
theorem queue_frame {rData : Ptr} {s a b c t : SvmState} (rSpan : SpanValid rData 152)
    (f88 : MemStackOr s a (inSpan (rData + PvRecOff.pendingWithdrawShares) 8))
    (f112 : MemStackOr a b (inSpan (rData + PvRecOff.withdrawRequestSlot) 8))
    (f96 : MemStackOr b c (inSpan (rData + PvRecOff.withdrawUnlockSlot) 8))
    (f120 : MemStackOr c t (inSpan (rData + PvRecOff.exitCapPayout) 8)) :
    MemStackOr s t (inSpan (rData + 88) 64) ∧ t.readU64 (rData + 88) = a.readU64 (rData + 88) ∧
      t.readU64 (rData + 112) = b.readU64 (rData + 112) ∧ t.readU64 (rData + 96) = c.readU64 (rData + 96) := by
  have rb := fun (x y : SvmState) (o off : UInt64) (f : MemStackOr x y (inSpan (rData + o) 8))
      (d : off.toNat + (8 : UInt64).toNat ≤ o.toNat ∨ o.toNat + (8 : UInt64).toNat ≤ off.toNat)
      (h1 : off.toNat + 8 ≤ (152 : UInt64).toNat) (h2 : o.toNat + 8 ≤ (152 : UInt64).toNat) =>
    f.readU64_outside rSpan (off := off) h1 fun _ hx => span_disj rSpan d h1 h2 hx
  exact ⟨(((frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) f88).trans_same
      (frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) f112)).trans_same
      (frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) f96)).trans_same
      (frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) f120),
    (rb _ _ 120 88 f120 (.inl (by decide)) (by decide) (by decide)).trans ((rb _ _ 96 88 f96 (.inl (by decide))
      (by decide) (by decide)).trans (rb _ _ 112 88 f112 (.inl (by decide)) (by decide) (by decide))),
    (rb _ _ 120 112 f120 (.inl (by decide)) (by decide) (by decide)).trans
      (rb _ _ 96 112 f96 (.inr (by decide)) (by decide) (by decide)),
    rb _ _ 120 96 f120 (.inl (by decide)) (by decide) (by decide)⟩

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."

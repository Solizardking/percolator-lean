import Percolator.Verify.TypedShareLedgerInsWithdraw
import Percolator.Verify.TypedShareLedgerVaultTrace

/-!
Core definitions, pure timing lemmas, serialized pool/receipt readers, and
`PoolLedger` for Issue #138 (same-slot atomic deposit -> gain -> withdraw bounds
on insurance, buffer, and vault pools).
-/

namespace Percolator.Verify.TypedSameSlotPoolTypes

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace

inductive PoolKind where
  | insurance | buffer | vault

structure Pool where
  kind : PoolKind
  program : Pubkey
  key : Pubkey
  owner : Pubkey

structure Timing where
  cool : Nat
  delay : Nat

structure ReceiptClock where
  shares : Nat
  pending : Nat
  last : Nat
  unlock : Nat

def Timing.protectedPool (t : Timing) : Prop :=
  0 < t.cool ∨ 0 < t.delay

def eligible (t : Timing) (s : Nat) (r : ReceiptClock) : Nat :=
  if 0 < t.cool ∧ s < r.last + t.cool then 0
  else if 0 < t.delay then
    if r.unlock ≤ s then r.pending else 0
  else r.shares

structure Flow where
  receipt : Pubkey
  deposit : Nat
  burn : Nat
  payout : Nat

theorem deposit_cooldown_blocks (t : Timing) (s : Nat) (r : ReceiptClock)
    (hc : 0 < t.cool) (hd : r.last = s) : eligible t s r = 0 := by
  exact ite_eq_left (And.intro hc (by omega))

theorem fresh_queue_blocks (t : Timing) (s : Nat) (r : ReceiptClock)
    (hd : 0 < t.delay) (hp : r.pending = 0) : eligible t s r = 0 := by
  unfold eligible
  by_cases h : 0 < t.cool ∧ s < r.last + t.cool
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left hd]
    by_cases h2 : r.unlock ≤ s
    · rw [ite_eq_left h2, hp]
    · rw [ite_eq_right h2]

theorem request_not_mature (s d : Nat) (hd : 0 < d) : s < s + d := by
  omega

theorem zero_delay_eligible (s : Nat) (r : ReceiptClock) :
    eligible ⟨0, 0⟩ s r = r.shares := by
  unfold eligible
  simp

theorem ins_zero_delay_uncapped (r b : UInt64) (s : SvmState) :
    InsuranceModule.exitCapLimit r 0 b s = .ok 0xFFFFFFFFFFFFFFFF s := by
  unfold InsuranceModule.exitCapLimit
  simp

theorem vault_zero_delay_uncapped (r b live slot : UInt64) (s : SvmState) :
    PercolatorVault.pvQueuedPayout r 0 b live slot s = .ok live s := by
  unfold PercolatorVault.pvQueuedPayout
  simp

theorem eligible_zero_clock (t : Timing) (s : Nat) :
    eligible t s ⟨0, 0, 0, 0⟩ = 0 := by
  unfold eligible
  split
  · rfl
  · split
    · split
      · rfl
      · rfl
    · rfl

theorem eligible_after_request (t : Timing) (s : Nat) (r : ReceiptClock)
    (hd : 0 < t.delay) (hunlock : s < r.unlock) : eligible t s r = 0 := by
  unfold eligible
  by_cases h : 0 < t.cool ∧ s < r.last + t.cool
  · simp [h]
  · simp [h, hd, Nat.not_le.mpr hunlock]

theorem eligible_after_deposit_protected (t : Timing) (s : Nat) (r r' : ReceiptClock)
    (ht : t.protectedPool) (hlast : r'.last = s)
    (hpend : r'.pending = 0 ∨ (r'.pending = r.pending ∧ r'.unlock = r.unlock)) :
    eligible t s r' ≤ eligible t s r := by
  rcases ht with hc | hd
  · rw [deposit_cooldown_blocks t s r' hc hlast]
    exact Nat.zero_le _
  · by_cases hcool : 0 < t.cool
    · rw [deposit_cooldown_blocks t s r' hcool hlast]
      exact Nat.zero_le _
    · rcases hpend with h0 | ⟨hp, hu⟩
      · rw [fresh_queue_blocks t s r' hd h0]
        exact Nat.zero_le _
      · unfold eligible
        have hnc : ¬ (0 < t.cool ∧ s < r'.last + t.cool) := fun h => hcool h.1
        have hnc0 : ¬ (0 < t.cool ∧ s < r.last + t.cool) := fun h => hcool h.1
        simp [hnc, hnc0, hd, hp, hu]

theorem eligible_after_cancel (t : Timing) (s : Nat) (r r' : ReceiptClock)
    (hsh : r'.shares = r.shares) (hlast : r'.last = r.last) (hpend : r'.pending = 0) :
    eligible t s r' ≤ eligible t s r := by
  by_cases hd : 0 < t.delay
  · rw [fresh_queue_blocks t s r' hd hpend]
    exact Nat.zero_le _
  · unfold eligible
    simp [hlast, hsh, hd]

theorem eligible_after_withdraw (t : Timing) (s burn : Nat) (r r' : ReceiptClock)
    (hcool : 0 < t.cool → r.last + t.cool ≤ s)
    (hdelay : 0 < t.delay → burn ≤ r.pending ∧ r.unlock ≤ s ∧ r'.pending ≤ r.pending - burn)
    (hnodelay : t.delay = 0 → burn ≤ r.shares ∧ r'.shares ≤ r.shares - burn) :
    eligible t s r' + burn ≤ eligible t s r := by
  have hnc : ¬ (0 < t.cool ∧ s < r.last + t.cool) := by
    intro h
    have := hcool h.1
    omega
  by_cases hd : 0 < t.delay
  · obtain ⟨hle, hun, hsub⟩ := hdelay hd
    have hpre : eligible t s r = r.pending := by
      unfold eligible
      simp [hnc, hd, hun]
    have hpost : eligible t s r' ≤ r'.pending := by
      unfold eligible
      by_cases h1 : 0 < t.cool ∧ s < r'.last + t.cool
      · simp [h1]
      · simp [h1, hd]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    omega
  · have hd0 : t.delay = 0 := by omega
    obtain ⟨hle, hsub⟩ := hnodelay hd0
    have hpre : eligible t s r = r.shares := by
      unfold eligible
      simp [hnc, hd]
    have hpost : eligible t s r' ≤ r'.shares := by
      unfold eligible
      by_cases h1 : 0 < t.cool ∧ s < r'.last + t.cool
      · simp [h1]
      · simp [h1, hd]
    omega

/-- Read pool timing parameters (`cooldownSlots`/`lockupSlots` and `withdrawDelaySlots`). -/
def timing (p : Pool) (c : Chain) : Timing :=
  let d := (c.acctOrEmpty p.key).data
  match p.kind with
  | .insurance | .buffer =>
      ⟨(byteArrayReadU64 d InsPoolOff.cooldownSlots.toNat).toNat,
       (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat⟩
  | .vault =>
      ⟨(byteArrayReadU64 d PvOff.lockupSlots.toNat).toNat,
       (byteArrayReadU64 d PvOff.withdrawDelaySlots.toNat).toNat⟩

/-- Read receipt clock fields for a live receipt bound to `p.key` and owned by `p.owner`. -/
def receipt (p : Pool) (c : Chain) (r : Pubkey) : ReceiptClock :=
  let d := (c.acctOrEmpty r).data
  match p.kind with
  | .insurance | .buffer =>
      if liveReceiptB insReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey d InsRecOff.owner.toNat == p.owner) then
        ⟨(byteArrayReadU64 d InsRecOff.shares.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 d InsRecOff.withdrawUnlockSlot.toNat).toNat⟩
      else ⟨0, 0, 0, 0⟩
  | .vault =>
      if liveReceiptB vaultReceiptLayout p.program p.key c r &&
          (byteArrayReadPubkey d PvRecOff.owner.toNat == p.owner) then
        ⟨(byteArrayReadU64 d PvRecOff.shares.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.lastDepositSlot.toNat).toNat,
         (byteArrayReadU64 d PvRecOff.withdrawUnlockSlot.toNat).toNat⟩
      else ⟨0, 0, 0, 0⟩

def rights (p : Pool) (c : Chain) (r : Pubkey) : Nat :=
  eligible (timing p c) c.slot.toNat (receipt p c r)

def PoolLedger (p : Pool) (c : Chain) : Prop :=
  match p.kind with
  | .insurance =>
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat = 0 ∧
      ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c
  | .buffer =>
      byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat = 1 ∧
      ∃ keys dead, InsShareLedgerInv p.program p.key keys dead c
  | .vault =>
      ∃ keys dead, VaultShareLedgerInv p.program p.key keys dead c

theorem receipt_eq_of_acct_eq {p : Pool} {c d : Chain} {r : Pubkey}
    (h : d.accts r = c.accts r) : receipt p d r = receipt p c r := by
  have hdata : (d.acctOrEmpty r).data = (c.acctOrEmpty r).data := by
    simp only [Chain.acctOrEmpty, h]
  unfold receipt
  cases p.kind
  all_goals
    simp only [hdata, liveReceiptB, h]
    rfl

theorem receipt_eq_of_frame {p : Pool} {c d : Chain} {r : Pubkey} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P r) :
    receipt p d r = receipt p c r := by
  cases hc : c.accts r with
  | none =>
      cases hd : d.accts r with
      | none => exact receipt_eq_of_acct_eq (hd.trans hc.symm)
      | some a' =>
          have hsz := (frame.absent r clean hc a' hd).2
          have h1 : (0 == insReceiptLayout.size) = false := by decide
          have h2 : (0 == vaultReceiptLayout.size) = false := by decide
          unfold receipt
          cases p.kind
          all_goals
            simp only [liveReceiptB, hc, hd, hsz, h1, h2, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ite_false]
  | some a =>
      obtain ⟨b, hb, hown, hdata, _⟩ := frame.present r a clean hc
      have ha : (c.acctOrEmpty r).data = a.data := by simp only [Chain.acctOrEmpty, hc]
      have hb' : (d.acctOrEmpty r).data = b.data := by simp only [Chain.acctOrEmpty, hb]
      unfold receipt
      cases p.kind
      all_goals
        simp only [ha, hb', hdata, liveReceiptB, hc, hb, hown]

theorem timing_eq_of_acct_eq {p : Pool} {c d : Chain}
    (h : d.accts p.key = c.accts p.key) : timing p d = timing p c := by
  have hdata : (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
    simp only [Chain.acctOrEmpty, h]
  unfold timing
  cases p.kind
  all_goals simp only [hdata]

theorem timing_eq_of_frame {p : Pool} {c d : Chain} {P : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c d P) (clean : ¬ P p.key) :
    timing p d = timing p c := by
  cases hc : c.accts p.key with
  | none =>
      cases hd : d.accts p.key with
      | none => exact timing_eq_of_acct_eq (hd.trans hc.symm)
      | some a' =>
          have hsz := (frame.absent p.key clean hc a' hd).2
          have hempty : a'.data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hsz
          have hdata : (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
            simp only [Chain.acctOrEmpty, hc, hd, hempty]
          unfold timing
          cases p.kind
          all_goals simp only [hdata]
  | some a =>
      obtain ⟨b, hb, _, hdata, _⟩ := frame.present p.key a clean hc
      have ha : (c.acctOrEmpty p.key).data = a.data := by simp only [Chain.acctOrEmpty, hc]
      have hb' : (d.acctOrEmpty p.key).data = b.data := by simp only [Chain.acctOrEmpty, hb]
      unfold timing
      cases p.kind
      all_goals simp only [ha, hb', hdata]

/-! ### Shared `TxSlotBundle` / `commitTx` / `SlotReadback` Helpers -/

theorem commitTx_mem_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s t : SvmState} (mem : s.mem = t.mem) :
    commitTx c metas signers s = commitTx c metas signers t := by
  have read (key : Pubkey) (p : Ptr) (exec : Bool) :
      readChainAcctFromSlot s key p exec = readChainAcctFromSlot t key p exec := by
    cases s
    cases t
    dsimp only at mem
    cases mem
    rfl
  have go (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) :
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

section SlotHelpers

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}

theorem slot_size_toNat (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
  UInt64.toNat_ofNat_of_lt' (by
    have := (b.slot_info nd).2.1
    change (b.acct i).data.size < 2 ^ 64
    omega)

theorem progId_span (b : TxSlotBundle c metas signers ix progId n) (h0 : 0 < n) (nd0 : b.nonDup ⟨0, h0⟩ = true) :
    SpanValid b.progIdPtr 32 := by
  have hb := b.disj_progId nd0
  have hl := (b.slot_info nd0).1
  have hs : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, hb.2⟩

theorem progId_read_of_mem (b : TxSlotBundle c metas signers ix progId n) (h0 : 0 < n)
    (nd0 : b.nonDup ⟨0, h0⟩ = true) {s : SvmState} (hMem : s.mem = b.sPre.mem) :
    readPubkey s b.progIdPtr = progId := by
  have hUnch : AccMemUnchanged s b.sPre b.progIdPtr 32 := fun x _ => congrFun hMem x
  have hEq := hUnch.readPubkey (progId_span b h0 nd0) (off := 0) (by decide)
  simp only [u64_add_0] at hEq
  exact hEq.trans (serializeTx_progId_eq c metas signers ix progId b.hB)

theorem slot_owner_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hOwn : accOwner s (b.slotPtr i.val) = progId) : (b.acct i).owner = progId :=
  ((b.slot_hdr_info_of_unchanged nd hdr).2.1).symm.trans hOwn

theorem slot_size_eq_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) {sz : UInt64}
    (hSz : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) : (b.acct i).data.size = sz.toNat := by
  rw [(b.slot_hdr_info_of_unchanged nd hdr).2.2.1] at hSz
  exact (slot_size_toNat b nd).symm.trans (congrArg UInt64.toNat hSz)

theorem slot_size_ge_of_hdr (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) {sz : UInt64}
    (hSz : sz ≤ s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)) : sz.toNat ≤ (b.acct i).data.size := by
  have h1 := UInt64.le_iff_toNat_le.mp hSz
  rwa [(b.slot_hdr_info_of_unchanged nd hdr).2.2.1, slot_size_toNat b nd] at h1

theorem slot_writable_of_mem (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem)
    (hWr : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) : TxCommitFrame.WritableSlot b i :=
  ⟨nd, (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp (by
    change s.mem _ ≠ 0 at hWr
    simpa only [hMem, TxSlotBundle.sPre] using hWr)⟩

theorem slot_subspan_zero (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {w : UInt64} (hFit : w.toNat ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w := by
  simpa only [UInt64.add_zero] using
    FrameAuto.slot_subspan (b := b) (i := i) (off := 0) (w := w) nd (by
      simp only [FrameAuto.slotSize, UInt64.toNat_zero, Nat.zero_add]
      exact hFit)

theorem slot_pre_readU64 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    s.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat :=
  ((AccMemUnchanged.readU64 (fun x _ => congrFun hMem.symm x) (b.slot_spanValid nd).1 (off := off)
    (by rwa [slot_size_toNat b nd])).symm).trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU64 c metas signers ix progId b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit)

theorem slot_pre_readU32 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    s.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat :=
  ((AccMemUnchanged.readU32 (fun x _ => congrFun hMem.symm x) (b.slot_spanValid nd).1 (off := off)
    (by rwa [slot_size_toNat b nd])).symm).trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU32 c metas signers ix progId b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit)

theorem slot_pre_readU8 (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat < (b.acct i).data.size) :
    s.readU8 (b.dataPtr i.val + off) = byteArrayRead (b.acct i).data off.toNat :=
  ((AccMemUnchanged.readU8 (fun x _ => congrFun hMem.symm x) (b.slot_spanValid nd).1 (off := off)
    (by rwa [slot_size_toNat b nd])).symm).trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readU8 c metas signers ix progId b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit)

theorem slot_pre_readPubkey (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    {s : SvmState} (hMem : s.mem = b.sPre.mem) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    readPubkey s (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat :=
  ((AccMemUnchanged.readPubkey (fun x _ => congrFun hMem.symm x) (b.slot_spanValid nd).1 (off := off)
    (by rwa [slot_size_toNat b nd])).symm).trans (by
      simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr,
        TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using
        serializeTx_slot_readPubkey c metas signers ix progId b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit)

theorem slot_post_readU64 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU64 (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (by have := rb.span_valid.2
                                                                 omega)]
  simp only [UInt64.ofNat_toNat]
  exact (unch.readU64 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readU32 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (by have := rb.span_valid.2
                                                                 omega)]
  simp only [UInt64.ofNat_toNat]
  exact (unch.readU32 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readU8 {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat < (b.acct i).data.size) :
    byteArrayRead ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      written.readU8 (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayRead_readByteArray _ _ _ _ fit, UInt64.ofNat_toNat]
  exact (unch.readU8 (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

theorem slot_post_readPubkey {written final : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (nd : b.nonDup i = true)
    (rb : TxCommitFrame.SlotReadback b final i)
    (unch : AccMemUnchanged written final (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c metas signers final).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey written (b.dataPtr i.val + off) := by
  rw [rb.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ fit (by have := rb.span_valid.2
                                                                    omega)]
  simp only [UInt64.ofNat_toNat]
  exact (unch.readPubkey (b.slot_spanValid nd).1 (off := off) (by rwa [slot_size_toNat b nd])).symm

end SlotHelpers

theorem ins_rights_zero_of_not_live {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hnl : liveReceiptB insReceiptLayout p.program p.key c r = false) : rights p c r = 0 := by
  have hrc : receipt p c r = ⟨0, 0, 0, 0⟩ := by
    rcases hk with h | h
    all_goals simp only [receipt, h, hnl, Bool.false_and, Bool.false_eq_true, ite_false]
  simp only [rights, hrc, eligible_zero_clock]

theorem ins_rights_zero_of_not_owner {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (hno : (byteArrayReadPubkey (c.acctOrEmpty r).data InsRecOff.owner.toNat == p.owner) = false) :
    rights p c r = 0 := by
  have hrc : receipt p c r = ⟨0, 0, 0, 0⟩ := by
    rcases hk with h | h
    all_goals simp only [receipt, h, hno, Bool.and_false, Bool.false_eq_true, ite_false]
  simp only [rights, hrc, eligible_zero_clock]

theorem vault_rights_zero_of_not_live {p : Pool} {c : Chain} {r : Pubkey} (hk : p.kind = .vault)
    (hnl : liveReceiptB vaultReceiptLayout p.program p.key c r = false) : rights p c r = 0 := by
  simp only [rights, receipt, hk, hnl, Bool.false_and, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem vault_rights_zero_of_not_owner {p : Pool} {c : Chain} {r : Pubkey} (hk : p.kind = .vault)
    (hno : (byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner) = false) :
    rights p c r = 0 := by
  simp only [rights, receipt, hk, hno, Bool.and_false, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem zeroWords_slot_linked (p o c : UInt64) {s t : SvmState}
    (run : CPI.zeroWords p o c s = .ok () t) :
    t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction hn : c.toNat generalizing o c s with
  | zero =>
      have hc0 : c = 0 := UInt64.toNat_inj.mp hn
      rw [CPI.zeroWords.eq_def] at run
      simp only [beq_iff_eq.mpr hc0, ↓reduceDIte] at run
      cases run
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hne : (c == 0) = false := beq_false_of_ne fun h => by
        rw [h] at hn
        contradiction
      rw [CPI.zeroWords.eq_def] at run
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, hs, rest⟩ := (bind_ok_iff ..).mp run
      cases hs
      exact ih (o + 8) (c - 1) (s := s.writeU64 (p + o) 0) rest (by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega)

end Percolator.Verify.TypedSameSlotPoolTypes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolTypes."

#print axioms Percolator.Verify.TypedSameSlotPoolTypes.deposit_cooldown_blocks
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.fresh_queue_blocks
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.ins_zero_delay_uncapped
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.vault_zero_delay_uncapped
#print axioms Percolator.Verify.TypedSameSlotPoolTypes.eligible_after_withdraw

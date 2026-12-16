import Percolator.Verify.AbstractExactVaultSpecAlgebra
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.Hygiene

/-! # Exact Vault Spec Keystone: Record Model And Field-Frame Kit (Issue #171)

`VaultRec` and `ReceiptRec` are the record views of a `PercolatorVault` vault and receipt account.
`Kept s t base len dirty` says `t` agrees with `s` on a valid span outside a list of dirty fields,
each given as `(offset, width)`. One `Kept` fact turns into an exact record equation through
`VaultRec.read_ledger`, `VaultRec.read_same`, `ReceiptRec.read_words` and `ReceiptRec.read_same`,
so a handler proof states its write footprint once and never re-proves a field frame. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecModel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
export Percolator.Verify.AbstractExactVaultSpecAlgebra (clear InDirty)
open Percolator.Verify.AbstractExactVaultSpecAlgebra (not_inDirty_of_clear)

/-- Agreement on a valid account-memory span. The direction is post-state to pre-state. -/
structure RegionAgreement (s t : SvmState) (base len : Ptr) : Prop where
  valid : SpanValid base len
  bytes : memEqRange t.mem s.mem base len

namespace RegionAgreement

theorem subspan {s t : SvmState} {base len off width : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + width.toNat ≤ len.toNat) :
    RegionAgreement s t (base + off) width :=
  ⟨h.valid.subspan fit, fun x hx => h.bytes x (h.valid.inSpan_sub fit hx)⟩

theorem readU8 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 1 ≤ len.toNat) :
    t.readU8 (base + off) = s.readU8 (base + off) :=
  readU8_eq_of_memEqRange (h.subspan fit).bytes

theorem readU32 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 4 ≤ len.toNat) :
    t.readU32 (base + off) = s.readU32 (base + off) :=
  readU32_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

theorem readU64 {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 8 ≤ len.toNat) :
    t.readU64 (base + off) = s.readU64 (base + off) :=
  readU64_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

theorem readKey {s t : SvmState} {base len off : Ptr}
    (h : RegionAgreement s t base len) (fit : off.toNat + 32 ≤ len.toNat) :
    readPubkey t (base + off) = readPubkey s (base + off) :=
  readPubkey_eq_of_memEqRange (h.valid.field_noWrap fit).2.1 (h.subspan fit).bytes

end RegionAgreement

/-- `t` agrees with `s` on the valid span `[base, base + len)` outside the dirty fields. -/
structure Kept (s t : SvmState) (base len : Ptr) (dirty : List (Nat × Nat)) : Prop where
  valid : SpanValid base len
  bytes : ∀ x, inSpan base len x → ¬ InDirty base dirty x → t.mem x = s.mem x

namespace Kept
variable {s t u : SvmState} {base len : Ptr} {dirty dirty' : List (Nat × Nat)}

theorem refl (valid : SpanValid base len) (s : SvmState) : Kept s s base len [] := ⟨valid, fun _ _ _ => rfl⟩

theorem mono (K : Kept s t base len dirty) (sub : ∀ f ∈ dirty, f ∈ dirty') : Kept s t base len dirty' :=
  ⟨K.valid, fun x hx out => K.bytes x hx fun ⟨f, hf, hin⟩ => out ⟨f, sub f hf, hin⟩⟩

theorem trans (K : Kept s t base len dirty) (K' : Kept t u base len dirty') :
    Kept s u base len (dirty ++ dirty') :=
  ⟨K.valid, fun x hx out =>
    (K'.bytes x hx fun ⟨f, hf, hin⟩ => out ⟨f, List.mem_append_right _ hf, hin⟩).trans
      (K.bytes x hx fun ⟨f, hf, hin⟩ => out ⟨f, List.mem_append_left _ hf, hin⟩)⟩

/-- A whole-span agreement is a `Kept` with no dirty field. -/
theorem of_region (R : RegionAgreement s t base len) : Kept s t base len [] :=
  ⟨R.valid, fun x hx _ => R.bytes x hx⟩

theorem toRegion (K : Kept s t base len []) : RegionAgreement s t base len :=
  ⟨K.valid, fun x hx => K.bytes x hx fun ⟨_, hf, _⟩ => nomatch hf⟩

/-- A symbolic frame whose footprint, restricted to the span, lies in the dirty fields. -/
theorem of_frame {W : Ptr → Prop} (F : SymFrame W s t) (valid : SpanValid base len)
    (above : s.stackSp.toNat ≤ base.toNat) (sub : ∀ x, inSpan base len x → W x → InDirty base dirty x) :
    Kept s t base len dirty :=
  ⟨valid, fun x hx out => F.mem x fun h => h.elim (fun low => Nat.not_lt_of_ge (Nat.le_trans above hx.1) low)
    fun w => out (sub x hx w)⟩

/-- Byte agreement on a fitting field that avoids every dirty field. -/
theorem memEq (K : Kept s t base len dirty) {off w : Ptr} (fit : off.toNat + w.toNat ≤ len.toNat)
    (cl : clear dirty off.toNat w.toNat = true) : memEqRange t.mem s.mem (base + off) w := fun x hx => by
  have nat := (K.valid.field_noWrap (w := w.toNat) fit).1
  unfold inSpan at hx
  exact K.bytes x (K.valid.inSpan_sub fit hx) (not_inDirty_of_clear base x dirty _ _ cl (nat ▸ hx.1) (nat ▸ hx.2))

theorem readU8 (K : Kept s t base len dirty) {off : Ptr} (fit : off.toNat + 1 ≤ len.toNat)
    (cl : clear dirty off.toNat 1 = true) : t.readU8 (base + off) = s.readU8 (base + off) :=
  readU8_eq_of_memEqRange (K.memEq (w := 1) fit cl)

theorem readU32 (K : Kept s t base len dirty) {off : Ptr} (fit : off.toNat + 4 ≤ len.toNat)
    (cl : clear dirty off.toNat 4 = true) : t.readU32 (base + off) = s.readU32 (base + off) :=
  readU32_eq_of_memEqRange (K.valid.field_noWrap fit).2.1 (K.memEq (w := 4) fit cl)

theorem readU64 (K : Kept s t base len dirty) {off : Ptr} (fit : off.toNat + 8 ≤ len.toNat)
    (cl : clear dirty off.toNat 8 = true) : t.readU64 (base + off) = s.readU64 (base + off) :=
  readU64_eq_of_memEqRange (K.valid.field_noWrap fit).2.1 (K.memEq (w := 8) fit cl)

theorem readKey (K : Kept s t base len dirty) {off : Ptr} (fit : off.toNat + 32 ≤ len.toNat)
    (cl : clear dirty off.toNat 32 = true) : readPubkey t (base + off) = readPubkey s (base + off) :=
  readPubkey_eq_of_memEqRange (K.valid.field_noWrap fit).2.1 (K.memEq (w := 32) fit cl)

end Kept

/-- Record view of a vault account (`PvOff`). -/
structure VaultRec where
  magic : UInt32
  pdaBump : UInt8
  allowedCount : UInt8
  percProg : Pubkey
  dex : Pubkey
  vaultPortfolio : Pubkey
  vaultFeeTok : Pubkey
  lockupSlots : UInt64
  depositCap : UInt64
  totalShares : UInt64
  minDeposit : UInt64
  allowedMatcherProg : Pubkey
  allowedMarkets : List UInt64
  withdrawDelaySlots : UInt64
  totalDeposited : UInt64
  totalTakeoverFees : UInt64
  totalTakeoverCount : UInt64
  totalPendingShares : UInt64

/-- The vault record stored at data pointer `v` in state `s`. -/
def VaultRec.read (s : SvmState) (v : Ptr) : VaultRec where
  magic := s.readU32 (v + PvOff.magic)
  pdaBump := s.readU8 (v + PvOff.pdaBump)
  allowedCount := s.readU8 (v + PvOff.allowedCount)
  percProg := readPubkey s (v + PvOff.percProg)
  dex := readPubkey s (v + PvOff.dex)
  vaultPortfolio := readPubkey s (v + PvOff.vaultPortfolio)
  vaultFeeTok := readPubkey s (v + PvOff.vaultFeeTok)
  lockupSlots := s.readU64 (v + PvOff.lockupSlots)
  depositCap := s.readU64 (v + PvOff.depositCap)
  totalShares := s.readU64 (v + PvOff.totalShares)
  minDeposit := s.readU64 (v + PvOff.minDeposit)
  allowedMatcherProg := readPubkey s (v + PvOff.allowedMatcherProg)
  allowedMarkets := [s.readU64 (v + 200), s.readU64 (v + 208), s.readU64 (v + 216), s.readU64 (v + 224),
    s.readU64 (v + 232), s.readU64 (v + 240), s.readU64 (v + 248), s.readU64 (v + 256)]
  withdrawDelaySlots := s.readU64 (v + PvOff.withdrawDelaySlots)
  totalDeposited := s.readU64 (v + PvOff.totalDeposited)
  totalTakeoverFees := s.readU64 (v + PvOff.totalTakeoverFees)
  totalTakeoverCount := s.readU64 (v + PvOff.totalTakeoverCount)
  totalPendingShares := s.readU64 (v + PvOff.totalPendingShares)

/-- The five mutable ledger words of a vault: shares, deposited, takeover fees, takeover count, pending. -/
def vaultLedger : List (Nat × Nat) := [(152, 8), (272, 8), (280, 8), (288, 8), (296, 8)]

/-- Exact vault record after any step that only dirties ledger words: configuration is unchanged. -/
theorem VaultRec.read_ledger {s t : SvmState} {v : Ptr} (K : Kept s t v PvOff.size vaultLedger) :
    VaultRec.read t v = { VaultRec.read s v with
      totalShares := t.readU64 (v + PvOff.totalShares)
      totalDeposited := t.readU64 (v + PvOff.totalDeposited)
      totalTakeoverFees := t.readU64 (v + PvOff.totalTakeoverFees)
      totalTakeoverCount := t.readU64 (v + PvOff.totalTakeoverCount)
      totalPendingShares := t.readU64 (v + PvOff.totalPendingShares) } := by
  simp only [VaultRec.read, K.readU32 (off := PvOff.magic) (by decide) (by decide),
    K.readU8 (off := PvOff.pdaBump) (by decide) (by decide),
    K.readU8 (off := PvOff.allowedCount) (by decide) (by decide),
    K.readKey (off := PvOff.percProg) (by decide) (by decide), K.readKey (off := PvOff.dex) (by decide) (by decide),
    K.readKey (off := PvOff.vaultPortfolio) (by decide) (by decide),
    K.readKey (off := PvOff.vaultFeeTok) (by decide) (by decide),
    K.readU64 (off := PvOff.lockupSlots) (by decide) (by decide),
    K.readU64 (off := PvOff.depositCap) (by decide) (by decide),
    K.readU64 (off := PvOff.minDeposit) (by decide) (by decide),
    K.readKey (off := PvOff.allowedMatcherProg) (by decide) (by decide),
    K.readU64 (off := 200) (by decide) (by decide), K.readU64 (off := 208) (by decide) (by decide),
    K.readU64 (off := 216) (by decide) (by decide), K.readU64 (off := 224) (by decide) (by decide),
    K.readU64 (off := 232) (by decide) (by decide), K.readU64 (off := 240) (by decide) (by decide),
    K.readU64 (off := 248) (by decide) (by decide), K.readU64 (off := 256) (by decide) (by decide),
    K.readU64 (off := PvOff.withdrawDelaySlots) (by decide) (by decide)]

/-- A step that dirties no vault byte leaves the whole record unchanged. -/
theorem VaultRec.read_same {s t : SvmState} {v : Ptr} (K : Kept s t v PvOff.size []) :
    VaultRec.read t v = VaultRec.read s v := by
  have L := VaultRec.read_ledger (K.mono fun _ h => nomatch h)
  rw [L, K.readU64 (off := PvOff.totalShares) (by decide) rfl,
    K.readU64 (off := PvOff.totalDeposited) (by decide) rfl,
    K.readU64 (off := PvOff.totalTakeoverFees) (by decide) rfl,
    K.readU64 (off := PvOff.totalTakeoverCount) (by decide) rfl,
    K.readU64 (off := PvOff.totalPendingShares) (by decide) rfl]
  rfl

/-- Record view of a share receipt account (`PvRecOff`). -/
structure ReceiptRec where
  magic : UInt32
  vault : Pubkey
  owner : Pubkey
  shares : UInt64
  lastDepositSlot : UInt64
  pendingWithdrawShares : UInt64
  withdrawUnlockSlot : UInt64
  startSlot : UInt64
  withdrawRequestSlot : UInt64
  exitCapPayout : UInt64
  minShares : UInt64
  cumShareSlots : UInt64
  lastAccrualSlot : UInt64

/-- The receipt record stored at data pointer `r` in state `s`. -/
def ReceiptRec.read (s : SvmState) (r : Ptr) : ReceiptRec where
  magic := s.readU32 (r + PvRecOff.magic)
  vault := readPubkey s (r + PvRecOff.vault)
  owner := readPubkey s (r + PvRecOff.owner)
  shares := s.readU64 (r + PvRecOff.shares)
  lastDepositSlot := s.readU64 (r + PvRecOff.lastDepositSlot)
  pendingWithdrawShares := s.readU64 (r + PvRecOff.pendingWithdrawShares)
  withdrawUnlockSlot := s.readU64 (r + PvRecOff.withdrawUnlockSlot)
  startSlot := s.readU64 (r + PvRecOff.startSlot)
  withdrawRequestSlot := s.readU64 (r + PvRecOff.withdrawRequestSlot)
  exitCapPayout := s.readU64 (r + PvRecOff.exitCapPayout)
  minShares := s.readU64 (r + PvRecOff.minShares)
  cumShareSlots := s.readU64 (r + PvRecOff.cumShareSlots)
  lastAccrualSlot := s.readU64 (r + PvRecOff.lastAccrualSlot)

/-- The ten mutable accounting words of a receipt, bytes `[72, 152)`. -/
def receiptWords : List (Nat × Nat) := [(72, 80)]

/-- Exact receipt record after any step that only dirties accounting words: identity is unchanged. -/
theorem ReceiptRec.read_words {s t : SvmState} {r : Ptr} (K : Kept s t r PvRecOff.size receiptWords) :
    (ReceiptRec.read t r).magic = (ReceiptRec.read s r).magic ∧
    (ReceiptRec.read t r).vault = (ReceiptRec.read s r).vault ∧
    (ReceiptRec.read t r).owner = (ReceiptRec.read s r).owner :=
  ⟨K.readU32 (off := PvRecOff.magic) (by decide) (by decide),
    K.readKey (off := PvRecOff.vault) (by decide) (by decide),
    K.readKey (off := PvRecOff.owner) (by decide) (by decide)⟩

/-- A step that dirties no receipt byte leaves the whole record unchanged. -/
theorem ReceiptRec.read_same {s t : SvmState} {r : Ptr} (K : Kept s t r PvRecOff.size []) :
    ReceiptRec.read t r = ReceiptRec.read s r := by
  simp only [ReceiptRec.read, K.readU32 (off := PvRecOff.magic) (by decide) rfl,
    K.readKey (off := PvRecOff.vault) (by decide) rfl, K.readKey (off := PvRecOff.owner) (by decide) rfl,
    K.readU64 (off := PvRecOff.shares) (by decide) rfl,
    K.readU64 (off := PvRecOff.lastDepositSlot) (by decide) rfl,
    K.readU64 (off := PvRecOff.pendingWithdrawShares) (by decide) rfl,
    K.readU64 (off := PvRecOff.withdrawUnlockSlot) (by decide) rfl,
    K.readU64 (off := PvRecOff.startSlot) (by decide) rfl,
    K.readU64 (off := PvRecOff.withdrawRequestSlot) (by decide) rfl,
    K.readU64 (off := PvRecOff.exitCapPayout) (by decide) rfl,
    K.readU64 (off := PvRecOff.minShares) (by decide) rfl,
    K.readU64 (off := PvRecOff.cumShareSlots) (by decide) rfl,
    K.readU64 (off := PvRecOff.lastAccrualSlot) (by decide) rfl]

/-- Exact receipt record for a write footprint inside one accounting word list: every listed
    kept word is read from `s`. Stated per word so a handler proof picks the words it kept. -/
theorem ReceiptRec.keep_word {s t : SvmState} {r : Ptr} {dirty : List (Nat × Nat)}
    (K : Kept s t r PvRecOff.size dirty) {off : Ptr} (fit : off.toNat + 8 ≤ PvRecOff.size.toNat)
    (cl : clear dirty off.toNat 8 = true) : t.readU64 (r + off) = s.readU64 (r + off) :=
  K.readU64 fit cl

end Percolator.Verify.AbstractExactVaultSpecModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecModel."

import Percolator.Verify.AbstractExactVaultSpecTakeover

/-! # Exact Vault Spec: Consumers Of The Op 4 Spec (Issue #171)

`window_of_two_calls` and `window_of_one_call` discharge the one byte-frame premise of
`handleVaultTakeoverLiquidate_exact` from the existing original-slot CPI frame theorems, and
`handleVaultTakeoverLiquidate_ledger` re-derives the word-level share-ledger facts of
`takeover_two_cpis_counter_ledger_reads` from the record spec, plus counter monotonicity. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecTakeoverUse
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecTakeover
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.Verify.AbstractShareLedgerOps

/-- A saturating add never decreases its left operand. -/
theorem satAdd64_le (a b : UInt64) : a ≤ PercolatorVault.satAdd64 a b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  unfold PercolatorVault.satAdd64
  split
  · rename_i h
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change _ ≤ 18446744073709551615
      omega))] at h
    change _ ≤ 18446744073709551615 - _ at h
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [UInt64.le_iff_toNat_le]
    change _ ≤ 18446744073709551615
    omega

/-- The vault data span of an original slot agrees across any step that keeps the slot window
    outside its lamports cell: the shape every original-slot CPI frame theorem concludes. -/
theorem window_of_slot_frame {ι : Type} {L : OriginalSlotLayout ι} {s0 s3 : SvmState} (i : ι)
    (span : SpanValid (L.dataPtr i) PvOff.size) (size : PvOff.size.toNat ≤ L.capacity i)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → s3.mem x = s0.mem x) :
    RegionAgreement s0 s3 (L.dataPtr i) PvOff.size := by
  have dp := L.dataPtr_toNat i
  have lp := L.lamportsPtr_toNat i
  have h8 : (8 : Ptr).toNat = 8 := rfl
  refine ⟨span, fun x hx => ?_⟩
  unfold inSpan OriginalSlotLayout.inWindow OriginalSlotLayout.capacity at *
  change 304 ≤ L.origLen i + 10240 at size
  change _ ∧ _ < _ + 304 at hx
  exact frame x (by omega) fun hL => by omega

/-- Sweep branch: the CPI window premise of the exact spec from the two original-slot calls.
    In the handler the second call starts after `takeoverSweepAccounts`, so `scratch` is the
    fee-check frame composed with the sweep-preparation frame (`takeover_fee_check_stack`,
    `takeover_sweep_accounts_stack`) and `s2` here is that later state. -/
theorem window_of_two_calls {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey}
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId)
    (span : SpanValid (L.dataPtr i) PvOff.size) (size : PvOff.size.toNat ≤ L.capacity i) :
    RegionAgreement s0 s3 (L.dataPtr i) PvOff.size :=
  window_of_slot_frame i span size (takeover_two_cpis_owned_frame i env1 env2 call1 call2 scratch before owner)

/-- No-sweep branch: the CPI window premise from the liquidation call and the stack-only fee check. -/
theorem window_of_one_call {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey}
    {call : CpiCallArgs} {s0 s1 s2 : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s0.cpiHandler) (step : OriginalSlotCall L call s0 s1)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId)
    (span : SpanValid (L.dataPtr i) PvOff.size) (size : PvOff.size.toNat ≤ L.capacity i) :
    RegionAgreement s0 s2 (L.dataPtr i) PvOff.size :=
  window_of_slot_frame i span size fun x inside noLamports =>
    (originalSlot_stack_bytes scratch i x inside).trans
      (takeover_one_cpi_owned_frame i env step before owner x inside noLamports)

/-- Word-level reading of the exact record equation: a takeover keeps the vault magic, supply,
    cooldown, deposit total and pending-share aggregate, and its two counters never decrease. -/
theorem ledger_of_exact {s t : SvmState} {v : Ptr} {w : Bool} {gained : UInt64}
    (eq : VaultRec.read t v = takeoverVault (VaultRec.read s v) w gained) :
    t.readU32 (v + PvOff.magic) = s.readU32 (v + PvOff.magic) ∧
    t.readU64 (v + PvOff.totalShares) = s.readU64 (v + PvOff.totalShares) ∧
    t.readU64 (v + PvOff.withdrawDelaySlots) = s.readU64 (v + PvOff.withdrawDelaySlots) ∧
    t.readU64 (v + PvOff.totalDeposited) = s.readU64 (v + PvOff.totalDeposited) ∧
    t.readU64 (v + PvOff.totalPendingShares) = s.readU64 (v + PvOff.totalPendingShares) ∧
    s.readU64 (v + PvOff.totalTakeoverCount) ≤ t.readU64 (v + PvOff.totalTakeoverCount) ∧
    s.readU64 (v + PvOff.totalTakeoverFees) ≤ t.readU64 (v + PvOff.totalTakeoverFees) := by
  cases w
  · have count : t.readU64 (v + PvOff.totalTakeoverCount) = _ := congrArg VaultRec.totalTakeoverCount eq
    have fees : t.readU64 (v + PvOff.totalTakeoverFees) = _ := congrArg VaultRec.totalTakeoverFees eq
    refine ⟨congrArg VaultRec.magic eq, congrArg VaultRec.totalShares eq,
      congrArg VaultRec.withdrawDelaySlots eq, congrArg VaultRec.totalDeposited eq,
      congrArg VaultRec.totalPendingShares eq, ?_, ?_⟩
    · rw [count]
      exact UInt64.le_refl _
    · rw [fees]
      exact UInt64.le_refl _
  · have count : t.readU64 (v + PvOff.totalTakeoverCount) = _ := congrArg VaultRec.totalTakeoverCount eq
    have fees : t.readU64 (v + PvOff.totalTakeoverFees) = _ := congrArg VaultRec.totalTakeoverFees eq
    refine ⟨congrArg VaultRec.magic eq, congrArg VaultRec.totalShares eq,
      congrArg VaultRec.withdrawDelaySlots eq, congrArg VaultRec.totalDeposited eq,
      congrArg VaultRec.totalPendingShares eq, ?_, ?_⟩
    · rw [count]
      exact satAdd64_le _ _
    · rw [fees]
      exact satAdd64_le _ _

/-- Share-ledger consequence of the exact Op 4 spec on the compiled handler, under the byte-frame
    premise from the entry state to the post-CPI state `s3` (pinned by the counter suffix run). -/
theorem handleVaultTakeoverLiquidate_ledger {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t)
    (geometry : ∀ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s → SpanValid vault.dataPtr PvOff.size) :
    ∃ (vault pfl : AccountView) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (preFee postFee : UInt64) (w : Bool) (s3 : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      takeoverFinish vault pfl preFee postFee s3 = .ok () t ∧
      AccountView.isWritable vault s3 = .ok w s3 ∧
      (RegionAgreement s s3 vault.dataPtr PvOff.size →
        t.readU32 (vault.dataPtr + PvOff.magic) = s.readU32 (vault.dataPtr + PvOff.magic) ∧
        t.readU64 (vault.dataPtr + PvOff.totalShares) = s.readU64 (vault.dataPtr + PvOff.totalShares) ∧
        t.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) =
          s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ∧
        t.readU64 (vault.dataPtr + PvOff.totalDeposited) = s.readU64 (vault.dataPtr + PvOff.totalDeposited) ∧
        t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (vault.dataPtr + PvOff.totalPendingShares) ∧
        s.readU64 (vault.dataPtr + PvOff.totalTakeoverCount) ≤
          t.readU64 (vault.dataPtr + PvOff.totalTakeoverCount) ∧
        s.readU64 (vault.dataPtr + PvOff.totalTakeoverFees) ≤
          t.readU64 (vault.dataPtr + PvOff.totalTakeoverFees)) := by
  obtain ⟨vault, pfl, _, fee, _, _, _, _, _, _, _, _, postFee, w, sGap, s0, _, _, s3, entry, _, _, _, _,
    _, _, _, _, _, _, _, _, _, pre, _, _, _, _, finish, writable, _, exact⟩ :=
    handleVaultTakeoverLiquidate_exact room hi run geometry
  exact ⟨vault, pfl, _, _, _, _, postFee, w, s3, entry.parsed, finish, writable, fun window =>
    ledger_of_exact (exact ⟨pre.valid, fun x hx => (window.bytes x hx).trans (pre.bytes x hx).symm⟩)⟩

end Percolator.Verify.AbstractExactVaultSpecTakeoverUse

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecTakeoverUse."

import Percolator.Verify.AbstractSameSlotPoolVaultWdHelper

/-!
B1 (delay/queue gate), B2 (receipt burn/close), and default-CPI rejection lemmas
for `PercolatorVault` Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWdSteps

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

theorem wd_b1_extra {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {ix : LeanSVM.ByteSlice} {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      (0 < (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat →
        s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
        s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ slot) ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧
      DepCfg s u := by
  obtain ⟨payout, u, fr, st, le1, le2, tot, b2, cfg⟩ :=
    withdraw_b1_execution_config_core vspan rspan disjoint room hi run
  refine ⟨payout, u, fr, st, le1, le2, tot, ?_, b2, cfg⟩
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwB1
    Percolator.Verify.AbstractVaultWithdrawExists.hwB1b pvQueuedPayout pvExitCapLimit
    accruePvReceipt at run
  svm_symexec +split run
  all_goals
    intro hpos
    first
    | exact ⟨hreq_2, hreq_3⟩
    | exact ⟨(by svm_pres_close : s₁.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
          s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ▸ hreq_2,
        (by svm_pres_close : s₁.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) =
          s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot)) ▸ hreq_3⟩
    | (have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc_1)
       try rw [show s₁.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) =
           s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) from by svm_pres_close] at hle
       change (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat ≤ 0 at hle
       omega)

theorem wd_b2_extra {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {current burn payout mk nm : UInt64} {s t : SvmState}
    (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disjoint : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a burn current payout mk nm s =
      .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧
      (current = burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn →
        (u.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
        (u.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
        u.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
          s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.vault) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.vault) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.owner) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.owner)) ∧
      DepCfg s u ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwB2 at run
  obtain ⟨_, u, hApp, hcpi⟩ := (bind_ok_iff ..).mp run
  have hpl := Percolator.Verify.AbstractVaultWithdrawExists.app_pl a.receipt a.owner
    (current - burn) burn s () u room hApp
  refine ⟨u, withdraw_receipt_frame_shared rspan ospan disjoint room hi hApp, hpl.2, ?_, ?_, ?_, hcpi⟩
  · intro heq
    rw [heq, UInt64.sub_self] at hApp
    exact (vault_apply_full_effect rspan ospan disjoint hApp).2.1
  · intro hne
    have hsub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
    have hrem : current - burn ≠ 0 := fun hz =>
      hne ((UInt64.sub_eq_iff_eq_add.mp hz).trans (UInt64.zero_add burn))
    have hdata : SpanValid a.receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
    obtain ⟨hpfr, hsh, hpd⟩ := vault_apply_partial_effect hdata room hi hrem hApp
    have sep {off len : UInt64} (fit : off.toNat + len.toNat ≤ 72) (x : Ptr)
        (hx : inSpan (a.receipt.dataPtr + off) len x) :
        ¬ inSpan (a.receipt.dataPtr + PvRecOff.shares) 64 x := fun hw => by
      have hfit := hdata.field_noWrap (by decide :
        PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
      have hv := hdata.field_noWrap (Nat.le_trans fit (by decide) :
        off.toNat + len.toNat ≤ PvRecOff.size.toNat)
      unfold inSpan at hx hw
      rw [hfit.1] at hw
      rw [hv.1] at hx
      change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
      omega
    exact ⟨by rw [hsh, hsub], hpd, hpfr.readU32_outside hdata (by decide) (sep (by decide)),
      hpfr.readPubkey_outside hdata (by decide) (sep (by decide)),
      hpfr.readPubkey_outside hdata (by decide) (sep (by decide))⟩
  · obtain ⟨_, _, rfl⟩ := hpl.1
    exact ⟨rfl, rfl⟩

theorem wd_default_rejects_pfl {mem : Ptr → UInt8} {inv : CpiInvocation}
    {pfl : CpiAccountInfo}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral)
    (infos : ∀ dex pfl' rest, resolveDefaultCpiInfos mem inv = some (dex :: pfl' :: rest) → pfl' = pfl)
    (pflSize : pfl.dataLen ≠ 165) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length]
        rcases resolved with _ | ⟨src, _ | ⟨dst, _ | ⟨auth, tail⟩⟩⟩
        · rfl
        · rfl
        · rfl
        · dsimp only
          rw [infos src dst (auth :: tail) hRes]
          simp [validTokSize, pflSize]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl

end Percolator.Verify.AbstractSameSlotPoolVaultWdSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWdSteps."

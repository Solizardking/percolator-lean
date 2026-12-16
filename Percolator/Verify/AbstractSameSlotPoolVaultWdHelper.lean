import Percolator.Verify.AbstractSameSlotPoolVaultDepCfg
import Percolator.Verify.AbstractShareLedgerVaultWithdrawCommitB

/-!
Entry, clock, and NAV/lockup execution lemmas for `PercolatorVault`
Op 3 (`WithdrawVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWdHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

theorem wd_entry_extra {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs)
      (entry : WithdrawEntry input s a) (slot : UInt64) (u : SvmState),
      readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = accKey s a.owner ∧
      PercolatorVault.getClockSlot s = .ok slot u ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwNav a entry.count entry.slice slot u =
        .ok () t := by
  rw [Percolator.Verify.AbstractVaultWithdrawExists.handle_split] at run
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : Percolator.Verify.AbstractVaultWithdrawExists.Accs :=
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n, slice := ix, program := progId, parsed := hparse, enough := hreq,
    cursor0 := hcursor, cursor1 := hcursor_1, cursor2 := hcursor_2, cursor3 := hcursor_3,
    cursor4 := hcursor_4, cursor5 := hcursor_5, cursor6 := hcursor_6, cursor7 := hcursor_7,
    cursor8 := hcursor_8, cursor9 := hcursor_9, markers := ?_,
    vaultWritable := by assumption, receiptWritable := by assumption,
    ownerWritable := by assumption, vaultOwner := by assumption, vaultSize := by assumption,
    vaultMagic := by assumption, receiptOwner := by assumption, receiptSize := by assumption,
    receiptMagic := by assumption, receiptVault := by assumption },
    slot, u, by assumption, clock, tail⟩
  intro v member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

theorem wd_clock_extra {slot : UInt64} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 40 ∧ DepCfg s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  have hfr : SymExec.SymFrame (fun _ => False) s t := by svm_pres_close
  refine ⟨?_, hfr.to_memStackOr hi, hstack, ?_⟩
  · rcases hclock_1 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, hslot, _⟩
    · exact absurd hreq (by decide)
    · rw [hret, u64_add_0, hslot, hs₁]
      rfl
  · simpa only [DepCfg, hs₁, SymExec.withStackSp] using dep_clock_cfg hclock

theorem wd_nav_extra {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt cap nm : UInt64) (u v aligned : SvmState),
      (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot)).toNat +
        (s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat ∧
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      DepCfg s aligned ∧ u.stackSp.toNat ≤ s.stackSp.toNat ∧
      v.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨mkt, _, cap, _, nm, u, v, aligned, fu, pend, navRun, fuv, stV, fva, stA, spotRun, b1, fit,
    cur, len, cfgU, lnkU, spU, roomV⟩ := withdraw_nav_execution_core valid enough bound room hi run
  have cfgNav := dep_nav_cfg navRun
  have cfgSpot := dep_spot_cfg roomV spotRun
  refine ⟨mkt, cap, nm, u, v, aligned, ?_, fu, pend, fuv, fva, stA, b1, fit, cur, len,
    ⟨cfgSpot.1.trans (cfgNav.1.trans cfgU), cfgSpot.2.trans (cfgNav.2.trans lnkU)⟩, spU, stV.2⟩
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwNav at run
  svm_symexec run
  rw [← u64_add_toNat_noWrap hadd]
  exact UInt64.le_iff_toNat_le.mp hreq

end Percolator.Verify.AbstractSameSlotPoolVaultWdHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWdHelper."

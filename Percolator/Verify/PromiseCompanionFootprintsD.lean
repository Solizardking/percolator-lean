/-
  Percolator.Verify.PromiseCompanionFootprintsD
  Program-independent CPI write wall at the `sysInvokeSignedC` level (#176), for an ARBITRARY `cpiHandler` (no
  policy hypothesis, so it covers `defaultCpiHandler`, `depthCpiFullHandler` and adversarial callees alike).
  PROVED here:
  * `cpi_wall`: every byte a successful CPI changes lies in the window of an active, pointer-pinned,
    callee-writable account info: its lamports cell, or its owner field, data-length cells and data, the latter
    only when the info's owner field equals the callee key or the callee is linked.
  * `cpi_wall_direct`: with no linked callee (unlinked top-level transactions, `linkedCalleeProgs = []`), a
    changed byte lies in the lamports cell of a writable info, or in the window of a writable info owned by the
    CALLEE. This is a statement per changed BYTE, not per info: "an info owned by anyone else gets at most its
    lamports cell changed" additionally requires that its owner, length and data cells are disjoint from every
    other active info's window, which is NOT proved here.
  * `cpi_keeps_meta`: a CPI keeps the stack pointer, slot-privilege table, original lengths and link table.
  NOT proved here: the lift of this wall to serialized slots (pinned info -> slot index, slot/window disjointness,
  info array on the stack) and ANY handler or dispatch statement of the seven CPI-bearing companions (the modules
  `InsuranceModule`, `PercolatorVault`, `IncentivesModule`, `GovernanceModule`, `RewardModule`, and `OracleAdapter`,
  `EwmaOracle`). `ForeignKept` is false for them: their CPIs change callee-owned accounts, and some init handlers
  write accounts that start system-owned (`RewardModule`'s config account is already program-owned).
-/
import LeanSVM.Verify.CpiLoopSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.PromiseCompanionFootprintsD

open LeanSVM

/-- `x` is a byte the CPI runtime may let the callee write back through `info`: the lamports cell of a writable
    info, or, only when the info's owner field equals the callee key (or the callee is linked), its owner field,
    both data-length cells and its data up to the capped new length. This is an UPPER bound on the runtime's
    writeback: it omits the guard that a foreign-owned info's lamports do not decrease, and when the callee
    shrinks the data it keeps the original writeback extent. -/
def InWindow (s : SvmState) (inv : CpiInvocation) (info : CpiAccountInfo) (x : Ptr) : Prop :=
  x - info.lamportsPtr < 8 ∨
    ((memEq32 s.mem info.ownerPtr inv.progKeyPtr = true ∨ cpiModeOf s inv = .committed) ∧
      (x - info.ownerPtr < 32 ∨ x - (info.infoPtr + 16) < 8 ∨ x - (info.lamportsPtr + 8) < 8 ∨
        x - info.dataPtr < cpiWritebackDataLen info.dataLen
          (memReadU64 (s.cpiHandler s.mem inv).2 (info.infoPtr + 16))))
theorem committed_of_beq {m : CpiWritebackMode} (h : (m == .committed) = true) : m = .committed := by
  cases m
  · cases h
  · rfl
/-- **CPI write wall**, for an ARBITRARY `cpiHandler`: every byte a successful `sysInvokeSignedC` changes lies in
    the window of an active, pointer-pinned, callee-writable account info. -/
theorem cpi_wall {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) {x : Ptr} (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧
      InWindow s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x := by
  have valid := sysInvokeSignedC_account_infos_valid ip ap al sp sl s t rc run
  have keep := (sysInvokeSignedC_preserves_non_writable ip ap al sp sl s t rc run).2 x
  cases hw : cpiAddrWritable s.mem (s.cpiHandler s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s)).2
      (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) x
      (cpiModeOf s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s)) with
  | false => exact absurd (keep hw) hx
  | true =>
    obtain ⟨info, hmem, hacc⟩ := List.any_eq_true.mp hw
    refine ⟨info, hmem, List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 info hmem, ?_⟩
    unfold cpiAccountWritable cpiWriteWindowOf at hacc
    cases hm : cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info with
    | false => simp [hm] at hacc
    | true =>
      refine ⟨rfl, ?_⟩
      simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      rcases hacc with ⟨-, lam⟩ | ⟨own, cells⟩
      · exact Or.inl lam
      · simp only [own.symm, ↓reduceIte] at cells
        exact Or.inr ⟨own.imp id committed_of_beq, by simpa only [or_assoc] using cells⟩

/-- A state with no linked callee (every top-level `serializeTxWithCpi` state) invokes in direct mode. -/
theorem direct_of_unlinked {s : SvmState} (h : s.linkedCalleeProgs = []) (inv : CpiInvocation) :
    cpiModeOf s inv = .direct := by
  simp only [cpiModeOf, h, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
/-- **Foreign-owner wall**: without a linked callee, every byte a CPI changes is the lamports cell of a writable
    info, or lies in the window of a writable info whose owner field equals the CALLEE key. The statement is per
    changed byte: that a GIVEN foreign-owned info keeps its owner, length and data cells additionally requires
    those cells to be disjoint from the window of every other active info (not proved here). -/
theorem cpi_wall_direct {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) (unlinked : s.linkedCalleeProgs = []) {x : Ptr}
    (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧ (x - info.lamportsPtr < 8 ∨
        (memEq32 s.mem info.ownerPtr (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s).progKeyPtr = true ∧
          InWindow s (Verify.CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x)) := by
  obtain ⟨info, hmem, pin, wr, lam | ⟨own | com, cells⟩⟩ := cpi_wall run hx
  · exact ⟨info, hmem, pin, wr, Or.inl lam⟩
  · exact ⟨info, hmem, pin, wr, Or.inr ⟨own, Or.inr ⟨Or.inl own, cells⟩⟩⟩
  · rw [direct_of_unlinked unlinked] at com
    cases com
/-- A CPI never changes the caller's stack pointer, slot-privilege table, original data lengths or link table. -/
theorem cpi_keeps_meta {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    t.stackSp = s.stackSp ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    iterate 6
      split at run
      · cases run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Verify.PromiseCompanionFootprintsD
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprintsD."

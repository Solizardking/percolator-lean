import Percolator.Verify.AbstractVaultLinkedTakeoverWire
import LeanSVM.Verify.Hygiene

/-!
The fee-sweep CPI of `PercolatorVault` Op 4 in list-generic form (Issue #176).

`takeover_sweep_wire` reads the two CPI-free phases after the liquidation CPI (`pvCheckTakeoverFee`,
`takeoverSweepAccounts`) and the staging of `cpiVaultTransfer7 .. DepositCollateral`. The state `u2` before
the helper agrees with the post-liquidation state `s1` above the stack and has its runtime configuration.
The syscall state `uS` carries the wire of the Core `DepositCollateral` CPI over
`slotAccs c metas sg sweepIdx` (outer slots `2, 9, 10, 5, 6, 7, 8` with flags W, W, signer, W, R, W, R), with
the allocation counter and linked-callee list of `u2`.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListSlotAccs
open Percolator.Verify.AbstractLinkedCfgKeep Percolator.Verify.AbstractLinkedTraceHead
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases Percolator.Verify.AbstractVaultLinkedTakeoverSlots
open Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg Percolator.Verify.AbstractVaultWithdrawCpi

/-- Outer slots of the Core `DepositCollateral` sweep CPI. -/
def sweepIdx : List (Nat × Bool × Bool) :=
  [(2, true, false), (9, true, false), (10, false, true), (5, true, false), (6, false, false),
    (7, true, false), (8, false, false)]

theorem takeover_sweep_wire {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s s1 s2 u2 s3 : SvmState}
    {ixLen : UInt64} {fee : AccountView} {victim mid gap preFee preRaw vk accs7 amt : Ptr} {bump : UInt8}
    {postFee : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (h13 : 13 ≤ metas.length)
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false)
    (hSp1 : STACK_MEM_HI.toNat - 2200 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFee : pvCheckTakeoverFee fee victim mid gap preFee preRaw s1 = .ok postFee s2)
    (hPrep : takeoverSweepAccounts (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2)
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 10)
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6)
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8) s2 =
      .ok accs7 u2)
    (hRun : cpiVaultTransfer7 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) accs7 IxOp.depositCollateral amt vk
      bump 1 0 0 u2 = .ok () s3) :
    ∃ (uS : SvmState) (call : CpiCallArgs) (dp : Ptr),
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u2.mem x = s1.mem x) ∧
      u2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ u2.txDataAllocated = s1.txDataAllocated ∧
      u2.cpiHandler = s1.cpiHandler ∧ u2.linkedCalleeProgs = s1.linkedCalleeProgs ∧
      u2.callerSlotPrivileges = s1.callerSlotPrivileges ∧
      CpiInvokeSpec u2 uS call (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) ⟨dp, 9⟩
        (entriesOf (slotAccs c metas sg sweepIdx)) (viewsOf (slotAccs c metas sg sweepIdx)) ∧
      uS.mem dp = IxOp.depositCollateral ∧ uS.txDataAllocated = u2.txDataAllocated ∧
      uS.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      uS.linkedCalleeProgs = u2.linkedCalleeProgs ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen uS = .ok 0 s3 := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨fFrame, fStack⟩ := takeover_fee_check_stack (by omega) hSp1.2 hFee
  have lowF := fStack.1
  have highF := fStack.2
  obtain ⟨pFrame, pStack, pointers⟩ := takeover_sweep_accounts_stack (by omega) (by omega) hPrep
  have lowP := pStack.1
  have highP := pStack.2
  obtain ⟨a1, h1, l1, p1, _⟩ := (kc_pvCheckTakeoverFee _ _ _ _ _ _).keep s1 postFee s2 hFee
  obtain ⟨a2, h2, l2, p2, _⟩ := (kc_takeoverSweepAccounts _ _ _ _ _ _ _).keep s2 accs7 u2 hPrep
  have hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u2.mem x = s1.mem x := fun x hx =>
    (pFrame x (fun h => h.elim (fun lt => Nat.not_lt_of_ge hx lt) False.elim)).trans
      (fFrame x (fun h => h.elim (fun lt => Nat.not_lt_of_ge hx lt) False.elim))
  have win (j : Nat) (hj : j < 13) : AccWindow (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) :=
    slot_window hv (by omega) (hNdAll j (by omega))
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := fields
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (u2.readU64 (accs7 + k)) := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f0 ▸ win 2 (by decide)
    · exact f1 ▸ win 9 (by decide)
    · exact f2 ▸ win 10 (by decide)
    · exact f3 ▸ win 5 (by decide)
    · exact f4 ▸ win 6 (by decide)
    · exact f5 ▸ win 7 (by decide)
    · exact f6 ▸ win 8 (by decide)
  obtain ⟨buf, uS, wire, ok, scF, payOp, bufN⟩ := takeover_deposit_payload_wire (by omega) (by omega) windows hRun
  have hSys : sysInvokeSignedC buf (buf + 280) 7 (buf + 1136 + 56) 1 uS = .ok 0 s3 := ok.run
  obtain ⟨hUA, hUL⟩ := sys_state_cfg (th_cpiVaultTransfer7 _ _ _ _ _ _ _ _ _) hRun wire.trace hSys
  have wire2 : CpiInvokeSpec u2 uS ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) ⟨buf + 1120, 9⟩
      (entriesOf (slotAccs c metas sg sweepIdx)) (viewsOf (slotAccs c metas sg sweepIdx)) := by
    have h := wire
    simp only [vtEntries, List.map_cons, List.map_nil] at h
    rw [f0, f1, f2, f3, f4, f5, f6] at h
    exact h
  exact ⟨uS, _, buf + 1120, hAbove, by omega, a2.trans a1, h2.trans h1, l2.trans l1, p2.trans p1, wire2, payOp, hUA,
    by rw [scF.sp]
       omega, hUL, hSys⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire."
end Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire

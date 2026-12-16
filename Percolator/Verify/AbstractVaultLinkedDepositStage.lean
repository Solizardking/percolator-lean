import Percolator.Verify.AbstractVaultLinkedDepositTx
import Percolator.Verify.AbstractVaultQueueLiveStagePriv
import LeanSVM.Verify.Hygiene

/-!
`txDataAllocated` preservation across the five pre-CPI stages of `PercolatorVault` Op 2 (Issue #176).

Stage-level counterparts of `AbstractVaultQueueLiveStagePriv.dep*_priv` for the transaction allocation
counter: receipt initialization, the pricing prefix (clock, fresh NAV, spot check), share pricing, the
receipt and vault update, and the seven-account table.
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractSameSlotPoolVaultDepCfg
open Percolator.Verify.AbstractSameSlotPoolVaultWdSteps Percolator.Verify.AbstractVaultLinkedDepositTx

theorem writeU64_tx (s : SvmState) (p v : UInt64) : (s.writeU64 p v).txDataAllocated = s.txDataAllocated := rfl

theorem writeU32_tx (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).txDataAllocated = s.txDataAllocated := rfl

theorem depInit_tx {a : DepositAccounts} {magic : UInt32} {s t : SvmState}
    (run : depositInit a magic s = .ok () t) : TxKeep s t := by
  unfold depositInit pubkeyCopy at run
  split at run
  · svm_symexec run
    have hz := zeroWords_tx a.receipt.dataPtr 0 (PvRecOff.size >>> 3) hzero
    simp_all only [TxKeep, writeU32_tx, writeU64_tx]
  · svm_symexec run
    exact hpost ▸ TxKeep.rfl

private theorem nav_tx_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β} {data ctx slot : UInt64}
    {pfl perc : AccountView} {mode : UInt8} {s t : SvmState} (room : 192 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : (loadFreshPvNav data pfl perc ctx slot mode >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot mode s = .ok q u ∧ MathSpecs.StackStep s u 192 ∧ TxKeep s u ∧ f q u =
    .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (AbstractShareLedgerVault.vault_nav_stack room hi head).2, loadFreshPvNav_tx head, tail⟩

private theorem spot_tx_step {β : Type} {f : Unit → SolanaM β} {r : β} {vData ctx : Ptr} {isW : Bool}
    {pfl perc : AccountView} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : (pvCheckDepositSpotAligned vData pfl perc ctx isW >>= f) s = .ok r t) : ∃ u, pvCheckDepositSpotAligned vData
    pfl perc ctx isW s = .ok () u ∧ TxKeep s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, spotAligned_tx room head, tail⟩

theorem depPrefix_tx {a : DepositAccounts} {amount minOut slot nav : UInt64} {s t : SvmState}
    (room : 2400 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) : TxKeep s t := by
  unfold depositPrefix at run
  obtain ⟨opt, u, hOpt, run⟩ := (bind_ok_iff ..).mp run
  have hPure : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [hPure s opt u hOpt] at run
  obtain ⟨sl, u1, hClk, run⟩ := (bind_ok_iff ..).mp run
  have hC := getClockSlot_tx (by omega) hClk
  have hSp1 : 2360 ≤ u1.stackSp.toNat ∧ u1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    unfold PercolatorVault.getClockSlot at hClk
    svm_symexec hClk
    have hsp : u1.stackSp = s₁.stackSp := by
      unfold sysGetClock at hclock
      split at hclock
      · cases hclock
        rfl
      · split at hclock
        · cases hclock
        · cases hclock
          rfl
    have h1 := hstack.1
    have h2 := hstack.2
    rw [hsp]
    have hs1 : s₁.stackSp.toNat = buf.toNat := by simp only [hs₁, SymExec.withStackSp]
    omega
  obtain ⟨cnt, u2, hCnt, run⟩ := (bind_ok_iff ..).mp run
  have hPCnt : PureM (pvDepositMktCount a.vault.dataPtr a.vaultPfl a.n) := by
    unfold pvDepositMktCount
    exact SvmPeel.PureOp.pureM
  rw [hPCnt u1 cnt u2 hCnt] at run
  svm_symexec +split run using [nav_tx_step, spot_tx_step]
  all_goals try omega
  all_goals
    try (have h1 := hstack.1
         have h2 := hstack.2
         omega)
  all_goals
    try (have h1 := hstack.1
         have h2 := hloadFreshPvNav.1
         omega)
  all_goals
    simp_all only [TxKeep, SymExec.withStackSp, writeU64_tx]

theorem depApply_tx {rData vData : Ptr} {existing : Bool} {curSlot amount minted total : UInt64} {s t : SvmState}
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) : TxKeep s t := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    simp_all only [TxKeep, writeU64_tx]

theorem depTable_tx {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : 56 ≤ s.stackSp.toNat) (run : depTable a s = .ok accs t) : TxKeep s t := by
  unfold depTable at run
  svm_symexec run
  simp_all only [TxKeep, SymExec.withStackSp, writeU64_tx]

theorem depPricing_tx {vData amount total nav minted newTotal : UInt64} {s t : SvmState}
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) : TxKeep s t := by
  unfold depositPricing at run
  svm_symexec +split run using [mul_tx_step]
  all_goals simp_all only [TxKeep]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositStage."
end Percolator.Verify.AbstractVaultLinkedDepositStage

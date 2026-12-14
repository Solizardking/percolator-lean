import Percolator.Verify.TypedVaultQueueCpiPriv
import Percolator.Verify.TypedSameSlotPoolVaultWdSteps
import LeanSVM.Verify.Hygiene

/-!
`PrivCfg` (`cpiHandler`, `callerSlotPrivileges`, `linkedCalleeProgs`) preservation
across the top-level pre-CPI stages of `DepositVault` (Op 2) and `WithdrawVault` (Op 3).
-/

namespace Percolator.Verify.TypedVaultQueueCpiStagePriv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg Percolator.Verify.TypedSameSlotPoolVaultWdSteps
open Percolator.Verify.TypedVaultQueueCpiPriv

theorem depInit_priv {a : DepositAccounts} {magic : UInt32} {s t : SvmState}
    (run : depositInit a magic s = .ok () t) : PrivCfg s t := by
  unfold depositInit pubkeyCopy at run
  split at run
  · svm_symexec run
    have hz := zeroWords_priv a.receipt.dataPtr 0 (PvRecOff.size >>> 3) hzero
    simp_all only [PrivCfg, writeU32_cpiHandler, writeU32_priv, writeU32_linked,
      writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]
  · svm_symexec run
    exact hpost ▸ PrivCfg.rfl

private theorem nav_priv_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (loadFreshPvNav data pfl perc ctx slot mode >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot mode s = .ok q u ∧
      MathSpecs.StackStep s u 192 ∧ PrivCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (TypedShareLedgerVault.vault_nav_stack room hi head).2,
    loadFreshPvNav_priv head, tail⟩

private theorem spot_priv_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ctx : Ptr} {isW : Bool} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : (pvCheckDepositSpotAligned vData pfl perc ctx isW >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () u ∧
      PrivCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, spotAligned_priv room head, tail⟩

theorem depPrefix_priv {a : DepositAccounts} {amount minOut slot nav : UInt64} {s t : SvmState}
    (room : 2400 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) : PrivCfg s t := by
  unfold depositPrefix at run
  obtain ⟨opt, u, hOpt, run⟩ := (bind_ok_iff ..).mp run
  have hPure : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [hPure s opt u hOpt] at run
  obtain ⟨sl, u1, hClk, run⟩ := (bind_ok_iff ..).mp run
  have hC := getClockSlot_priv (by omega) hClk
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
  svm_symexec +split run using [nav_priv_step, spot_priv_step]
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
    simp_all only [PrivCfg, SymExec.withStackSp, writeU64_cpiHandler, writeU64_priv,
      dep_write64_linked, and_self]

theorem depApply_priv {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    PrivCfg s t := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]

theorem depTable_priv {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : 56 ≤ s.stackSp.toNat) (run : depTable a s = .ok accs t) : PrivCfg s t := by
  unfold depTable at run
  svm_symexec run
  simp_all only [PrivCfg, SymExec.withStackSp, writeU64_cpiHandler, writeU64_priv,
    dep_write64_linked, and_self]

theorem depPricing_priv {vData amount total nav minted newTotal : UInt64} {s t : SvmState}
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) : PrivCfg s t := by
  unfold depositPricing at run
  svm_symexec +split run using [mul_priv_step]
  all_goals simp_all only [PrivCfg, and_self]

theorem applyWithdraw_priv {receipt owner : AccountView} {rem burn : UInt64} {s t : SvmState}
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) : PrivCfg s t := by
  unfold pvApplyWithdrawReceipt pvCommitExitQueue at run
  svm_symexec +split run using [mul_priv_step]
  · have hz := zeroWords_priv receipt.dataPtr 0 (PvRecOff.size >>> 3) hzero
    simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked,
      writeU32_cpiHandler, writeU32_priv, writeU32_linked, and_self]
  · simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]
  · simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]
  · simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]

/-- Full `PrivCfg` preservation across `hwNav` up to `hwCpi` for Op 3 (`WithdrawVault`). -/
theorem hwNav_to_cpi_priv {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {n slot : UInt64} {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (payout mk nm : UInt64) (uB2 : SvmState),
      PrivCfg s uB2 ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwNav
    Percolator.Verify.TypedVaultWithdrawExists.hwN2 at run
  svm_symexec +split run using [nav_priv_step, spot_priv_step]
  all_goals try (have h1 := hstack.1
                 have h2 := hstack.2
                 omega)
  all_goals try (have h1 := hstack.1
                 have h2 := hloadFreshPvNav.1
                 omega)
  all_goals
    unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1
      Percolator.Verify.TypedVaultWithdrawExists.hwB1b
      Percolator.Verify.TypedVaultWithdrawExists.hwB2
      pvQueuedPayout pvExitCapLimit accruePvReceipt at run
    svm_symexec +split run using [mul_priv_step]
    all_goals
      obtain ⟨⟨⟩, uB2, appRun, cpiRun⟩ := (bind_ok_iff ..).mp run
      have hApp := applyWithdraw_priv appRun
      refine ⟨_, _, _, uB2, ?_, cpiRun⟩
      simp_all only [PrivCfg, SymExec.withStackSp, writeU64_cpiHandler, writeU64_priv,
        dep_write64_linked, and_self]

/-- `hwB2` yields `uB2` with receipt/owner lamports frame, `StackStep 8`, `PrivCfg`, and `hwCpi`. -/
theorem wd_b2_priv_frame {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {cur burn payout mk nm : UInt64} {s t : SvmState}
    (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disj : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (cov : burn ≤ cur)
    (hNW : ∀ u, pvApplyWithdrawReceipt a.receipt a.owner (cur - burn) burn s = .ok () u →
      (u.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat +
        (u.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur payout mk nm s = .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧ PrivCfg s u ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2 at run
  obtain ⟨_, u, hApp, hCpi⟩ := (bind_ok_iff ..).mp run
  have hZ : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur 0 0 0 s = .ok () u := by
    unfold Percolator.Verify.TypedVaultWithdrawExists.hwB2
    rw [bind_ok_iff]
    refine ⟨(), u, hApp, ?_⟩
    unfold Percolator.Verify.TypedVaultWithdrawExists.hwCpi
      Percolator.Verify.TypedVaultWithdrawExists.hwGate pvRequireExitGate
    have hLt := hNW u hApp
    have hGe : u.readU64 (a.vaultPfl.dataPtr + PflOff.capital) +
        u.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm) ≥
        u.readU64 (a.vaultPfl.dataPtr + PflOff.capital) :=
      UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hLt]
                                     omega)
    simp only [UInt64.not_lt_zero, ↓reduceIte, Bind.bind, SolanaM.bind, loadU64, rawLoadU64,
      checkedAdd64, decide_eq_true hGe, beq_self_eq_true, Bool.true_or, SolanaM.require,
      Pure.pure, SolanaM.pure]
  obtain ⟨u', hFr, hSt, _, _, _, hCpiZ⟩ := wd_b2_extra rspan ospan disj room hi cov hZ
  have hEq : u' = u := by
    unfold Percolator.Verify.TypedVaultWithdrawExists.hwCpi
      Percolator.Verify.TypedVaultWithdrawExists.hwGate pvRequireExitGate at hCpiZ
    svm_symexec hCpiZ
    exact hpost.symm
  subst hEq
  exact ⟨u', hFr, hSt, applyWithdraw_priv hApp, hCpi⟩

#print axioms depInit_priv
#print axioms depPrefix_priv
#print axioms depApply_priv
#print axioms depTable_priv
#print axioms depPricing_priv
#print axioms applyWithdraw_priv
#print axioms hwNav_to_cpi_priv
#print axioms wd_b2_priv_frame

end Percolator.Verify.TypedVaultQueueCpiStagePriv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiStagePriv."

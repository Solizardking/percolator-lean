import Percolator.Verify.AbstractSameSlotPoolVaultCfgKeep

/-!
Pure `cpiHandler`/`linkedCalleeProgs` preservation and stack-frame specification
for `depositPrefix` (clock, NAV scan, and spot alignment) for `PercolatorVault`
Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultDeposit

def DepCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

theorem dep_write64_linked (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

def depTable (a : DepositAccounts) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 a.dex
  storeU64 accs 8 a.vaultPfl
  storeU64 accs 16 a.depositor
  storeU64 accs 24 a.depositorTok
  storeU64 accs 32 a.mint
  storeU64 accs 40 a.dexVault
  storeU64 accs 48 a.tokProg
  pure accs

theorem dep_table_spec {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : MathSpecs.StackRoom s 56) (run : depTable a s = .ok accs t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 56 ∧ DepCfg s t ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.vaultPfl ∧
        t.readU64 (accs + 16) = a.depositor ∧ t.readU64 (accs + 24) = a.depositorTok ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.dexVault ∧
        t.readU64 (accs + 48) = a.tokProg) := by
  obtain ⟨lo, hi⟩ := room
  unfold depTable at run
  svm_symexec run
  subst accs
  refine ⟨by svm_pres_close, hstack, ?_, ?_⟩
  · simp_all only [SymExec.withStackSp, DepCfg, writeU64_cpiHandler, dep_write64_linked, and_self]
  · exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
theorem CfgKeep.dep {s t : SvmState} (h : CfgKeep s t) : DepCfg s t := ⟨h.1, h.2.2.1⟩

theorem dep_nav_cfg {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : DepCfg s t := (nav_keep run).dep

theorem dep_clock_cfg {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : DepCfg s t := (clock_keep run).dep

theorem dep_spot_cfg {vData ctx : Ptr} {isWithdraw : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isWithdraw s = .ok () t) : DepCfg s t :=
  (spot_keep room run).dep

end Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDepCfg."
